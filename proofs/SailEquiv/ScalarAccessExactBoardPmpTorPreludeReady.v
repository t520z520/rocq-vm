(** * Machine configuration for consecutive exact-board TOR setup rounds *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus BareFetch ClockBridge PCBridge TryStepSuccess HartStateEquiv
  SailIrqUpdate IrqEquivTimerProfile XRegBridge PrivEquiv_MretSret
  Sv39EquivPmpScan ScalarAccessPaging PmpAddressPreservation ScalarAccessBoardExactPma
  ScalarAccessUpdateMipRegisterFrame ScalarAccessPmpcfgCsrRelation ScalarAccessPmpaddrWriteRelation
  ScalarAccessEpcWrite ScalarAccessExactBoardBareFetchSlot16Trace
  ScalarAccessExactBoardPmpTorPreludePhases ScalarAccessExactBoardPmpTorPreludeEndpoint.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Record scalar_tor_machine_ready cs s : Prop := {
  scalar_tor_machine_ready_misa :
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true;
  scalar_tor_machine_ready_priv : ST.register_lookup sail_priv_reg s = ST.Machine;
  scalar_tor_machine_ready_active : ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt;
  scalar_tor_machine_ready_trigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None;
  scalar_tor_machine_ready_mie : ST.register_lookup r_mie s = sail_zero64;
  scalar_tor_machine_ready_elp : ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0");
  scalar_tor_machine_ready_pmp : R_pmp cs s;
  scalar_tor_machine_ready_legal : sv39_pmp_addresses_legal (csr_pmp cs);
  scalar_tor_machine_ready_pma :
    ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions 0x80000000;
  scalar_tor_machine_ready_htif : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None
}.

Lemma scalar_tor_ready_aligned_domain cs s ram :
  scalar_tor_machine_ready cs s ->
  Z.rem (bv_unsigned (sail_pc s)) 4 = 0 ->
  Sail.isRVC (@subrange_vec_dec 32 (ram_word32 ram (sail_pc s)) 15 0) = ST.returnM false ->
  range_contains (vb_ram_base (sail_rva20s64_board_config 0x80000000))
    (vb_ram_size (sail_rva20s64_board_config 0x80000000)) (sail_pc s) W4 = true ->
  pmp_check (csr_pmp cs) PrivM (sail_pc s) W4 AccFetch = true ->
  scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs PrivM s ram.
Proof.
  intros Hready Halign Hrvc Hrange Hpmp.
  destruct Hready as [_ _ _ _ _ _ Hrel Hlegal Htable Hhtif].
  unfold scalar_exact_board_bare_ram_fetch_domain; cbn zeta.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  refine (conj Hsize (conj Hrel (conj Hlegal (conj _ (conj eq_refl (conj Htable (conj Hhtif _))))))).
  - unfold scalar_paging_registers. intros Hnotm. exact (False_rect _ (Hnotm eq_refl)).
  - exact (or_introl (conj Halign (conj Hrvc (conj Hrange Hpmp)))).
Qed.

Lemma scalar_tor_prelude_endpoint_ready k cs cs' s mem s_irq ti :
  let board := sail_rva20s64_board_config 0x80000000 in
  scalar_tor_machine_ready cs s ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  csr_write cs PrivM (scalar_tor_prelude_csr k) (scalar_tor_prelude_value k s) = Some cs' ->
  scalar_tor_machine_ready cs' (scalar_tor_prelude_endpoint k s_irq).
Proof.
  intros board Hready Hupdate Hwrite.
  destruct Hready as [HS Hpriv Hactive Htrigger Hmie Help Hrel Hlegal Htable Hhtif].
  pose proof (fun r => scalar_tor_prelude_endpoint_register_frame board k s mem s_irq ti
    r HS Hupdate) as Hframe.
  constructor.
  all: try solve [rewrite Hframe by reflexivity; assumption].
  - exact (scalar_tor_prelude_endpoint_pmp_relation board k cs cs' s mem s_irq ti
      HS Hupdate Hrel Hwrite).
  - exact (csr_write_preserves_pmp_addresses _ _ _ _ _ Hwrite Hlegal).
Qed.

Lemma scalar_tor_prelude_round_pc board k s mem s_irq ti :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  sail_pc (scalar_tor_prelude_endpoint k s_irq) = @add_vec_int 64 (sail_pc s) 4.
Proof.
  intros HS Hupdate.
  pose proof (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
    sail_pc_reg HS eq_refl eq_refl Hupdate) as Hpc.
  change (sail_pc (sample_retirement_state s_irq) = sail_pc s) in Hpc.
  unfold scalar_tor_prelude_endpoint, scalar_tor_prelude_entry.
  rewrite (scalar_tor_prelude_endpoint_pc k (sample_retirement_state s_irq)).
  now rewrite Hpc.
Qed.

Lemma scalar_tor_prelude_round_x5 board k s mem s_irq ti :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  sail_xread (scalar_tor_prelude_endpoint k s_irq) (Z_to_bv 5 5) = sail_xread s (Z_to_bv 5 5).
Proof.
  intros HS Hupdate. unfold sail_xread.
  change (ST.register_lookup (ST.R_bitvector_64 ST.x5) (scalar_tor_prelude_endpoint k s_irq) =
    ST.register_lookup (ST.R_bitvector_64 ST.x5) s).
  apply (scalar_tor_prelude_endpoint_register_frame board k s mem s_irq ti (ST.R_bitvector_64 ST.x5) HS Hupdate);
    reflexivity.
Qed.

Lemma scalar_tor_prelude_round_mepc board k s mem s_irq ti :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  scalar_epc_lookup (scalar_tor_prelude_endpoint k s_irq) false =
    match k with
    | TorPreludeTarget => legalize_epc (sail_xread s (Z_to_bv 5 5))
    | _ => scalar_epc_lookup s false
    end.
Proof.
  intros HS Hupdate. unfold scalar_epc_lookup, scalar_epc_reg, scalar_tor_prelude_endpoint.
  rewrite scalar_tor_prelude_postlude_frame by reflexivity.
  destruct k; cbn [scalar_tor_prelude_body].
  - rewrite scalar_sail_pmpaddr_write_lookup_other by reflexivity.
    exact (scalar_tor_prelude_entry_frame board s mem s_irq ti (ST.R_bitvector_64 ST.mepc) HS Hupdate eq_refl eq_refl eq_refl).
  - rewrite scalar_pmpcfg_register_write_state_other by reflexivity.
    exact (scalar_tor_prelude_entry_frame board s mem s_irq ti (ST.R_bitvector_64 ST.mepc) HS Hupdate eq_refl eq_refl eq_refl).
  - unfold scalar_epc_set, scalar_epc_reg.
    rewrite register_lookup_set_same.
    now rewrite (scalar_tor_prelude_x5_entry board s mem s_irq ti HS Hupdate).
Qed.
