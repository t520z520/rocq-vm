(** * Configuration frames across exact-board TOR setup rounds *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ClockBridge PCBridge TryStepSuccess HartStateEquiv
  SailIrqUpdate IrqEquivTimerProfile XRegBridge PmpEquiv
  ScalarAccessEpcWrite ScalarAccessPmpcfgCsrWrite ScalarAccessPmpcfgRegisterWrite
  ScalarAccessPmpcfgCsrRelation ScalarAccessPmpaddrIndexedCsr ScalarAccessPmpaddrIndexedWriteBody
  ScalarAccessPmpaddrWriteExact ScalarAccessPmpaddrWriteRelation
  ScalarAccessPmpcfgFetchRegisterFrame ScalarAccessUpdateMipRegisterFrame
  ScalarAccessExactBoardPmpTorPreludePhases.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Definition scalar_tor_prelude_entry s_irq :=
  let sampled := sample_retirement_state s_irq in
  put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4).

Definition scalar_tor_prelude_endpoint k s_irq :=
  tick_clock_state (successful_try_step_state (scalar_tor_prelude_body k (scalar_tor_prelude_entry s_irq))).

Definition scalar_tor_prelude_value k s :=
  match k with
  | TorPreludeConfig => Z_to_bv 64 12
  | _ => sail_xread s (Z_to_bv 5 5)
  end.

Lemma scalar_tor_prelude_entry_frame board s mem s_irq ti r :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_beq r r_mip = false ->
  ST.register_beq r sail_minstret_increment_reg = false ->
  ST.register_beq r sail_nextpc_reg = false ->
  ST.register_lookup r (scalar_tor_prelude_entry s_irq) = ST.register_lookup r s.
Proof.
  intros HS Hupdate Hmip Hinc Hnext.
  unfold scalar_tor_prelude_entry, put_sail_nextpc.
  rewrite register_lookup_set_other by assumption.
  exact (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti r
    HS Hmip Hinc Hupdate).
Qed.

Lemma scalar_tor_prelude_x5_entry board s mem s_irq ti :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  sail_xread (scalar_tor_prelude_entry s_irq) (Z_to_bv 5 5) = sail_xread s (Z_to_bv 5 5).
Proof.
  intros HS Hupdate. unfold sail_xread.
  change (ST.register_lookup (ST.R_bitvector_64 ST.x5) (scalar_tor_prelude_entry s_irq) =
    ST.register_lookup (ST.R_bitvector_64 ST.x5) s).
  exact (scalar_tor_prelude_entry_frame board s mem s_irq ti (ST.R_bitvector_64 ST.x5) HS Hupdate eq_refl eq_refl eq_refl).
Qed.

Lemma scalar_tor_prelude_endpoint_register_frame board k s mem s_irq ti r :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_beq r r_mip = false ->
  ST.register_beq r sail_minstret_increment_reg = false ->
  ST.register_beq r sail_nextpc_reg = false ->
  ST.register_beq r scalar_sail_pmpaddr_reg = false ->
  ST.register_beq r scalar_sail_pmpcfg_reg = false ->
  ST.register_beq r (ST.R_bitvector_64 ST.mepc) = false ->
  ST.register_beq r sail_mtime_reg = false ->
  ST.register_beq r sail_mcycle_reg = false ->
  ST.register_beq r SailPostlude.sail_written_event_index_reg = false ->
  ST.register_beq r sail_minstret_reg = false ->
  ST.register_beq r sail_pc_reg = false ->
  ST.register_lookup r (scalar_tor_prelude_endpoint k s_irq) = ST.register_lookup r s.
Proof.
  intros HS Hupdate Hmip Hinc Hnext Haddr Hcfg Hepc Htime Hcycle Hevent Hret Hpc.
  unfold scalar_tor_prelude_endpoint.
  rewrite scalar_tor_prelude_postlude_frame, scalar_tor_prelude_body_frame by assumption.
  exact (scalar_tor_prelude_entry_frame board s mem s_irq ti r HS Hupdate Hmip Hinc Hnext).
Qed.

Lemma scalar_tor_prelude_endpoint_pmp_relation board k cs cs' s mem s_irq ti :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  R_pmp cs s ->
  csr_write cs PrivM (scalar_tor_prelude_csr k) (scalar_tor_prelude_value k s) = Some cs' ->
  R_pmp cs' (scalar_tor_prelude_endpoint k s_irq).
Proof.
  intros HS Hupdate Hrel Hwrite.
  set (entry := scalar_tor_prelude_entry s_irq).
  assert (Hentry : R_pmp cs entry).
  { destruct Hrel as [Hcfg Haddr]. constructor; intro j.
    - pose proof (scalar_tor_prelude_entry_frame board s mem s_irq ti
        (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) HS Hupdate eq_refl eq_refl eq_refl) as Hlookup.
      fold entry in Hlookup.
      unfold sail_pmpcfg_at. rewrite Hlookup. exact (Hcfg j).
    - pose proof (scalar_tor_prelude_entry_frame board s mem s_irq ti
        (ST.R_vector_64_bitvector_64 ST.pmpaddr_n) HS Hupdate eq_refl eq_refl eq_refl) as Hlookup.
      fold entry in Hlookup.
      unfold sail_pmpaddr_at. rewrite Hlookup. exact (Haddr j). }
  assert (Hx5 : sail_xread entry (Z_to_bv 5 5) = sail_xread s (Z_to_bv 5 5)).
  { exact (scalar_tor_prelude_x5_entry board s mem s_irq ti HS Hupdate). }
  assert (Hbody : R_pmp cs' (scalar_tor_prelude_body k entry)).
  { destruct k; cbn [scalar_tor_prelude_body].
    - rewrite Hx5.
      apply (scalar_pmpaddr_write_preserves_pmp_relation cs cs' entry 0%nat
        (sail_xread s (Z_to_bv 5 5)) ltac:(lia) Hentry).
      + exact (proj1 (scalar_pmpaddr_indexed_csr_write_frame cs cs' 0%nat
          (sail_xread s (Z_to_bv 5 5)) ltac:(lia) Hwrite)).
      + discriminate.
    - exact (scalar_pmpcfg_csr_write_preserves_pmp_relation false cs cs' entry
        (Z_to_bv 64 12) Hentry Hwrite).
    - cbn [scalar_tor_prelude_csr scalar_tor_prelude_value] in Hwrite.
      assert (Hpmp : csr_pmp cs' = csr_pmp cs) by (inversion Hwrite; reflexivity).
      destruct Hentry as [Hcfg Haddr]. constructor; intro j.
      + rewrite Hpmp. unfold sail_pmpcfg_at, scalar_epc_set, scalar_epc_reg.
        rewrite register_lookup_set_other by reflexivity. exact (Hcfg j).
      + rewrite Hpmp. unfold sail_pmpaddr_at, scalar_epc_set, scalar_epc_reg.
        rewrite register_lookup_set_other by reflexivity. exact (Haddr j). }
  destruct Hbody as [Hcfg Haddr]. constructor; intro j.
  - unfold sail_pmpcfg_at, scalar_tor_prelude_endpoint.
    rewrite scalar_tor_prelude_postlude_frame by reflexivity. exact (Hcfg j).
  - unfold sail_pmpaddr_at, scalar_tor_prelude_endpoint.
    rewrite scalar_tor_prelude_postlude_frame by reflexivity. exact (Haddr j).
Qed.
