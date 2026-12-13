(** * Shared exact-board RAM fetch domain and frame for machine CSR rounds *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ClockBridge PCBridge BareFetch JumpAlignment HartStateEquiv
  IrqEquivTimerProfile Sv39EquivPmpScan ScalarAccessPmpSlot16Trace
  ScalarAccessBoardExactPma ScalarAccessExactBoardFetchSlot16Trace
  ScalarAccessExactBoardHalfFetchSlot16Trace ScalarAccessUpdateMipRegisterFrame
  ScalarAccessPmpcfgFetchRegisterFrame.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Definition scalar_exact_board_ram_fetch_domain ram_size cs sampled ram : Prop :=
  let board := sail_rva20s64_board_config ram_size in
  let pc := sail_pc sampled in
  let high := bv_add_Z pc 2 in
  0 < ram_size <= 0x80000000 /\
  R_pmp cs sampled /\
  sv39_pmp_addresses_legal (csr_pmp cs) /\
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) sampled =
    scalar_exact_board_pma_regions ram_size /\
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) sampled = None /\
  ((Z.rem (bv_unsigned pc) 4 = 0 /\
    Sail.isRVC (@subrange_vec_dec 32 (ram_word32 ram pc) 15 0) = ST.returnM false /\
    range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true /\
    pmp_check (csr_pmp cs) PrivM pc W4 AccFetch = true) \/
   (Z.rem (bv_unsigned pc) 4 = 2 /\
    sail_misa_c_enabled sampled /\
    bv_extract 0 2 (ram_half ram pc) = Z_to_bv 2 3 /\
    range_contains (vb_ram_base board) (vb_ram_size board) pc W2 = true /\
    range_contains (vb_ram_base board) (vb_ram_size board) high W2 = true /\
    pmp_check (csr_pmp cs) PrivM pc W2 AccFetch = true /\
    pmp_check (csr_pmp cs) PrivM high W2 AccFetch = true)).

Lemma scalar_exact_board_ram_fetch_domain_after_update_mip ram_size cs s mem s_irq ti ram :
  let board := sail_rva20s64_board_config ram_size in
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  scalar_exact_board_ram_fetch_domain ram_size cs s ram ->
  scalar_exact_board_ram_fetch_domain ram_size cs (sample_retirement_state s_irq) ram.
Proof.
  intros board Hmisa Hupdate Hdomain.
  unfold scalar_exact_board_ram_fetch_domain in *.
  cbn zeta in *.
  destruct Hdomain as (Hsize & Hrel & Hlegal & Htable & Hhtif & Hwidth).
  pose proof (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
    sail_pc_reg Hmisa eq_refl eq_refl Hupdate) as Hpc.
  change (sail_pc (sample_retirement_state s_irq) = sail_pc s) in Hpc.
  rewrite Hpc.
  pose proof (sail_scalar_sample_after_update_mip_preserves_pmp_relation board cs s mem s_irq ti
    Hmisa Hupdate Hrel) as Hrel_sample.
  refine (conj Hsize (conj Hrel_sample (conj Hlegal (conj _ (conj _ _))))).
  - rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      (ST.R_list_PMA_Region ST.pma_regions) Hmisa eq_refl eq_refl Hupdate).
    exact Htable.
  - rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      (ST.R_option_bitvector_64 ST.htif_tohost_base) Hmisa eq_refl eq_refl Hupdate).
    exact Hhtif.
  - unfold sail_misa_c_enabled in *.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_misa_reg Hmisa eq_refl eq_refl Hupdate).
    exact Hwidth.
Qed.

Theorem sail_scalar_exact_board_machine_fetch_slot16_safe_trace_and_frame
    ram_size cs s rom ram result final trace :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  scalar_exact_board_ram_fetch_domain ram_size cs s ram ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt) (s, mem) result final trace ->
  final = (s, mem) /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board mem Hpriv Hdomain Hfetch.
  unfold scalar_exact_board_ram_fetch_domain in Hdomain. cbn zeta in Hdomain.
  destruct Hdomain as (Hsize & Hrel & Hlegal & Htable & Hhtif & Hwidth).
  destruct Hwidth as [(Halign & Hbase & Hrange & Hpmp) |
      (Hsplit & Hc & Hbase & Hrange1 & Hrange2 & Hpmp1 & Hpmp2)].
  - exact (sail_scalar_exact_board_aligned_machine_fetch_slot16_safe_trace_and_frame
      ram_size cs s rom ram result final trace Hsize Hrel Hlegal Hpriv Halign Hbase
      Hrange Hpmp Htable Hhtif Hfetch).
  - exact (sail_scalar_exact_board_split_machine_fetch_slot16_safe_trace_and_frame
      ram_size cs s rom ram result final trace Hsize Hrel Hlegal Hpriv Hsplit Hc Hbase
      Hrange1 Hrange2 Hpmp1 Hpmp2 Htable Hhtif Hfetch).
Qed.

Theorem sail_scalar_exact_board_csr_fetch_setup ram_size cs s rom ram s_irq ti
    result fetched fetched_mem trace :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state s_irq in
  let execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  scalar_exact_board_ram_fetch_domain ram_size cs s ram ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
    (sampled, mem) result (fetched, fetched_mem) trace ->
  ST.register_lookup sail_priv_reg sampled = ST.Machine /\
  Forall scalar_pmp_slot16_event_safe trace /\
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") /\
  ST.register_lookup sail_priv_reg execution = ST.Machine.
Proof.
  intros board mem sampled execution Hmisa Hupdate Hpriv_initial Help_initial Hdomain Hfetch.
  assert (Hpriv : ST.register_lookup sail_priv_reg sampled = ST.Machine).
  { unfold sampled.
    rewrite (sail_scalar_sample_after_update_mip_preserves_privilege board s mem s_irq ti Hmisa Hupdate).
    exact Hpriv_initial. }
  pose proof (scalar_exact_board_ram_fetch_domain_after_update_mip
    ram_size cs s mem s_irq ti ram Hmisa Hupdate Hdomain) as Hsample_domain.
  pose proof (sail_scalar_exact_board_machine_fetch_slot16_safe_trace_and_frame
    ram_size cs sampled rom ram result (fetched, fetched_mem) trace Hpriv Hsample_domain Hfetch)
    as (Hstate & Hsafe_fetch).
  injection Hstate as Hfetched Hfetched_mem.
  refine (conj Hpriv (conj Hsafe_fetch (conj _ _))).
  - rewrite Hfetched. unfold sampled.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      (ST.R_bitvector_1 ST.elp) Hmisa eq_refl eq_refl Hupdate).
    exact Help_initial.
  - unfold execution. now rewrite sail_csr_nextpc_preserves_privilege, Hfetched.
Qed.
