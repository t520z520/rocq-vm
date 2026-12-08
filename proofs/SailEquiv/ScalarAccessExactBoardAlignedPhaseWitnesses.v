(** * Constructive event-safe phases for ordinary aligned Bare fetch *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailBareTranslate SailCheckedRamRead SailPhysicalBus SailScalarPhysicalBus
  SailScalarPhysicalBusEmbed SailRunDeterminism RamReadAdapter RamChunks MemComposition
  HartStateEquiv PmpEquiv BareFetch PCBridge ClockBridge IrqEquivTimerProfile
  ScalarAccessBoardExactPma ScalarAccessBoardSourceFetchTotal
  ScalarAccessPmaRangeComposition ScalarFetchPma
  ScalarAccessExactBoardFetchSlot16Trace ScalarAccessSplitFetchSlot16Trace
  ScalarAccessBoardSplitFetch ScalarAccessGeometry JumpAlignment
  RvcFetchPhysical2 SailPlainRamRead SailByteAssembly
  ScalarAccessPmpSlot16Trace ScalarAccessPmpCheckSlot16Trace
  ScalarAccessPmpScan Sv39EquivPmpScan ScalarAccessFetchSlot16Trace
  ScalarAccessExactBoardHalfFetchSlot16Trace ScalarAccessPmpcfgFetchRegisterFrame
  ScalarAccessBareTranslationSlot16Trace ScalarAccessPaging ScalarAccessUpdateMipRegisterFrame
  SailIrqUpdate MachineRegisterEquiv ScalarAccessUpdateMipSlot16Trace
  ScalarAccessExactBoardBareFetchSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_scalar_exact_board_aligned_bare_fetch_slot16_safe_run
    ram_size cs priv s rom ram :
  let board := sail_rva20s64_board_config ram_size in
  let pc := sail_pc s in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup sail_priv_reg s = pmp_sail_priv priv ->
  scalar_paging_registers cs priv s ->
  translation_active cs priv = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  Sail.isRVC (@subrange_vec_dec 32 (ram_word32 ram pc) 15 0) = ST.returnM false ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp cs) priv pc W4 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists trace, sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
    (s, mem) (ST.F_Base (ram_word32 ram pc)) (s, mem) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board pc mem Hsize Hrel Hlegal Hpriv Hprofile Hbare Halign Hbase Hrange Hpmp Htable Hhtif.
  destruct (sail_scalar_translate_bare_slot16_safe_run board cs priv pc
    (ST.InstructionFetch tt) s mem Hprofile Hbare eq_refl)
    as (tx & Htx & Hsafe_tx).
  destruct (ScalarAccessExactBoardFetchSlot16Trace.scalar_exact_board_ram_read4_slot16_safe ram_size cs s rom ram pc priv
    Hsize Hrel Hlegal Halign Hrange Hpmp Htable Hhtif) as (tm & Htm & Hsafe_tm).
  destruct (sail_scalar_fetch_bytes4_from_safe_read board mem pc pc s s s
    (ST.Physaddr pc) ST.PBMT_PMA (ram_word32 ram pc) tx tm
    ltac:(rewrite Hpriv; exact Htx) ltac:(rewrite Hpriv; exact Htm) Hsafe_tx Hsafe_tm)
    as (tb & Htb & Hsafe_tb).
  exact (sail_scalar_fetch_aligned_base_from_safe_bytes board mem s s (ram_word32 ram pc) tb
    Halign Hbase Htb Hsafe_tb).
Qed.

Lemma sail_scalar_dispatch_zero_mie_safe_run board p s mem :
  ST.register_lookup r_mie s = sail_zero64 ->
  exists trace, sail_run (sail_scalar_physical_effects board) (Sail.dispatchInterrupt p)
    (s, mem) None (s, mem) trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hmie.
  assert (Hpending : exists trace,
    sail_run (sail_scalar_physical_effects board) (Sail.getPendingSet p)
      (s, mem) None (s, mem) trace /\ Forall scalar_pmp_slot16_event_safe trace).
  { unfold Sail.getPendingSet. eexists. split.
    - eapply sail_run_bind with (v := ST.register_lookup r_mie s) (s1 := (s, mem)).
      { econstructor; [reflexivity|constructor]. }
      cbn beta. rewrite Hmie, zeros64_eq, eq_zero_true.
      cbn beta iota. constructor.
    - repeat constructor. }
  destruct Hpending as (pending & Hpending & Hsafe).
  exists (pending ++ []). split.
  - unfold Sail.dispatchInterrupt. eapply sail_run_bind; [exact Hpending|constructor].
  - now rewrite app_nil_r.
Qed.

Lemma sail_scalar_breakpoint_reentrance_safe_run board p s mem :
  exists outcome, sail_run (sail_scalar_physical_effects board)
    (Sail.prevent_reentrance ST.TA_Breakpoint p) (s, mem) outcome (s, mem) [].
Proof.
  rewrite prevent_reentrance_breakpoint_any. eexists. constructor.
Qed.

Lemma sail_scalar_update_mip_safe_run_ordinary board s mem :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  exists updated trace, sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt)
    (s, mem) tt (updated, mem) trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros HS.
  destruct (sail_update_mip_slot16_safe_run reject_effects s HS) as (trace & Hrun & Hsafe).
  eexists; exists trace. split; [|exact Hsafe].
  eapply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  exact Hrun.
Qed.

Theorem scalar_exact_board_quiescent_aligned_base_phases cs pm s rom ram word :
  let board := sail_rva20s64_board_config 0x80000000 in
  let effects := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let priv := sail_privilege_of pm in
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup sail_priv_reg s = priv ->
  ST.register_lookup r_mie s = sail_zero64 ->
  Z.rem (bv_unsigned (sail_pc s)) 4 = 0 ->
  ram_word32 ram (sail_pc s) = word ->
  scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs pm s ram ->
  exists s_irq ti td reentrant tf,
    let sampled := sample_retirement_state s_irq in
    sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti /\
    sail_run effects (Sail.dispatchInterrupt priv) (sampled, mem) None (sampled, mem) td /\
    sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint priv)
      (sampled, mem) reentrant (sampled, mem) [] /\
    sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base word) (sampled, mem) tf.
Proof.
  intros board effects mem priv HS Hpriv Hmie Hpc Hword Hdomain.
  destruct (sail_scalar_update_mip_safe_run_ordinary board s mem HS)
    as (s_irq & ti & Hupdate & _).
  set (sampled := sample_retirement_state s_irq).
  assert (Hsampled_pc : sail_pc sampled = sail_pc s).
  { unfold sampled, sail_pc.
    exact (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      sail_pc_reg HS eq_refl eq_refl Hupdate). }
  assert (Hsampled_mie : ST.register_lookup r_mie sampled = sail_zero64).
  { unfold sampled.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      r_mie HS eq_refl eq_refl Hupdate).
    exact Hmie. }
  assert (Hsampled_priv : ST.register_lookup sail_priv_reg sampled = sail_privilege_of pm).
  { unfold sampled.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      sail_priv_reg HS eq_refl eq_refl Hupdate).
    exact Hpriv. }
  destruct (sail_scalar_dispatch_zero_mie_safe_run board (sail_privilege_of pm) sampled mem Hsampled_mie)
    as (td & Hdispatch & _).
  destruct (sail_scalar_breakpoint_reentrance_safe_run board (sail_privilege_of pm) sampled mem)
    as (reentrant & Hreenter).
  pose proof (scalar_exact_board_bare_ram_fetch_domain_after_update_mip 0x80000000 cs pm
    s mem s_irq ti ram HS Hupdate Hdomain) as Hsample_domain.
  change (scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs pm sampled ram) in Hsample_domain.
  destruct Hsample_domain as (Hsize & Hrel & Hlegal & Hpaging & Hbare & Htable & Hhtif & Hpart).
  destruct Hpart as [(Halign4 & Hbase & Hrange & Hpmp) | (Halign2 & _)].
  2: rewrite Hsampled_pc, Hpc in Halign2; discriminate.
  destruct (sail_scalar_exact_board_aligned_bare_fetch_slot16_safe_run 0x80000000 cs pm sampled rom ram
    Hsize Hrel Hlegal ltac:(destruct pm; exact Hsampled_priv) Hpaging Hbare Halign4 Hbase Hrange Hpmp Htable Hhtif)
    as (tf & Hfetch & _).
  rewrite Hsampled_pc, Hword in Hfetch.
  exists s_irq, ti, td, reentrant, tf.
  exact (conj Hupdate (conj Hdispatch (conj Hreenter Hfetch))).
Qed.
