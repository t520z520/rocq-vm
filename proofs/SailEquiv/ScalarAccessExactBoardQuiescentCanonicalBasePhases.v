(** * Canonical quiescent aligned fetch using the actual updated MIP state *)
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

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessExactBoardAlignedPhaseWitnesses IrqEquivUpdateFull.

Theorem scalar_exact_board_quiescent_canonical_aligned_base_phases cs pm s rom ram word :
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
  let s_irq := sail_mip_before_callback s in
  exists ti td reentrant tf,
    let sampled := sample_retirement_state s_irq in
    sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti /\
    sail_run effects (Sail.dispatchInterrupt priv) (sampled, mem) None (sampled, mem) td /\
    sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint priv)
      (sampled, mem) reentrant (sampled, mem) [] /\
    sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base word) (sampled, mem) tf.
Proof.
  intros board effects mem priv HS Hpriv Hmie Hpc Hword Hdomain s_irq.
  destruct (sail_update_mip_slot16_safe_run reject_effects s HS) as (ti & Hcanonical & _).
  assert (Hupdate : sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti).
  { exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ Hcanonical). }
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
  exists ti, td, reentrant, tf.
  exact (conj Hupdate (conj Hdispatch (conj Hreenter Hfetch))).
Qed.
