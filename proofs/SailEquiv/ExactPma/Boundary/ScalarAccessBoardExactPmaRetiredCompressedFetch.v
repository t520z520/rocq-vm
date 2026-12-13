(** * Recover a served source fetch from the observed compressed retirement *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import MachineWord Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus ClockBridge ScalarAccessActiveFetchInstructionBits.
Import ListNotations.
Open Scope Z_scope.

From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailMacro SailMacroOutcome BoundaryOutcomeAgreement
  SeqMacroOutcome HartStateEquiv IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessUpdateMip ScalarAccessObservedRetirementActive
  ScalarAccessSampledActiveInversion ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaObservedTrapFetchMatch ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessObservedCompressedFetchResult.
From RocqVMProofs.SailEquiv Require SailPostlude.

Theorem scalar_exact_board_reachable_observed_compressed_retirement_fetch_matches `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state irq in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = true ->
  hart_wait h = false /\
  exists half fetch_txns tlb ic fetched t_fetch,
    ST.instr_info_instbits info = bv_zero_extend 32 half /\
    scalar_exact_board_fetch_match h sampled rom ram fetch_txns
      (FetchOk 2 (zext32 half) (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched t_fetch /\
    Forall scalar_ram_load_store_success fetch_txns.
Proof.
  intros board handle rom ram mem irq sampled initial (Hreach & Hcoherent & Hboundary)
    Hactual Hretired Htyped Hcompressed.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (scalar_source_hart_active_from_retirement handle step_no false h s mem
    waiting trace Hhart Hretired) as Hwait.
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final
    final_mem trace Hboundary Hwait Hactual Hretired) as Hnone.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @Operators_mwords.eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
      (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa; reflexivity).
  destruct (sail_scalar_update_mip_and_sampled_dispatch_none 0x80000000 sys step_no false
    h s mem Hhart HS (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) Hnone)
    as (t_irq & t_dispatch & Hirq & Hdispatch & Hsampled).
  pose proof (R_hart_active h sampled Hsampled Hwait) as Hactive.
  assert (Hirq_active : ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt).
  { unfold sampled in Hactive. now rewrite sample_retirement_lookup_other in Hactive by reflexivity. }
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hlegal Hcoherent Haligned)
    as (fetch_txns & source & result & tlb & fetched & t_fetch & Hsafe & Hmatch).
  pose proof Hmatch as (_ & _ & Hagree & Hfetch & _).
  destruct (scalar_observed_compressed_execution_fetch_result board step_no false
    (fun _ => true) initial s mem irq waiting final final_mem trace
    (ST.Retire_Success tt) info t_irq t_dispatch result fetched t_fetch
    Hirq Hirq_active Hdispatch Hactual Htyped Hcompressed Hfetch)
    as (half & Hresult & Hbits).
  subst result. inversion Hagree; subst.
  split; [exact Hwait|].
  exists half, fetch_txns, tlb, ic, fetched, t_fetch.
  exact (conj Hbits (conj Hmatch Hsafe)).
Qed.
