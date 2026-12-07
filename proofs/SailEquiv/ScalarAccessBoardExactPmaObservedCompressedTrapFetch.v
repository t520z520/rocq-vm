(** * Recover a served compressed fetch from an actual execution trap *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus ClockBridge.
Open Scope Z_scope.

From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailMacro SailMacroOutcome BoundaryOutcomeAgreement
  SeqMacroOutcome IrqEquivUpdateFull ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaObservedTrapFetchMatch
  ScalarAccessBoardFetchReplay ScalarAccessActiveFetchInstructionBits.
From RocqVMProofs.SailEquiv Require SailPostlude.

Theorem scalar_exact_board_reachable_observed_compressed_trap_fetch_matches `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address
    execution info :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting
      (ST.Step_Execute (execution, info))) ->
  ST.instr_info_compressed info = true ->
  hart_wait h = false /\
  exists half fetch_txns tlb ic fetched t_fetch,
    ST.instr_info_instbits info = bv_zero_extend 32 half /\
    scalar_exact_board_fetch_match h sampled rom ram fetch_txns
      (FetchOk 2 (zext32 half) (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched t_fetch /\
    Forall scalar_ram_load_store_success fetch_txns.
Proof.
  intros board handle rom ram mem sampled initial Hinvariant Hactual Hobserve Htyped Hcompressed.
  destruct (scalar_exact_board_reachable_observed_sync_trap_fetch_matches initial_ram disk sectors
    sys h s step_no waiting final final_mem trace cause trap_address Hinvariant Hactual Hobserve)
    as (Hwait & observed & executed & t_irq & t_dispatch & t_active & fetch_txns & source &
      result & tlb & fetched & t_fetch & _ & _ & Hdispatch & Hactive & Hobservation & _ & Hsafe & Hmatch).
  pose proof (sail_macro_observation_unique handle step_no false (fun _ => true) initial s mem
    waiting final final_mem trace waiting final final_mem trace Hactual Hactual
    _ _ Hobservation Htyped) as Hselected.
  assert (Hstep : observed = ST.Step_Execute (execution, info)).
  { exact (f_equal smo_raw_step Hselected). }
  rewrite Hstep in Hactive.
  pose proof Hmatch as (_ & _ & Hagree & Hfetch & _).
  pose proof (sail_scalar_run_hart_active_fetch_bits board step_no sampled mem fetched mem
    result t_dispatch t_fetch executed t_active (ST.Step_Execute (execution, info))
    Hdispatch Hfetch Hactive) as Hbits.
  destruct Hbits as [(raw & _ & Hbase & _) | (half & Hresult & _ & Hinstruction)];
    [congruence|].
  subst result. inversion Hagree; subst.
  split; [exact Hwait|].
  exists half, fetch_txns, tlb, ic, fetched, t_fetch.
  exact (conj Hinstruction (conj Hmatch Hsafe)).
Qed.
