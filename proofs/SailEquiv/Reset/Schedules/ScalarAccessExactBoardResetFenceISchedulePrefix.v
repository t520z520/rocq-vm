(** Compose the checked cold-reset raw FENCE.I round with an admitted suffix. *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT Interface.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailPhysicalBus SailScalarPhysicalBus SailRunDeterminism
  MacroSchedule SeqMacroOutcome ScalarAccessBoardInitialBare BareFetch ICacheBoundary
  ScalarAccessBoardExactPma ScalarAccessPointerMask ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessExactBoardResetFenceIRawExactPair
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardMachinePmmLegalize.

Import ListNotations.
Open Scope Z_scope.

Local Definition fence_prefix_board := sail_rva20s64_board_config 0x80000000.
Local Definition fence_prefix_handle := sail_scalar_physical_effects fence_prefix_board.
Local Definition fence_prefix_mem sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

(** The reset FENCE.I round is the first checked outcome-schedule node. Any
    admitted Sail suffix can then be replayed by the existing RAM outcome
    scheduler, without importing the legacy observed-FENCE matcher. *)
Theorem scalar_exact_board_replay_after_reset_fencei
    `{FloatOps} ram disk sectors admissible inputs boundaries sf memf :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := fence_prefix_mem sys in
  decode32 (ram_word32 ram (hart_pc h)) = Some I_FenceI ->
  scalar_exact_board_ram_outcome_matcher ram disk sectors admissible ->
  (forall final trace,
    sail_macro_step fence_prefix_handle 0 false (fun _ => true)
      s mem false final mem trace ->
    sail_macro_schedule fence_prefix_handle admissible final mem
      inputs boundaries sf memf) ->
  exists sys1 h1 final trace sysf hf observations,
    scalar_exact_board_ram_outcome_schedule ram disk sectors sys h s
      (({| input_irqs := derive_irqs fence_prefix_board sys 0;
          input_mtime := clint_mtime (sys_clint sys); input_step_no := 0;
          input_exit_wait := false; input_tick := fun _ => true |}) :: inputs)
      ((false, final, fence_prefix_mem sys1, trace) :: boundaries)
      observations sysf hf /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf sf /\
    scalar_pmm_disabled sf PrivM /\ memf = fence_prefix_mem sysf.
Proof.
  intros sys h s mem Hdecode Hmatch Hsuffix.
  destruct (scalar_exact_board_reset_fencei_raw_exact_pair
      ram disk sectors Hdecode)
    as (sys1 & h1 & final & trace & txns & Hrun & Hsource & Hobserved
      & Hclock & Hexact & Hcontrols & _Hmmio & Hicache & _Hhartpc & _Hsailpc
      & _Hdet).
  set (i := {| input_irqs := derive_irqs fence_prefix_board sys 0;
    input_mtime := clint_mtime (sys_clint sys); input_step_no := 0;
    input_exit_wait := false; input_tick := fun _ => true |}).
  set (observation := mkHartMacroObservation HRetired txns).
  pose proof Hclock as [[Hsilent [w [tr Hclock_run]] _] _].
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hrun Hclock_run) as (_ & _ & Hmemory & _).
  assert (Hram : sys_ram sys = sys_ram sys1).
  { exact (f_equal sail_main_ram Hmemory). }
  assert (Hreach : clos_refl_trans SysState
      (fun before after => exists event, sys_step fence_prefix_board before event after)
      (scalar_board_reset_sys 0x80000000 ram disk sectors) sys1).
  { exact (scalar_exact_board_silent_steps_reachable sys sys1 Hsilent). }
  assert (Hboundary : scalar_exact_board_fetch_fault_invariant ram disk sectors sys1 h1 final).
  { unfold scalar_exact_board_fetch_fault_invariant.
    split; [exact Hreach|]. split.
    - rewrite Hicache. apply icache_byte_matches_ram_empty.
    - exact Hexact. }
  assert (Hround : scalar_exact_board_ram_outcome_round ram disk sectors i
      sys h s false sys1 h1 final trace observation).
  { constructor.
    - rewrite <- Hram. exact Hsource.
    - exact Hobserved.
    - exact Hclock.
    - exact Hboundary.
    - exact Hcontrols. }
  assert (Hpmm : scalar_pmm_disabled final PrivM).
  { eapply scalar_board_machine_pmm_disabled_of_controls; [exact Hcontrols|].
    exact (scalar_exact_board_reset_machine_pmm_disabled 0x80000000). }
  destruct (scalar_exact_board_replay_ram_outcome_schedule ram disk sectors admissible
    final mem inputs boundaries sf memf Hmatch (Hsuffix final trace Hrun)
    sys1 h1 Hmemory Hboundary Hpmm)
    as (sysf & hf & observations & Htail & Hfinal).
  exists sys1, h1, final, trace, sysf, hf, (observation :: observations).
  split; [|exact Hfinal].
  eapply ScalarRamOutcomeScheduleNext; [|exact Hround|exact Htail].
  change (sail_macro_step fence_prefix_handle 0 false (fun _ => true)
    s mem false final (fence_prefix_mem sys1) trace).
  change (mem = fence_prefix_mem sys1) in Hmemory.
  rewrite <- Hmemory. exact Hrun.
Qed.
