(** * Generated-prefix CSRRS/CSRRC mscratch rounds with exact RAM outcomes

This adapter asks for the actual generated dispatch prefix and its decoded
CSR instruction, rather than a prebuilt typed macro observation.  The typed
observation needed by the existing CSR/source equivalence is reconstructed
from that prefix and the exact macro trace decomposition.
*)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailMacroOutcome SailStepObservation BoundaryOutcomeAgreement MacroSchedule SailPhysicalBus SailScalarPhysicalBus
  HartStateEquiv MachineRegisterEquiv CsrComposition CsrEquiv_PlainRw
  ScalarAccessBoardClockSchedule ScalarAccessBoardControls SeqMacroOutcome
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessPointerMask ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessMscratchDecode ScalarAccessMscratchModify DirectRelaxedBoard
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaObservedMscratchModify.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

(** Generated-prefix admission for machine-mode register CSRRS/CSRRC on
    mscratch. The raw instruction word is recorded by its canonical encoding;
    the raw metadata feeds the checked observed mscratch theorem. *)
Definition scalar_exact_board_generated_mscratch_modify_input
    (i : macro_input) (s : ST.regstate) (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\
  input_tick i = (fun _ => true) /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info middle before after rs1 rd clear,
      sail_run handle (sail_try_step_dispatch (input_step_no i) false)
        (s, mem) (ST.Step_Execute (ST.Retire_Success tt, info)) middle before /\
      trace = before ++ after /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info =
        encode_csr_reg plain_mscratch_addr rs1 rd (scalar_mscratch_modify_sail_op clear).

Theorem scalar_exact_board_generated_mscratch_modify_ram_outcome_matcher
    `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_generated_mscratch_modify_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm
    (Hexit & Htick & Hactive & Hmachine & Hadmit) Hrun.
  pose proof Hrun as Hnormalized.
  rewrite Hexit, Htick in Hnormalized.
  destruct (Hadmit waiting final final_mem trace Hrun)
    as (info & middle & before & after & rs1 & rd & clear & Hprefix & Htrace & Hcompressed & Hencoded).
  assert (Hinitial : ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt)
    by exact Hactive.
  assert (Htyped : sail_macro_observation handle (input_step_no i) false
      (ST.HART_ACTIVE tt) s (board_memory sys) waiting trace
      (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
        (ST.Step_Execute (ST.Retire_Success tt, info)))).
  { split; [exact Hinitial|].
    exists (ST.Step_Execute (ST.Retire_Success tt, info)), middle, before, after.
    repeat split; try assumption; reflexivity. }
  assert (Hretired : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome.
    change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hinitial.
    rewrite Hinitial. exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))).
    exact (conj Htyped eq_refl). }
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (R_hart_privilege _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hpriv.
  assert (Hmachine_source : hart_priv h = PrivM).
  { unfold R_privilege in Hpriv. rewrite Hmachine in Hpriv.
    destruct (hart_priv h); discriminate || reflexivity. }
  assert (Hbits : ST.instr_info_instbits info = encode_csr_reg plain_mscratch_addr rs1 rd
      (scalar_mscratch_modify_sail_op clear)).
  { exact Hencoded. }
  destruct (scalar_exact_board_reachable_observed_mscratch_modify_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    info rs1 rd clear Hinvariant Hnormalized Hretired ltac:(now rewrite Hactive)
    Hcompressed Hbits Hmachine_source)
    as (txns & tlb & ic & cs' & _ & Hsource & _ & _ & _ & Hclock & Hnext & _ & Hmem & Hcontrols).
  eexists _, _, (mkHartMacroObservation HRetired txns).
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i)
      (input_exit_wait i) s (board_memory sys) waiting trace HRetired).
    now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.

Theorem scalar_exact_board_replay_generated_mscratch_modify_ram_outcome_schedule_from_reset
    `{FloatOps} initial_ram disk sectors inputs boundaries sf memf :
  sail_macro_schedule handle scalar_exact_board_generated_mscratch_modify_input
    (scalar_configure_exact_board_pma 0x80000000
      (scalar_board_reset_sail_state 0x80000000))
    (board_memory (scalar_board_reset_sys 0x80000000 initial_ram disk sectors))
    inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_ram_outcome_schedule initial_ram disk sectors
      (scalar_board_reset_sys 0x80000000 initial_ram disk sectors)
      scalar_board_reset_hart
      (scalar_configure_exact_board_pma 0x80000000
        (scalar_board_reset_sail_state 0x80000000))
      inputs boundaries observations sysf hf /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sysf hf sf /\
    scalar_pmm_disabled sf PrivM /\
    memf = board_memory sysf /\
    clos_refl_trans SysState (relaxed_sail_board_step board)
      (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sysf.
Proof.
  intros Hschedule.
  destruct (scalar_exact_board_replay_ram_outcome_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_generated_mscratch_modify_input inputs boundaries sf memf
    (scalar_exact_board_generated_mscratch_modify_ram_outcome_matcher
      initial_ram disk sectors) Hschedule)
    as (sysf & hf & observations & Houtcomes & Hbound & Hpmm & Hmem).
  exists sysf, hf, observations.
  split; [exact Houtcomes|]. split; [exact Hbound|].
  split; [exact Hpmm|]. split; [exact Hmem|].
  exact (scalar_exact_board_ram_outcome_schedule_is_relaxed
    initial_ram disk sectors _ _ _ _ _ _ _ _ Houtcomes).
Qed.
