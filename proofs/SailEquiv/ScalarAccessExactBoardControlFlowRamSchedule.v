(** Typed RAM schedules whose next PC depends on the retiring hart.
    A later branch guard can inspect registers written by earlier steps. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart CSR Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeScheduleAppend.
Import ListNotations.
Open Scope Z_scope.

Section ControlFlowSchedule.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Let board := sail_rva20s64_board_config 0x80000000.
Let memory (sys : SysState) := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Let handle := sail_scalar_physical_effects board.
Let invariant := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Variable Step : Type.
Variable next_pc : RamState -> HartState -> Step -> paddr.
Variable next_hart : RamState -> HartState -> Step -> HartState.
Variable ready : HartState -> Prop.
Variable head_ok : RamState -> PmpState -> HartState -> Step -> Prop.
Variable tick_input : SysState -> Z -> macro_input.

(** The recursive path guard is evaluated at the real state predicted by the
    previous exact round. *)
Fixpoint control_flow_certificate (ram : RamState) (pmp : PmpState)
    (h : HartState) (steps : list Step) : Prop :=
  match steps with
  | [] => True
  | x :: xs =>
      head_ok ram pmp h x /\
      hart_pc (next_hart ram h x) = next_pc ram h x /\
      control_flow_certificate ram pmp (next_hart ram h x) xs
  end.

(** Providers return the exact pure next HartState.  This is the seam that
    lets the schedule check the next instruction's branch guard against the
    preceding round's architectural register updates. *)
Definition control_flow_round_provider : Prop :=
  forall sys h s n x,
    invariant sys h s -> ready h ->
    head_ok (sys_ram sys) (csr_pmp (hart_csr h)) h x ->
    exists sys' final trace observation,
      hart_pc (next_hart (sys_ram sys) h x) = next_pc (sys_ram sys) h x /\
      csr_pmp (hart_csr (next_hart (sys_ram sys) h x)) = csr_pmp (hart_csr h) /\
      ready (next_hart (sys_ram sys) h x) /\
      sys_ram sys' = sys_ram sys /\ memory sys' = memory sys /\
      scalar_exact_board_ram_outcome_round initial_ram disk sectors
        (tick_input sys n) sys h s false sys' (next_hart (sys_ram sys) h x)
        final trace observation /\
      sail_macro_step handle (input_step_no (tick_input sys n))
        (input_exit_wait (tick_input sys n)) (input_tick (tick_input sys n))
        s (memory sys) false final (memory sys') trace.

Theorem control_flow_ram_schedule_with_final_hart (Hround : control_flow_round_provider) :
  forall sys h s (n : Z) steps,
    invariant sys h s -> ready h ->
    control_flow_certificate (sys_ram sys) (csr_pmp (hart_csr h)) h steps ->
    exists inputs boundaries observations sysf hf sf,
      scalar_exact_board_ram_outcome_schedule initial_ram disk sectors
        sys h s inputs boundaries observations sysf hf /\
      length observations = length steps /\
      scalar_ram_outcome_last_state s boundaries = sf /\
      invariant sysf hf sf /\ memory sysf = memory sys /\
      hf = fold_left (next_hart (sys_ram sys)) steps h.
Proof.
  intros sys h s n steps. revert sys h s n.
  induction steps as [|x xs IH]; intros sys h s n Hinv Hready Hcert.
  - exists [], [], [], sys, h, s. split; [constructor|].
    exact (conj eq_refl (conj eq_refl (conj Hinv (conj eq_refl eq_refl)))).
  - cbn [control_flow_certificate] in Hcert.
    destruct Hcert as (Hhead & _ & Htail).
    destruct (Hround sys h s n x Hinv Hready Hhead)
      as (sys' & final & trace & observation & _ & Hpmp & Hready'
        & Hram' & Hmemory' & Htyped & Hrun).
    assert (Htail' : control_flow_certificate (sys_ram sys')
        (csr_pmp (hart_csr (next_hart (sys_ram sys) h x)))
        (next_hart (sys_ram sys) h x) xs).
    { rewrite Hram', Hpmp. exact Htail. }
    assert (Hinv' : invariant sys' (next_hart (sys_ram sys) h x) final).
    { eapply ram_outcome_boundary. exact Htyped. }
    destruct (IH sys' (next_hart (sys_ram sys) h x) final (n + 1)
      Hinv' Hready' Htail') as
      (inputs & boundaries & observations & sysf & hf & sf
        & Hschedule & Hlength & Hlast & Hfinalinv & Hfinalmem & Hfinalhart).
    exists (tick_input sys n :: inputs),
      ((false, final, memory sys', trace) :: boundaries),
      (observation :: observations), sysf, hf, sf.
    split.
    + eapply ScalarRamOutcomeScheduleNext; [exact Hrun|exact Htyped|exact Hschedule].
    + split; [simpl; now rewrite Hlength|].
      split; [exact Hlast|]. split; [exact Hfinalinv|].
      split; [exact (eq_trans Hfinalmem Hmemory')|].
      cbn [fold_left]. now rewrite Hram' in Hfinalhart.
Qed.
Theorem control_flow_ram_schedule (Hround : control_flow_round_provider) :
  forall sys h s (n : Z) steps,
    invariant sys h s -> ready h ->
    control_flow_certificate (sys_ram sys) (csr_pmp (hart_csr h)) h steps ->
    exists inputs boundaries observations sysf hf sf,
      scalar_exact_board_ram_outcome_schedule initial_ram disk sectors
        sys h s inputs boundaries observations sysf hf /\
      length observations = length steps /\
      scalar_ram_outcome_last_state s boundaries = sf /\
      invariant sysf hf sf /\ memory sysf = memory sys.
Proof.
  intros sys h s n steps Hinv Hready Hcert.
  destruct (control_flow_ram_schedule_with_final_hart Hround sys h s n steps
    Hinv Hready Hcert) as
    (inputs & boundaries & observations & sysf & hf & sf &
      Hschedule & Hlength & Hlast & Hfinalinv & Hfinalmem & _).
  exists inputs, boundaries, observations, sysf, hf, sf.
  exact (conj Hschedule (conj Hlength (conj Hlast (conj Hfinalinv Hfinalmem)))).
Qed.
End ControlFlowSchedule.

