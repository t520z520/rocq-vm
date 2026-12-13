(** A provider-driven exact-board schedule for a linear sequence of RAM steps.
    Each step preserves RAM/PMP/readiness and advances PC by its declared width. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart CSR Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailPhysicalBus SailScalarPhysicalBus SailMacro MacroSchedule
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  ScalarAccessBoardClockSchedule
  ScalarAccessBoardControls BoundaryOutcomeAgreement.

Import ListNotations.
Open Scope Z_scope.

Section LinearSchedule.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Let board := sail_rva20s64_board_config 0x80000000.
Let memory (sys : SysState) := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Let handle := sail_scalar_physical_effects board.
Let invariant := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Variable Step : Type.
Variable advance : Step -> Z.
Variable ready : HartState -> Prop.
Variable head_ok : RamState -> PmpState -> paddr -> Step -> Prop.
Variable tick_input : SysState -> Z -> macro_input.

Fixpoint linear_ram_certificate (ram : RamState) (pmp : PmpState)
    (pc : paddr) (steps : list Step) : Prop :=
  match steps with
  | [] => True
  | x :: xs => head_ok ram pmp pc x /\
      linear_ram_certificate ram pmp (bv_add_Z pc (advance x)) xs
  end.

Definition linear_round_provider : Prop :=
  forall sys h s n x,
    invariant sys h s -> ready h ->
    head_ok (sys_ram sys) (csr_pmp (hart_csr h)) (hart_pc h) x ->
    exists h' sys' final trace observation,
      hart_pc h' = bv_add_Z (hart_pc h) (advance x) /\
      csr_pmp (hart_csr h') = csr_pmp (hart_csr h) /\
      ready h' /\ sys_ram sys' = sys_ram sys /\
      memory sys' = memory sys /\
      scalar_exact_board_ram_outcome_round initial_ram disk sectors (tick_input sys n)
        sys h s false sys' h' final trace observation /\
      sail_macro_step handle (input_step_no (tick_input sys n))
        (input_exit_wait (tick_input sys n)) (input_tick (tick_input sys n))
        s (memory sys) false final (memory sys') trace.

Theorem linear_ram_schedule (Hround : linear_round_provider) :
  forall sys h s (n : Z) steps,
    invariant sys h s -> ready h ->
    linear_ram_certificate (sys_ram sys) (csr_pmp (hart_csr h)) (hart_pc h) steps ->
    exists inputs boundaries observations sysf hf sf,
      scalar_exact_board_ram_outcome_schedule initial_ram disk sectors
        sys h s inputs boundaries observations sysf hf /\
      length observations = length steps /\
      scalar_ram_outcome_last_state s boundaries = sf /\
      invariant sysf hf sf /\
      memory sysf = memory sys.
Proof.
  intros sys h s n steps. revert sys h s n.
  induction steps as [|x xs IH]; intros sys h s n Hinv Hready Hcert.
  - exists [], [], [], sys, h, s. split; [constructor|].
    exact (conj eq_refl (conj eq_refl (conj Hinv eq_refl))).
  - cbn [linear_ram_certificate] in Hcert.
    destruct Hcert as [Hhead Htail].
    destruct (Hround sys h s n x Hinv Hready Hhead)
      as (h' & sys' & final & trace & observation & Hpc & Hpmp & Hready'
        & Hram' & Hmemory' & Htyped & Hrun).
    assert (Htail' : linear_ram_certificate (sys_ram sys')
        (csr_pmp (hart_csr h')) (hart_pc h') xs).
    { rewrite Hram', Hpmp, Hpc. exact Htail. }
    assert (Hinv' : invariant sys' h' final).
    { eapply ram_outcome_boundary. exact Htyped. }
    destruct (IH sys' h' final (n + 1) Hinv'
      Hready' Htail') as (inputs & boundaries & observations & sysf & hf & sf
      & Hschedule & Hlength & Hlast & Hfinalinv & Hfinalmem).
    exists (tick_input sys n :: inputs),
      ((false, final, memory sys', trace) :: boundaries),
      (observation :: observations), sysf, hf, sf.
    split.
    + eapply ScalarRamOutcomeScheduleNext; [exact Hrun|exact Htyped|exact Hschedule].
    + split; [simpl; now rewrite Hlength|].
      split; [exact Hlast|]. split; [exact Hfinalinv|].
      exact (eq_trans Hfinalmem Hmemory').
Qed.
End LinearSchedule.
