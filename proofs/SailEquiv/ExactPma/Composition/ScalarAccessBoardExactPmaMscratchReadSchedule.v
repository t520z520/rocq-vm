(** * Admit zero-source mscratch reads from their typed raw instruction *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule HartStateEquiv MachineRegisterEquiv
  CsrComposition ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBaseAluSchedule
  ScalarAccessBoardExactPmaMscratchRead ScalarAccessBoardExactPmaObservedMscratchRead.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Notation word := ScalarAccessBoardExactPmaMscratchRead.mscratch_zero_read_word.

Definition scalar_observed_zero_source_mscratch_word (raw : word32) : bool :=
  let rd := bv_extract 7 5 raw in
  existsb (fun '(imm, clear) => bool_decide (raw = word imm clear rd))
    [(false, false); (false, true); (true, false); (true, true)].

Lemma scalar_observed_zero_source_mscratch_word_sound raw :
  scalar_observed_zero_source_mscratch_word raw = true ->
  exists imm clear, raw = word imm clear (bv_extract 7 5 raw).
Proof.
  unfold scalar_observed_zero_source_mscratch_word.
  intro H. apply existsb_exists in H as ([imm clear] & _ & H).
  exists imm, clear. now apply bool_decide_eq_true in H.
Qed.

Lemma scalar_observed_zero_source_mscratch_word_complete imm clear rd :
  scalar_observed_zero_source_mscratch_word (word imm clear rd) = true.
Proof.
  unfold scalar_observed_zero_source_mscratch_word.
  assert (Hdest : bv_extract 7 5 (word imm clear rd) = rd).
  { unfold ScalarAccessBoardExactPmaMscratchRead.mscratch_zero_read_word. apply encode_csr_rd. }
  rewrite Hdest. apply existsb_exists.
  exists (imm, clear). split.
  - destruct imm, clear; simpl; tauto.
  - cbn beta iota. now rewrite bool_decide_true.
Qed.

Section ObservedMscratchRead.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_observed_mscratch_zero_read_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      scalar_observed_zero_source_mscratch_word (ST.instr_info_instbits info) = true.

Theorem scalar_exact_board_observed_mscratch_zero_read_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_mscratch_zero_read_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _
    (Hexit & Htick & Hmachine & Hadmit) Hrun.
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (R_hart_privilege _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hpriv.
  assert (Hmachine_source : hart_priv h = PrivM).
  { unfold R_privilege in Hpriv. rewrite Hmachine in Hpriv.
    destruct (hart_priv h); discriminate || reflexivity. }
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & Htyped & Hcompressed & Hclassified).
  destruct (scalar_observed_zero_source_mscratch_word_sound _ Hclassified) as (imm & clear & Hbits).
  set (rd := bv_extract 7 5 (ST.instr_info_instbits info)) in *.
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  destruct (scalar_exact_board_reachable_observed_mscratch_zero_read_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    info imm clear rd Hinvariant Hfixed Hretired Htyped Hcompressed Hbits Hmachine_source)
    as (fetch_txns & tlb & ic & _ & Hlabel & Hclock & Hnext & _ & Hmemory & Hcontrols).
  set (h' := set_sbuf (retire_to
    (write_xreg (set_icache (set_tlb h tlb) ic) rd (csr_mscratch (hart_csr h)))
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', (mkHartMacroObservation HRetired fetch_txns).
  split; [exact Hmemory|].
  constructor; [exact Hlabel| |exact Hclock|exact Hnext|exact Hcontrols].
  now rewrite Hexit.
Qed.

End ObservedMscratchRead.
