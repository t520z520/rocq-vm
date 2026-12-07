(** * An observed retirement starts from an active hart *)
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacroOutcome
  HartStateEquiv SeqMacroOutcome BoundaryOutcomeAgreement.

Lemma sail_architectural_retirement_initial_active initial step :
  sail_architectural_outcome initial step = Some HRetired ->
  initial = ST.HART_ACTIVE tt.
Proof.
  destruct step as [[irq priv]|trigger|trigger|ext_fault|fault|[result info]|reason];
    cbn [sail_architectural_outcome]; try discriminate.
  - destruct result as [[]|instr|reason|[]|[]|[[priv ctx] pc]|trigger|[]|ctrl|data|[]];
      cbn; try discriminate.
    + destruct initial as [[]|[reason waiting_info]]; [reflexivity|].
      destruct reason; discriminate.
    + destruct reason; discriminate.
  - destruct reason; discriminate.
Qed.

Theorem sail_macro_retirement_initial_active {B}
    (handle : effect_handler_on (ST.regstate * B)) step_no exit_wait
    s mem waiting trace :
  sail_macro_observes_hart_outcome handle step_no exit_wait s mem waiting trace HRetired ->
  sail_hart_state s = ST.HART_ACTIVE tt.
Proof.
  intros (observed & _ & Hretired).
  exact (sail_architectural_retirement_initial_active _ (smo_raw_step observed) Hretired).
Qed.

Corollary scalar_source_hart_active_from_retirement {B}
    (handle : effect_handler_on (ST.regstate * B)) step_no exit_wait
    h s mem waiting trace :
  R_hart h s ->
  sail_macro_observes_hart_outcome handle step_no exit_wait s mem waiting trace HRetired ->
  hart_wait h = false.
Proof.
  intros Hhart Hretired.
  apply (proj2 (proj2 (R_hart_wait h s Hhart))).
  exact (sail_macro_retirement_initial_active handle step_no exit_wait s mem waiting trace Hretired).
Qed.
