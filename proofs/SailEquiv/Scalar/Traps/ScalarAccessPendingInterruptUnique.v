(** * Uniqueness of the labeled source round when an active interrupt is selected *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacro SeqMacroOutcome StoreBuffer IrqEquivActive.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_pending_interrupt_source_unique `{FO : FloatOps} {B : Type}
    (bus : BusSlaveRel B) cfg irqs mtime h b observation h' b' irq :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = Some irq ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h b observation h' b' ->
  observation = mkHartMacroObservation (HTrap true (interrupt_code irq) (Z_to_bv 64 0)) [] /\
  h' = apply_trap h true (interrupt_code irq) (Z_to_bv 64 0) /\ b' = b.
Proof.
  intros Hactive Hsel Hmacro.
  inversion Hmacro as [h0 b0 out ev h1 b1 b2 Hempty Haction Hbus Hdrain]; subst.
  inversion Haction; subst.
  - match goal with
    | Hstep : hart_step_using _ _ _ _ _ _ _ (_, HBus _) _ |- _ =>
        pose proof (hart_step_outcome_erase _ _ _ _ _ _ _ Hstep) as Herased;
        cbn in Herased; inversion Herased; subst; congruence
    end.
  - replace irq0 with irq in * by congruence.
    cbn [hart_event_txns] in Hbus |- *. inversion Hbus; subst.
    rewrite hart_sbuf_apply_trap, Hempty in Hdrain |- *.
    inversion Hdrain; subst.
    rewrite set_sbuf_nil_of_empty; [auto | now rewrite hart_sbuf_apply_trap].
  - congruence.
Qed.
