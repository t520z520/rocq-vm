(** * Paired supervisor [stval] write agreement

    This file is the narrow follow-up to the checked supervisor-CSR slice in
    [CsrEquiv_SupervisorRw.v].  It pairs an actual Sail [write_CSR] run for
    [stval] (0x143) with the handwritten [csr_write], and shows that the
    resulting register state still satisfies [R_supervisor_csrs].

    The first theorem, [sail_write_stval_agrees], is deliberately the minimal
    milestone: it reuses the already checked exact Sail run
    [sail_write_stval_exact] and repeats the [sscratch] frame proof from
    [CsrEquiv_SupervisorRw.v] for the [stval] register.

    The second theorem, [doCSR_csrrw_stval_agrees], is the specialised
    machine-mode CSRRW pairing.  It composes the checked body-level theorem
    [doCSR_csrrw_stval_machine] with the [R_supervisor_csrs] write frame and
    with [R_xregs], following [doCSR_csrrw_mscratch_agrees] in
    [CsrEquiv_PlainRw.v].

    No new axioms or admits are introduced. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailWordOps XRegBridge ClockBridge SailPostlude
  CsrEquiv_PlainRw CsrEquiv_SupervisorRw HartStateEquiv.

Import ListNotations.
Open Scope Z_scope.

Local Instance stval_regidx_eq_dec : EqDecision ST.regidx :=
  ST.Decidable_eq_regidx.
Local Instance stval_access_eq_dec : EqDecision ST.CSRAccessType :=
  ST.Decidable_eq_CSRAccessType.

(** ** [csr_write] on [stval]: value and frame lemmas *)

Lemma csr_write_stval_value cs cs' v :
  csr_write cs PrivM plain_stval_addr v = Some cs' ->
  csr_stval cs' = v.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_stval_preserves_stvec cs cs' v :
  csr_write cs PrivM plain_stval_addr v = Some cs' ->
  csr_stvec cs' = csr_stvec cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_stval_preserves_sscratch cs cs' v :
  csr_write cs PrivM plain_stval_addr v = Some cs' ->
  csr_sscratch cs' = csr_sscratch cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_stval_preserves_sepc cs cs' v :
  csr_write cs PrivM plain_stval_addr v = Some cs' ->
  csr_sepc cs' = csr_sepc cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_stval_preserves_scause cs cs' v :
  csr_write cs PrivM plain_stval_addr v = Some cs' ->
  csr_scause cs' = csr_scause cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_stval_preserves_satp cs cs' v :
  csr_write cs PrivM plain_stval_addr v = Some cs' ->
  csr_satp cs' = csr_satp cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_stval_preserves_scounteren cs cs' v :
  csr_write cs PrivM plain_stval_addr v = Some cs' ->
  csr_scounteren cs' = csr_scounteren cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_stval_preserves_senvcfg cs cs' v :
  csr_write cs PrivM plain_stval_addr v = Some cs' ->
  csr_senvcfg cs' = csr_senvcfg cs.
Proof. intro H. inversion H. reflexivity. Qed.

Lemma csr_write_stval_preserves_stimecmp cs cs' v :
  csr_write cs PrivM plain_stval_addr v = Some cs' ->
  csr_stimecmp cs' = csr_stimecmp cs.
Proof. intro H. inversion H. reflexivity. Qed.

(** ** The supervisor-CSR frame for an [stval] write *)

Lemma R_supervisor_csrs_stval_write cs cs' s v :
  R_supervisor_csrs cs s ->
  csr_write cs PrivM plain_stval_addr v = Some cs' ->
  R_supervisor_csrs cs' (ST.register_set plain_stval_reg v s).
Proof.
  intros H Hw.
  destruct H as [Hstvec Hss Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg
    Hstimecmp].
  constructor.
  - unfold plain_stval_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_stval_preserves_stvec cs cs' v Hw). exact Hstvec.
    + apply register_bitvector_64_beq_false. rewrite stvec_num_eq, stval_num_eq. lia.
  - unfold plain_stval_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_stval_preserves_sscratch cs cs' v Hw). exact Hss.
    + apply register_bitvector_64_beq_false. rewrite sscratch_num_eq, stval_num_eq. lia.
  - unfold plain_stval_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_stval_preserves_sepc cs cs' v Hw). exact Hsepc.
    + apply register_bitvector_64_beq_false. rewrite sepc_num_eq, stval_num_eq. lia.
  - unfold plain_stval_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_stval_preserves_scause cs cs' v Hw). exact Hscause.
    + apply register_bitvector_64_beq_false. rewrite scause_num_eq, stval_num_eq. lia.
  - unfold plain_stval_reg. rewrite register_lookup_set_same.
    symmetry. exact (csr_write_stval_value cs cs' v Hw).
  - unfold plain_stval_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_stval_preserves_satp cs cs' v Hw). exact Hsatp.
    + apply register_bitvector_64_beq_false. rewrite satp_num_eq, stval_num_eq. lia.
  - unfold plain_stval_reg. rewrite register_lookup_set_other by reflexivity.
    rewrite (csr_write_stval_preserves_scounteren cs cs' v Hw). exact Hscounteren.
  - unfold plain_stval_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_stval_preserves_senvcfg cs cs' v Hw). exact Hsenvcfg.
    + apply register_bitvector_64_beq_false. rewrite senvcfg_num_eq, stval_num_eq. lia.
  - unfold plain_stval_reg. rewrite register_lookup_set_other.
    + rewrite (csr_write_stval_preserves_stimecmp cs cs' v Hw). exact Hstimecmp.
    + apply register_bitvector_64_beq_false. rewrite stimecmp_num_eq, stval_num_eq. lia.
Qed.

(** ** Primary milestone: paired Sail [write_CSR] / handwritten [csr_write] *)

Theorem sail_write_stval_agrees s cs cs' v :
  R_supervisor_csrs cs s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  csr_write cs PrivM plain_stval_addr v = Some cs' ->
  exists tr,
    sail_run (with_registers reject_effects)
      (Sail.write_CSR plain_stval_addr v) s
      (@Values.Ok word64 unit v) (ST.register_set plain_stval_reg v s) tr /\
    R_supervisor_csrs cs' (ST.register_set plain_stval_reg v s) /\
    ST.register_lookup plain_stval_reg
      (ST.register_set plain_stval_reg v s) = csr_stval cs'.
Proof.
  intros Hrel Hpriv Hwrite.
  destruct (sail_write_stval_exact reject_effects s v Hpriv) as [tr Hrun].
  exists tr. split; [exact Hrun |]. split.
  - apply (R_supervisor_csrs_stval_write cs cs' s v); assumption.
  - rewrite register_lookup_set_same.
    symmetry. exact (csr_write_stval_value cs cs' v Hwrite).
Qed.

(** ** [R_supervisor_csrs] and [R_xregs] framing across [sail_xwrite] *)

Lemma R_supervisor_csrs_xwrite cs s rd w :
  R_supervisor_csrs cs s ->
  R_supervisor_csrs cs (sail_xwrite s rd w).
Proof.
  intros H. destruct H as [Hstvec Hss Hsepc Hscause Hstval Hsatp Hscounteren
    Hsenvcfg Hstimecmp].
  constructor.
  - erewrite sail_xwrite_lookup_other; [exact Hstvec |].
    intros x Hx. apply register_bitvector_64_beq_false.
    pose proof (sail_xreg_ordinal_range rd x Hx) as Hr.
    rewrite stvec_num_eq. lia.
  - erewrite sail_xwrite_lookup_other; [exact Hss |].
    intros x Hx. apply register_bitvector_64_beq_false.
    pose proof (sail_xreg_ordinal_range rd x Hx) as Hr.
    rewrite sscratch_num_eq. lia.
  - erewrite sail_xwrite_lookup_other; [exact Hsepc |].
    intros x Hx. apply register_bitvector_64_beq_false.
    pose proof (sail_xreg_ordinal_range rd x Hx) as Hr.
    rewrite sepc_num_eq. lia.
  - erewrite sail_xwrite_lookup_other; [exact Hscause |].
    intros x Hx. apply register_bitvector_64_beq_false.
    pose proof (sail_xreg_ordinal_range rd x Hx) as Hr.
    rewrite scause_num_eq. lia.
  - erewrite sail_xwrite_lookup_other; [exact Hstval |].
    intros x Hx. apply register_bitvector_64_beq_false.
    pose proof (sail_xreg_ordinal_range rd x Hx) as Hr.
    rewrite stval_num_eq. lia.
  - erewrite sail_xwrite_lookup_other; [exact Hsatp |].
    intros x Hx. apply register_bitvector_64_beq_false.
    pose proof (sail_xreg_ordinal_range rd x Hx) as Hr.
    rewrite satp_num_eq. lia.
  - erewrite sail_xwrite_lookup_other; [exact Hscounteren |].
    intros x Hx. reflexivity.
  - erewrite sail_xwrite_lookup_other; [exact Hsenvcfg |].
    intros x Hx. apply register_bitvector_64_beq_false.
    pose proof (sail_xreg_ordinal_range rd x Hx) as Hr.
    rewrite senvcfg_num_eq. lia.
  - erewrite sail_xwrite_lookup_other; [exact Hstimecmp |].
    intros x Hx. apply register_bitvector_64_beq_false.
    pose proof (sail_xreg_ordinal_range rd x Hx) as Hr.
    rewrite stimecmp_num_eq. lia.
Qed.

Lemma R_xregs_write_stval_state h s v :
  R_xregs h s -> R_xregs h (ST.register_set plain_stval_reg v s).
Proof.
  intros H r. unfold sail_xread.
  destruct (sail_xreg r) as [x|] eqn:Hx.
  - rewrite register_lookup_set_other.
    + rewrite (H r). unfold sail_xread. rewrite Hx. reflexivity.
    + apply register_bitvector_64_beq_false.
      pose proof (sail_xreg_ordinal_range r x Hx) as Hr.
      rewrite stval_num_eq. lia.
  - rewrite (H r). unfold sail_xread. rewrite Hx. reflexivity.
Qed.

Lemma R_xregs_xwrite_stval h s rd v w :
  R_xregs h s ->
  R_xregs (write_xreg h rd v)
    (sail_xwrite (ST.register_set plain_stval_reg w s) rd v).
Proof.
  intro H. apply R_xregs_write. now apply R_xregs_write_stval_state.
Qed.

Lemma R_sc_stval_write_xwrite cs cs' s v rd w :
  R_supervisor_csrs cs s ->
  csr_write cs PrivM plain_stval_addr v = Some cs' ->
  ST.register_lookup plain_stval_reg
    (sail_xwrite (ST.register_set plain_stval_reg v s) rd w) = csr_stval cs'.
Proof.
  intros H Hw. exact (R_sc_stval cs' _
    (R_supervisor_csrs_xwrite cs' (ST.register_set plain_stval_reg v s) rd w
      (R_supervisor_csrs_stval_write cs cs' s v H Hw))).
Qed.

(** ** Specialised machine-mode CSRRW pairing for [stval]

    The only environmental premise beyond the register and CSR relations is
    the concrete successful run of Sail's [Ext_S] access check, exactly as in
    the checked [doCSR_csrrw_stval_machine] theorem. *)

Theorem doCSR_csrrw_stval_agrees h s cs cs' rd (src : word64) b
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (HS : exists tr, sail_run (with_registers reject_effects)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr)
    (Hx : R_xregs h s)
    (Hrel : R_supervisor_csrs cs s)
    (Hwrite : csr_write cs PrivM plain_stval_addr src = Some cs') :
  exists s_body tr,
    sail_run (with_registers reject_effects)
      (Sail.doCSR plain_stval_addr src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS s_body tr /\
    s_body =
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
       then sail_xwrite (ST.register_set plain_stval_reg src s) rd
         (Sail.zeros' 64)
       else sail_xwrite (ST.register_set plain_stval_reg src s) rd
         (ST.register_lookup plain_stval_reg s)) /\
    R_supervisor_csrs cs' s_body /\
    ST.register_lookup plain_stval_reg s_body = csr_stval cs' /\
    R_xregs
      (write_xreg h rd
        (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
         then Sail.zeros' 64
         else ST.register_lookup plain_stval_reg s)) s_body.
Proof.
  destruct (doCSR_csrrw_stval_machine reject_effects s rd src b Hpriv HS)
    as [tr Hrun].
  exists (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
          then sail_xwrite (ST.register_set plain_stval_reg src s) rd
            (Sail.zeros' 64)
          else sail_xwrite (ST.register_set plain_stval_reg src s) rd
            (ST.register_lookup plain_stval_reg s)), tr.
  split; [exact Hrun |]. split; [reflexivity |].
  destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg) eqn:Hz.
  - split.
    + apply R_supervisor_csrs_xwrite.
      apply (R_supervisor_csrs_stval_write cs cs' s src Hrel Hwrite).
    + split.
      * apply (R_sc_stval_write_xwrite cs cs' s src rd (Sail.zeros' 64));
          assumption.
      * apply R_xregs_xwrite_stval. exact Hx.
  - split.
    + apply R_supervisor_csrs_xwrite.
      apply (R_supervisor_csrs_stval_write cs cs' s src Hrel Hwrite).
    + split.
      * apply (R_sc_stval_write_xwrite cs cs' s src rd
          (ST.register_lookup plain_stval_reg s)); assumption.
      * apply R_xregs_xwrite_stval. exact Hx.
Qed.
