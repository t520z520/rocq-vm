From Stdlib Require Import ZArith Bool Lia.
From stdpp Require Import base decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacro IrqEquivSelect
  IrqEquivMtiComposition.

Open Scope Z_scope.

Definition mtvec_mode_supported (tvec : word64) : Prop :=
  bv_bit tvec 1%N = false.

Lemma mtvec_mode_supported_values tvec :
  mtvec_mode_supported tvec ->
  bv_extract 0 2 tvec = Z_to_bv 2 0 \/ bv_extract 0 2 tvec = Z_to_bv 2 1.
Proof.
  unfold mtvec_mode_supported. intro Hbit.
  assert (Hb : bv_bit (bv_extract 0 2 tvec) 1 = false).
  { rewrite (bv_bit_extract_gen 64 0 2 tvec 1) by lia. exact Hbit. }
  destruct (bv_extract 0 2 tvec) as [v Hv] eqn:Ht.
  pose proof (proj1 (bv_wf_in_range 2 v) Hv) as Hv4.
  change (0 <= v < 4) in Hv4.
  change (Z.testbit v 1 = false) in Hb.
  assert (Hv01 : v = 0 \/ v = 1).
  { assert (Hcases : v = 0 \/ v = 1 \/ v = 2 \/ v = 3) by lia.
    destruct Hcases as [-> | [-> | [-> | ->]]]; auto; discriminate. }
  destruct Hv01 as [-> | ->]; [left | right]; apply bv_eq; reflexivity.
Qed.

Lemma legalize_xtvec_preserves_mode old new :
  mtvec_mode_supported old -> mtvec_mode_supported (legalize_xtvec old new).
Proof.
  unfold mtvec_mode_supported, legalize_xtvec.
  intro Hold. cbn zeta.
  destruct (bool_decide _) eqn:Hlegal.
  - apply bool_decide_eq_true in Hlegal. destruct Hlegal as [Hm|Hm]; rewrite Hm;
      rewrite bv_bit_or_64, bv_bit_and_64, bv_bit_not_64 by lia;
      change (orb (andb (bv_bit new 1) false) false = false);
      now rewrite andb_false_r.
  - rewrite bv_bit_or_64, !bv_bit_and_64, bv_bit_not_64 by lia.
    rewrite Hold.
    change (orb (andb (bv_bit new 1) false) (andb false true) = false).
    now rewrite andb_false_r.
Qed.

Local Ltac solve_mtvec_csr_write H Hold :=
  lazymatch type of H with
  | Some _ = Some _ =>
      inversion H; subst; first [exact Hold | now apply legalize_xtvec_preserves_mode]
  | None = Some _ => discriminate H
  | (if ?c then _ else _) = Some _ =>
      destruct c; cbn beta iota zeta in H; solve_mtvec_csr_write H Hold
  | _ =>
      match goal with p : positive |- _ =>
        destruct p; cbn beta iota zeta in H; solve_mtvec_csr_write H Hold
      end
  end.

Lemma csr_write_preserves_mtvec_mode cs priv addr v cs' :
  csr_write cs priv addr v = Some cs' ->
  mtvec_mode_supported (csr_mtvec cs) ->
  mtvec_mode_supported (csr_mtvec cs').
Proof.
  intros Hwrite Hold. unfold csr_write in Hwrite.
  destruct (csr_is_readonly addr); try discriminate Hwrite.
  destruct (priv_le (csr_min_priv addr) priv); try discriminate Hwrite.
  destruct (bv_unsigned addr) as [|p|p]; cbn beta iota zeta in Hwrite;
    solve_mtvec_csr_write Hwrite Hold.
Qed.

Local Lemma apply_trap_preserves_mtvec h is_irq code tval :
  csr_mtvec (hart_csr (apply_trap h is_irq code tval)) = csr_mtvec (hart_csr h).
Proof.
  unfold apply_trap, take_trap. cbn beta zeta.
  destruct (_ && _); reflexivity.
Qed.

Local Lemma bump_mtvec retired cs :
  csr_mtvec (bump_counters retired cs) = csr_mtvec cs.
Proof. reflexivity. Qed.

Local Lemma bump_with_mtvec cy ir cs :
  csr_mtvec (bump_counters_with cy ir cs) = csr_mtvec cs.
Proof. reflexivity. Qed.

Local Lemma accrue_fflags_preserves_mtvec cs flags :
  csr_mtvec (accrue_fflags cs flags) = csr_mtvec cs.
Proof. unfold accrue_fflags. cbn beta zeta. destruct (bool_decide _); reflexivity. Qed.

Local Lemma step_waiting_wfi_preserves_mtvec irqs mtime h :
  csr_mtvec (hart_csr (step_waiting_wfi irqs mtime h)) = csr_mtvec (hart_csr h).
Proof.
  unfold step_waiting_wfi.
  destruct (bool_decide _), (irq_exit_wfi irqs), (wfi_tw_fault h);
    try reflexivity; apply apply_trap_preserves_mtvec.
Qed.

Local Lemma write_xreg_preserves_csr h r value :
  hart_csr (write_xreg h r value) = hart_csr h.
Proof. unfold write_xreg. destruct (bool_decide _); reflexivity. Qed.

Local Lemma csr_latch_preserves_mtvec addr mtime before after :
  csr_mtvec (csr_latch_stip_on_stce_disable addr mtime before after) = csr_mtvec after.
Proof. unfold csr_latch_stip_on_stce_disable. destruct (_ && _); reflexivity. Qed.

Theorem hart_step_preserves_mtvec_mode {FO : FloatOps} cfg irqs mtime h ev h' :
  hart_step cfg irqs mtime h ev h' ->
  mtvec_mode_supported (csr_mtvec (hart_csr h)) ->
  mtvec_mode_supported (csr_mtvec (hart_csr h')).
Proof.
  intros Hstep Hmode. destruct Hstep; try exact Hmode;
    try solve [rewrite apply_trap_preserves_mtvec; exact Hmode];
    try solve [rewrite step_waiting_wfi_preserves_mtvec; exact Hmode].
  all: try solve [unfold enter_wfi; destruct (cfg_wfi_is_nop cfg); exact Hmode].
  all: try solve [unfold exec_mret, exec_sret; cbn beta zeta; exact Hmode].
  all: try unfold h2 in *; try unfold h1 in *.
  all: cbn [retire_to retire_csr_to set_pc set_csr set_tlb set_icache
    set_sbuf set_reservation set_wait write_freg bump_counters bump_counters_with
    set_counters hart_csr];
    repeat rewrite write_xreg_preserves_csr;
    rewrite ?bump_mtvec, ?bump_with_mtvec;
    cbn [set_csr hart_csr];
    rewrite ?accrue_fflags_preserves_mtvec;
    try exact Hmode.
  all: match goal with
  | Hwrite : (if ?do_write then csr_write _ _ _ _ = Some _ else _) |- _ =>
    try unfold after; destruct do_write; cbn beta iota zeta in *;
    rewrite ?csr_latch_preserves_mtvec;
    first [eapply csr_write_preserves_mtvec_mode; eassumption | now rewrite Hwrite]
  end.
Qed.

Corollary paired_steps_preserve_mtvec_mode {FO : FloatOps} {B : Type}
    cfg irqs mtime (bus : BusSlaveRel B) h b txns h' b' :
  paired_steps cfg irqs mtime bus h b txns h' b' ->
  mtvec_mode_supported (csr_mtvec (hart_csr h)) ->
  mtvec_mode_supported (csr_mtvec (hart_csr h')).
Proof.
  induction 1 as [h b | h b ev h1 b1 ts h2 b2 Hstep Hbus Htail IH].
  - exact (fun H => H).
  - intro H. apply IH. eapply hart_step_preserves_mtvec_mode; eassumption.
Qed.
