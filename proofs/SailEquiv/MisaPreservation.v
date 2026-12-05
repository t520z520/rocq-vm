From Stdlib Require Import ZArith Bool.
From stdpp Require Import base decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacro.

Open Scope Z_scope.

Local Ltac solve_misa_csr_write H :=
  lazymatch type of H with
  | Some _ = Some _ => inversion H; reflexivity
  | None = Some _ => discriminate H
  | (if ?c then _ else _) = Some _ =>
    destruct c; cbn beta iota zeta in H; solve_misa_csr_write H
  | _ =>
    match goal with p : positive |- _ =>
      destruct p; cbn beta iota zeta in H; solve_misa_csr_write H
    end
  end.

(** The target profile ignores writes to the MISA value itself. The
    updates performed by other supported CSR writes preserve the field. *)
Lemma csr_write_preserves_misa cs priv addr v cs' :
  csr_write cs priv addr v = Some cs' ->
  csr_misa cs' = csr_misa cs.
Proof.
  intro Hwrite. unfold csr_write in Hwrite.
  destruct (csr_is_readonly addr); try discriminate Hwrite.
  destruct (priv_le (csr_min_priv addr) priv); try discriminate Hwrite.
  destruct (bv_unsigned addr) as [|p|p]; cbn beta iota zeta in Hwrite;
    solve_misa_csr_write Hwrite.
Qed.

Local Lemma apply_trap_preserves_misa h is_irq code tval :
  csr_misa (hart_csr (apply_trap h is_irq code tval)) = csr_misa (hart_csr h).
Proof.
  unfold apply_trap, take_trap. cbn beta zeta.
  destruct (_ && _); reflexivity.
Qed.

Local Lemma bump_misa retired cs :
  csr_misa (bump_counters retired cs) = csr_misa cs.
Proof. reflexivity. Qed.

Local Lemma bump_with_misa cy ir cs :
  csr_misa (bump_counters_with cy ir cs) = csr_misa cs.
Proof. reflexivity. Qed.

Local Lemma accrue_fflags_preserves_misa cs flags :
  csr_misa (accrue_fflags cs flags) = csr_misa cs.
Proof. unfold accrue_fflags. cbn beta zeta. destruct (bool_decide _); reflexivity. Qed.

Local Lemma step_waiting_wfi_preserves_misa irqs mtime h :
  csr_misa (hart_csr (step_waiting_wfi irqs mtime h)) = csr_misa (hart_csr h).
Proof.
  unfold step_waiting_wfi.
  destruct (bool_decide _), (irq_exit_wfi irqs), (wfi_tw_fault h);
    try reflexivity; apply apply_trap_preserves_misa.
Qed.

Local Lemma write_xreg_preserves_csr h r value :
  hart_csr (write_xreg h r value) = hart_csr h.
Proof. unfold write_xreg. destruct (bool_decide _); reflexivity. Qed.

Local Lemma csr_latch_preserves_misa addr mtime before after :
  csr_misa (csr_latch_stip_on_stce_disable addr mtime before after) = csr_misa after.
Proof. unfold csr_latch_stip_on_stce_disable. destruct (_ && _); reflexivity. Qed.

Theorem hart_step_preserves_misa `{FloatOps} cfg irqs mtime h ev h' :
  hart_step cfg irqs mtime h ev h' ->
  csr_misa (hart_csr h') = csr_misa (hart_csr h).
Proof.
  intro Hstep. destruct Hstep; try reflexivity;
    try apply apply_trap_preserves_misa;
    try apply step_waiting_wfi_preserves_misa.
  all: try solve [unfold enter_wfi; destruct (cfg_wfi_is_nop cfg); reflexivity].
  all: try solve [unfold exec_mret, exec_sret; cbn beta zeta; reflexivity].
  all: try solve [rewrite apply_trap_preserves_misa; reflexivity].
  all: try unfold h2 in *; try unfold h1 in *.
  all: cbn [retire_to retire_csr_to set_pc set_csr set_tlb set_icache
    set_sbuf set_reservation set_wait write_freg bump_counters bump_counters_with
    set_counters hart_csr];
    repeat rewrite write_xreg_preserves_csr;
    rewrite ?bump_misa, ?bump_with_misa;
    cbn [set_csr hart_csr];
    rewrite ?accrue_fflags_preserves_misa;
    try (unfold dirty_fs; reflexivity).
  all: match goal with
  | Hwrite : (if ?do_write then csr_write _ _ _ _ = Some _ else _) |- _ =>
    try unfold after; destruct do_write; cbn beta iota zeta in *;
    rewrite ?csr_latch_preserves_misa;
    first [eapply csr_write_preserves_misa; exact Hwrite | now rewrite Hwrite]
  end.
Qed.

Corollary paired_steps_preserve_misa `{FloatOps} {B : Type} cfg irqs mtime
    (bus : BusSlaveRel B) h b txns h' b' :
  paired_steps cfg irqs mtime bus h b txns h' b' ->
  csr_misa (hart_csr h') = csr_misa (hart_csr h).
Proof.
  induction 1 as [|h b ev h1 b1 ts h2 b2 Hstep Hbus Htail IH].
  - reflexivity.
  - rewrite IH. exact (hart_step_preserves_misa cfg irqs mtime h ev h1 Hstep).
Qed.
