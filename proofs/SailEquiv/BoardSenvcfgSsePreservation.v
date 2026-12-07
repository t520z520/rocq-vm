(** * Reachable source supervisor environment configuration has SSE clear *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import base decidable gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BoardHartInvariant MisaPreservation IrqEquivSelect
  SailBridge.

Open Scope Z_scope.

Definition csr_senvcfg_sse_clear (cs : CsrState) : Prop :=
  bv_bit (csr_senvcfg cs) 3 = false.

Definition hart_senvcfg_sse_clear (h : HartState) : Prop :=
  csr_senvcfg_sse_clear (hart_csr h).

Local Lemma senvcfg_sse_and_clear value :
  bv_bit (bv_and value senvcfg_writable_mask) 3 = false.
Proof.
  rewrite bv_bit_and_64 by lia.
  change ((bv_bit value 3 && false)%bool = false).
  apply andb_false_r.
Qed.

Section SenvcfgInvariant.
Context (P : word64 -> Prop).
Hypothesis Hmask : forall value, P (bv_and value senvcfg_writable_mask).
Hypothesis Hzero : P (Z_to_bv 64 0).

Definition csr_senvcfg_satisfies (cs : CsrState) : Prop :=
  P (csr_senvcfg cs).

Definition hart_senvcfg_satisfies (h : HartState) : Prop :=
  csr_senvcfg_satisfies (hart_csr h).

Local Ltac solve_senvcfg_guard_csr_write Hwrite Hclear Hmask :=
  lazymatch type of Hwrite with
  | Some _ = Some _ =>
      injection Hwrite as <-;
      cbn [dirty_fs csr_senvcfg];
      first [exact Hclear | apply Hmask]
  | None = Some _ => discriminate Hwrite
  | (if ?cond then _ else _) = Some _ =>
      destruct cond; cbn beta iota zeta in Hwrite; solve_senvcfg_guard_csr_write Hwrite Hclear Hmask
  | _ =>
      match goal with p : positive |- _ =>
        destruct p; cbn beta iota zeta in Hwrite; solve_senvcfg_guard_csr_write Hwrite Hclear Hmask
      end
  end.

Lemma csr_write_preserves_senvcfg_satisfies cs priv addr value cs' :
  csr_write cs priv addr value = Some cs' ->
  csr_senvcfg_satisfies cs -> csr_senvcfg_satisfies cs'.
Proof.
  intros Hwrite Hclear. unfold csr_write in Hwrite.
  destruct (csr_is_readonly addr || negb (priv_le (csr_min_priv addr) priv))%bool;
    try discriminate Hwrite.
  unfold csr_senvcfg_satisfies in *.
  destruct (bv_unsigned addr) as [|p|p]; cbn beta iota zeta in Hwrite;
    solve_senvcfg_guard_csr_write Hwrite Hclear Hmask.
Qed.

Local Lemma senvcfg_guard_trap h irq code value :
  hart_senvcfg_satisfies h -> hart_senvcfg_satisfies (apply_trap h irq code value).
Proof.
  unfold hart_senvcfg_satisfies, csr_senvcfg_satisfies, apply_trap, take_trap.
  cbn beta zeta. intros Hclear. destruct (_ && _); exact Hclear.
Qed.

Local Lemma senvcfg_guard_waiting irqs mtime h :
  hart_senvcfg_satisfies h -> hart_senvcfg_satisfies (step_waiting_wfi irqs mtime h).
Proof.
  intro Hclear. unfold step_waiting_wfi.
  destruct (bool_decide _), (irq_exit_wfi irqs), (wfi_tw_fault h);
    first [exact Hclear | now apply senvcfg_guard_trap].
Qed.

Local Lemma senvcfg_guard_bump cycle retired cs :
  csr_senvcfg_satisfies (bump_counters_with cycle retired cs) <-> csr_senvcfg_satisfies cs.
Proof. reflexivity. Qed.

Local Lemma senvcfg_guard_retire retired cs :
  csr_senvcfg_satisfies (bump_counters retired cs) <-> csr_senvcfg_satisfies cs.
Proof. reflexivity. Qed.

Local Lemma senvcfg_guard_accrue cs flags :
  csr_senvcfg_satisfies (accrue_fflags cs flags) <-> csr_senvcfg_satisfies cs.
Proof. unfold accrue_fflags. destruct (bool_decide _); reflexivity. Qed.

Local Lemma senvcfg_guard_dirty cs :
  csr_senvcfg_satisfies (dirty_fs cs) <-> csr_senvcfg_satisfies cs.
Proof. reflexivity. Qed.

Local Lemma senvcfg_guard_latch addr mtime before after :
  csr_senvcfg_satisfies (csr_latch_stip_on_stce_disable addr mtime before after) <->
  csr_senvcfg_satisfies after.
Proof. unfold csr_latch_stip_on_stce_disable. destruct (_ && _); reflexivity. Qed.

Lemma hart_step_using_preserves_senvcfg_satisfies `{FloatOps}
    translate E (emit : HartOutcome -> HartEvent -> E) cfg irqs mtime h event h' :
  hart_step_using translate E emit cfg irqs mtime h event h' ->
  hart_senvcfg_satisfies h -> hart_senvcfg_satisfies h'.
Proof.
  intro Hstep. destruct Hstep; intro Hclear; try exact Hclear;
    try solve [now apply senvcfg_guard_trap]; try solve [now apply senvcfg_guard_waiting].
  all: try solve [unfold enter_wfi; destruct (cfg_wfi_is_nop cfg); exact Hclear].
  all: try solve [unfold exec_mret, exec_sret; cbn beta zeta; exact Hclear].
  all: unfold hart_senvcfg_satisfies in *; try unfold h2 in *; try unfold h1 in *.
  all: cbn [retire_to retire_csr_to set_pc set_csr set_tlb set_icache set_sbuf
    set_reservation set_wait write_freg bump_counters hart_csr];
    repeat rewrite MisaPreservation.write_xreg_preserves_csr;
    cbn [set_csr hart_csr]; rewrite ?senvcfg_guard_bump, ?senvcfg_guard_accrue, ?senvcfg_guard_dirty;
    try exact Hclear.
  all: try solve [match goal with
  | Hwrite : (if ?do_write then csr_write _ _ _ _ = Some _ else _) |- _ =>
      try unfold after; destruct do_write; cbn beta iota zeta in *;
      rewrite ?senvcfg_guard_bump, ?senvcfg_guard_latch;
      first [eapply csr_write_preserves_senvcfg_satisfies; eassumption | now rewrite Hwrite]
  end].
  all: now rewrite senvcfg_guard_retire, senvcfg_guard_accrue, ?senvcfg_guard_dirty.
Qed.

Theorem reachable_board_hart_senvcfg_satisfies `{FloatOps} board pc dtb ram disk sectors sys :
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  board_harts_satisfy hart_senvcfg_satisfies (sys_harts sys).
Proof.
  apply reachable_board_harts_satisfy.
  - intros h rsrv Hclear. exact Hclear.
  - intros hid before h event h' Hstep Hclear. unfold board_hart_step in Hstep.
    destruct (vb_sail_profile board).
    + exact (hart_step_using_preserves_senvcfg_satisfies translate_addr_direct HartEvent
        (fun _ ev => ev) _ _ _ _ _ _ Hstep Hclear).
    + exact (hart_step_using_preserves_senvcfg_satisfies translate_addr HartEvent
        (fun _ ev => ev) _ _ _ _ _ _ Hstep Hclear).
  - intro hid. exact Hzero.
Qed.


End SenvcfgInvariant.

Lemma csr_write_preserves_senvcfg_sse_clear cs priv addr value cs' :
  csr_write cs priv addr value = Some cs' ->
  csr_senvcfg_sse_clear cs -> csr_senvcfg_sse_clear cs'.
Proof.
  exact (csr_write_preserves_senvcfg_satisfies (fun word => bv_bit word 3 = false)
    senvcfg_sse_and_clear cs priv addr value cs').
Qed.

Lemma hart_step_using_preserves_senvcfg_sse_clear `{FloatOps}
    translate E (emit : HartOutcome -> HartEvent -> E) cfg irqs mtime h event h' :
  hart_step_using translate E emit cfg irqs mtime h event h' ->
  hart_senvcfg_sse_clear h -> hart_senvcfg_sse_clear h'.
Proof.
  exact (hart_step_using_preserves_senvcfg_satisfies (fun word => bv_bit word 3 = false)
    senvcfg_sse_and_clear translate E emit cfg irqs mtime h event h').
Qed.

Theorem reachable_board_hart_senvcfg_sse_clear `{FloatOps} board pc dtb ram disk sectors sys :
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  board_harts_satisfy hart_senvcfg_sse_clear (sys_harts sys).
Proof.
  exact (reachable_board_hart_senvcfg_satisfies (fun word => bv_bit word 3 = false)
    senvcfg_sse_and_clear eq_refl board pc dtb ram disk sectors sys).
Qed.
