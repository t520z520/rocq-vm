(** * Reachable source machine environment configuration has only FIOM and STCE *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import base decidable gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BoardHartInvariant MisaPreservation IrqEquivSelect
  SailBridge ScalarAccessMenvcfgWriteMask.

Open Scope Z_scope.

Section MenvcfgInvariant.
Context (P : word64 -> Prop).
Hypothesis Hmask : forall value, P (bv_and value menvcfg_writable_mask).
Hypothesis Hzero : P (Z_to_bv 64 0).

Definition csr_menvcfg_satisfies (cs : CsrState) : Prop :=
  P (csr_menvcfg cs).

Definition hart_menvcfg_satisfies (h : HartState) : Prop :=
  csr_menvcfg_satisfies (hart_csr h).

Local Ltac solve_menvcfg_guard_csr_write Hwrite Hclear Hmask :=
  lazymatch type of Hwrite with
  | Some _ = Some _ =>
      injection Hwrite as <-;
      cbn [dirty_fs csr_menvcfg];
      first [exact Hclear | apply Hmask]
  | None = Some _ => discriminate Hwrite
  | (if ?cond then _ else _) = Some _ =>
      destruct cond; cbn beta iota zeta in Hwrite; solve_menvcfg_guard_csr_write Hwrite Hclear Hmask
  | _ =>
      match goal with p : positive |- _ =>
        destruct p; cbn beta iota zeta in Hwrite; solve_menvcfg_guard_csr_write Hwrite Hclear Hmask
      end
  end.

Lemma csr_write_preserves_menvcfg_satisfies cs priv addr value cs' :
  csr_write cs priv addr value = Some cs' ->
  csr_menvcfg_satisfies cs -> csr_menvcfg_satisfies cs'.
Proof.
  intros Hwrite Hclear. unfold csr_write in Hwrite.
  destruct (csr_is_readonly addr || negb (priv_le (csr_min_priv addr) priv))%bool;
    try discriminate Hwrite.
  unfold csr_menvcfg_satisfies in *.
  destruct (bv_unsigned addr) as [|p|p]; cbn beta iota zeta in Hwrite;
    solve_menvcfg_guard_csr_write Hwrite Hclear Hmask.
Qed.

Local Lemma menvcfg_guard_trap h irq code value :
  hart_menvcfg_satisfies h -> hart_menvcfg_satisfies (apply_trap h irq code value).
Proof.
  unfold hart_menvcfg_satisfies, csr_menvcfg_satisfies, apply_trap, take_trap.
  cbn beta zeta. intros Hclear. destruct (_ && _); exact Hclear.
Qed.

Local Lemma menvcfg_guard_waiting irqs mtime h :
  hart_menvcfg_satisfies h -> hart_menvcfg_satisfies (step_waiting_wfi irqs mtime h).
Proof.
  intro Hclear. unfold step_waiting_wfi.
  destruct (bool_decide _), (irq_exit_wfi irqs), (wfi_tw_fault h);
    first [exact Hclear | now apply menvcfg_guard_trap].
Qed.

Local Lemma menvcfg_guard_bump cycle retired cs :
  csr_menvcfg_satisfies (bump_counters_with cycle retired cs) <-> csr_menvcfg_satisfies cs.
Proof. reflexivity. Qed.

Local Lemma menvcfg_guard_retire retired cs :
  csr_menvcfg_satisfies (bump_counters retired cs) <-> csr_menvcfg_satisfies cs.
Proof. reflexivity. Qed.

Local Lemma menvcfg_guard_accrue cs flags :
  csr_menvcfg_satisfies (accrue_fflags cs flags) <-> csr_menvcfg_satisfies cs.
Proof. unfold accrue_fflags. destruct (bool_decide _); reflexivity. Qed.

Local Lemma menvcfg_guard_dirty cs :
  csr_menvcfg_satisfies (dirty_fs cs) <-> csr_menvcfg_satisfies cs.
Proof. reflexivity. Qed.

Local Lemma menvcfg_guard_latch addr mtime before after :
  csr_menvcfg_satisfies (csr_latch_stip_on_stce_disable addr mtime before after) <->
  csr_menvcfg_satisfies after.
Proof. unfold csr_latch_stip_on_stce_disable. destruct (_ && _); reflexivity. Qed.

Lemma hart_step_using_preserves_menvcfg_satisfies `{FloatOps}
    translate E (emit : HartOutcome -> HartEvent -> E) cfg irqs mtime h event h' :
  hart_step_using translate E emit cfg irqs mtime h event h' ->
  hart_menvcfg_satisfies h -> hart_menvcfg_satisfies h'.
Proof.
  intro Hstep. destruct Hstep; intro Hclear; try exact Hclear;
    try solve [now apply menvcfg_guard_trap]; try solve [now apply menvcfg_guard_waiting].
  all: try solve [unfold enter_wfi; destruct (cfg_wfi_is_nop cfg); exact Hclear].
  all: try solve [unfold exec_mret, exec_sret; cbn beta zeta; exact Hclear].
  all: unfold hart_menvcfg_satisfies in *; try unfold h2 in *; try unfold h1 in *.
  all: cbn [retire_to retire_csr_to set_pc set_csr set_tlb set_icache set_sbuf
    set_reservation set_wait write_freg bump_counters hart_csr];
    repeat rewrite MisaPreservation.write_xreg_preserves_csr;
    cbn [set_csr hart_csr]; rewrite ?menvcfg_guard_bump, ?menvcfg_guard_accrue, ?menvcfg_guard_dirty;
    try exact Hclear.
  all: try solve [match goal with
  | Hwrite : (if ?do_write then csr_write _ _ _ _ = Some _ else _) |- _ =>
      try unfold after; destruct do_write; cbn beta iota zeta in *;
      rewrite ?menvcfg_guard_bump, ?menvcfg_guard_latch;
      first [eapply csr_write_preserves_menvcfg_satisfies; eassumption | now rewrite Hwrite]
  end].
  all: now rewrite menvcfg_guard_retire, menvcfg_guard_accrue, ?menvcfg_guard_dirty.
Qed.

Theorem reachable_board_hart_menvcfg_satisfies `{FloatOps} board pc dtb ram disk sectors sys :
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  board_harts_satisfy hart_menvcfg_satisfies (sys_harts sys).
Proof.
  apply reachable_board_harts_satisfy.
  - intros h rsrv Hclear. exact Hclear.
  - intros hid before h event h' Hstep Hclear. unfold board_hart_step in Hstep.
    destruct (vb_sail_profile board).
    + exact (hart_step_using_preserves_menvcfg_satisfies translate_addr_direct HartEvent
        (fun _ ev => ev) _ _ _ _ _ _ Hstep Hclear).
    + exact (hart_step_using_preserves_menvcfg_satisfies translate_addr HartEvent
        (fun _ ev => ev) _ _ _ _ _ _ Hstep Hclear).
  - intro hid. exact Hzero.
Qed.


End MenvcfgInvariant.

Theorem reachable_board_hart_menvcfg_fiom_stce_only `{FloatOps}
    board pc dtb ram disk sectors sys hid h :
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_harts sys !! hid = Some h ->
  scalar_menvcfg_fiom_stce_only (csr_menvcfg (hart_csr h)).
Proof.
  intros Hreach Hlookup.
  eapply (reachable_board_hart_menvcfg_satisfies scalar_menvcfg_fiom_stce_only);
    [|exists false, false; reflexivity | exact Hreach | exact Hlookup].
  intro value. rewrite scalar_menvcfg_source_mask_fields.
  exists (bv_bit value 0), (bv_bit value 63). reflexivity.
Qed.
