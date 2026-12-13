(** * Implemented mie bits are preserved from source reset. *)
From Stdlib Require Import ZArith Bool Lia Relations.Relation_Operators.
From stdpp Require Import base decidable gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacro IrqEquivSelect
  IrqEquivMtiComposition DirectRelaxedHartStep.
From RocqVMProofs.SailEquiv Require Import ScalarAccessMieGeneralMask.
From RocqVMProofs.SailEquiv Require BoardTrapVectorModes.

Open Scope Z_scope.

Local Lemma mie_bit_past_xlen (word : word64) (bit : N) :
  (64 <= bit)%N -> bv_bit word bit = false.
Proof.
  intro Hbit.
  unfold bv_bit.
  pose proof (bv_unsigned_in_range 64 word) as Hword.
  exact (proj1 (Z.bounded_iff_bits_nonneg 64 _ ltac:(lia) (proj1 Hword))
    (proj2 Hword) (Z.of_N bit) ltac:(lia)).
Qed.

Local Lemma sie_write_preserves_mie_support old value delegation :
  mie_write_old_supported old ->
  mie_write_old_supported (bv_masked_write old value (bv_and mie_mask delegation)).
Proof.
  intros Hold bit Hmask.
  destruct (N.ltb_spec bit 64) as [Hin|Hout]; [|now apply mie_bit_past_xlen].
  unfold bv_masked_write.
  rewrite bv_bit_or_64, !bv_bit_and_64, bv_bit_not_64, bv_bit_and_64 by exact Hin.
  rewrite Hmask, (Hold bit Hmask).
  now rewrite ?andb_false_l, ?andb_false_r.
Qed.

Local Ltac solve_mie_csr_write H Hold :=
  lazymatch type of H with
  | Some _ = Some _ =>
      inversion H; subst; first [exact Hold | apply mie_write_masked_supported | now apply sie_write_preserves_mie_support]
  | None = Some _ => discriminate H
  | (if ?c then _ else _) = Some _ =>
      destruct c; cbn beta iota zeta in H; solve_mie_csr_write H Hold
  | _ =>
      match goal with p : positive |- _ =>
        destruct p; cbn beta iota zeta in H; solve_mie_csr_write H Hold
      end
  end.

Lemma csr_write_preserves_mie_support cs priv addr v cs' :
  csr_write cs priv addr v = Some cs' ->
  mie_write_old_supported (csr_mie cs) ->
  mie_write_old_supported (csr_mie cs').
Proof.
  intros Hwrite Hold. unfold csr_write in Hwrite.
  destruct (csr_is_readonly addr); try discriminate Hwrite.
  destruct (priv_le (csr_min_priv addr) priv); try discriminate Hwrite.
  destruct (bv_unsigned addr) as [|p|p]; cbn beta iota zeta in Hwrite;
    solve_mie_csr_write Hwrite Hold.
Qed.

Local Lemma apply_trap_preserves_mie h is_irq code tval :
  csr_mie (hart_csr (apply_trap h is_irq code tval)) = csr_mie (hart_csr h).
Proof.
  unfold apply_trap, take_trap. cbn beta zeta.
  destruct (_ && _); reflexivity.
Qed.

Local Lemma bump_mie retired cs :
  csr_mie (bump_counters retired cs) = csr_mie cs.
Proof. reflexivity. Qed.

Local Lemma bump_with_mie cy ir cs :
  csr_mie (bump_counters_with cy ir cs) = csr_mie cs.
Proof. reflexivity. Qed.

Local Lemma accrue_fflags_preserves_mie cs flags :
  csr_mie (accrue_fflags cs flags) = csr_mie cs.
Proof. unfold accrue_fflags. cbn beta zeta. destruct (bool_decide _); reflexivity. Qed.

Local Lemma step_waiting_wfi_preserves_mie irqs mtime h :
  csr_mie (hart_csr (step_waiting_wfi irqs mtime h)) = csr_mie (hart_csr h).
Proof.
  unfold step_waiting_wfi.
  destruct (bool_decide _), (irq_exit_wfi irqs), (wfi_tw_fault h);
    try reflexivity; apply apply_trap_preserves_mie.
Qed.

Local Lemma csr_latch_preserves_mie addr mtime before after :
  csr_mie (csr_latch_stip_on_stce_disable addr mtime before after) = csr_mie after.
Proof. unfold csr_latch_stip_on_stce_disable. destruct (_ && _); reflexivity. Qed.

Theorem hart_step_using_preserves_mie_support `{FloatOps}
    translate E (emit : HartOutcome -> HartEvent -> E) cfg irqs mtime h ev h' :
  hart_step_using translate E emit cfg irqs mtime h ev h' ->
  mie_write_old_supported (csr_mie (hart_csr h)) ->
  mie_write_old_supported (csr_mie (hart_csr h')).
Proof.
  intros Hstep Hmode. destruct Hstep; try exact Hmode;
    try solve [rewrite apply_trap_preserves_mie; exact Hmode];
    try solve [rewrite step_waiting_wfi_preserves_mie; exact Hmode].
  all: try solve [unfold enter_wfi; destruct (cfg_wfi_is_nop cfg); exact Hmode].
  all: try solve [unfold exec_mret, exec_sret; cbn beta zeta; exact Hmode].
  all: try unfold h2 in *; try unfold h1 in *.
  all: cbn [retire_to retire_csr_to set_pc set_csr set_tlb set_icache
    set_sbuf set_reservation set_wait write_freg bump_counters bump_counters_with
    set_counters hart_csr];
    repeat rewrite BoardTrapVectorModes.write_xreg_preserves_csr_stvec;
    rewrite ?bump_mie, ?bump_with_mie;
    cbn [set_csr hart_csr];
    rewrite ?accrue_fflags_preserves_mie;
    try exact Hmode.
  all: match goal with
  | Hwrite : (if ?do_write then csr_write _ _ _ _ = Some _ else _) |- _ =>
    try unfold after; destruct do_write; cbn beta iota zeta in *;
    rewrite ?csr_latch_preserves_mie;
    first [eapply csr_write_preserves_mie_support; eassumption | now rewrite Hwrite]
  end.
Qed.

Theorem hart_step_direct_preserves_mie_support `{FloatOps} cfg irqs mtime h ev h' :
  hart_step_direct cfg irqs mtime h ev h' ->
  mie_write_old_supported (csr_mie (hart_csr h)) ->
  mie_write_old_supported (csr_mie (hart_csr h')).
Proof.
  intros Hstep Hmode. eapply hart_step_using_preserves_mie_support; [exact Hstep|exact Hmode].
Qed.

Definition hart_mie_supported (h : HartState) : Prop :=
  mie_write_old_supported (csr_mie (hart_csr h)).

Definition sys_mie_supported (sys : SysState) : Prop :=
  forall hid h, sys_harts sys !! hid = Some h -> hart_mie_supported h.

Local Lemma mie_support_hart_map_insert (harts : gmap nat HartState)
    (hid : nat) (h : HartState) :
  (forall k old, harts !! k = Some old -> hart_mie_supported old) ->
  hart_mie_supported h ->
  forall (k : nat) (new : HartState), (<[hid := h]> harts) !! k = Some new ->
    hart_mie_supported new.
Proof.
  intros Hmap Hh k new Hlookup. apply lookup_insert_Some in Hlookup.
  destruct Hlookup as [[_ ->] | [_ Hold]]; [exact Hh|eauto].
Qed.

Local Lemma snoop_all_harts_preserves_mie_support bcfg master req harts :
  (forall hid h, harts !! hid = Some h -> hart_mie_supported h) ->
  forall hid h, (snoop_all_harts bcfg master req harts) !! hid = Some h ->
    hart_mie_supported h.
Proof.
  intros Hmap hid h Hlookup.
  change (snoop_all_harts bcfg master req harts !! hid = Some h) in Hlookup.
  unfold snoop_all_harts in Hlookup. rewrite map_lookup_imap in Hlookup.
  destruct (harts !! hid) as [before|] eqn:Hbefore; cbn in Hlookup;
    try discriminate Hlookup.
  injection Hlookup as <-. unfold hart_mie_supported in *.
  rewrite BoardTrapVectorModes.snoop_hart_preserves_csr_trap_vectors. now apply (Hmap hid before Hbefore).
Qed.

Local Lemma bus_route_preserves_mie_support board master req resp sys sys' :
  bus_route_step board master req sys resp sys' ->
  sys_mie_supported sys -> sys_mie_supported sys'.
Proof.
  intro Hroute. destruct Hroute; intro Hmodes; try exact Hmodes.
  destruct resp; try exact Hmodes.
  unfold sys_mie_supported in *. cbn [sys_harts] in *.
  eapply snoop_all_harts_preserves_mie_support; exact Hmodes.
Qed.

Local Lemma bus_txns_preserve_mie_support board master txns sys sys' :
  bus_txns_step (bus_route_step board master) txns sys sys' ->
  sys_mie_supported sys -> sys_mie_supported sys'.
Proof.
  induction 1; intro Hmodes; [exact Hmodes|].
  apply IHbus_txns_step. eapply bus_route_preserves_mie_support; eassumption.
Qed.

Local Lemma board_hart_step_preserves_mie_support `{FloatOps}
    board hid sys h ev h' :
  board_hart_step board hid sys h ev h' ->
  hart_mie_supported h -> hart_mie_supported h'.
Proof.
  intro Hstep. unfold board_hart_step in Hstep.
  intro Hsupported.
  destruct (vb_sail_profile board) eqn:Hprofile.
  - eapply hart_step_direct_preserves_mie_support; eassumption.
  - eapply hart_step_using_preserves_mie_support; eassumption.
Qed.

Theorem sys_step_preserves_mie_support `{FloatOps} board sys ev sys' :
  sys_step board sys ev sys' ->
  sys_mie_supported sys -> sys_mie_supported sys'.
Proof.
  intro Hstep. destruct Hstep as
    [sys hid h h' Hlookup Hhart
    |sys hid h h' txns sys1 Hlookup Hhart Hbus
    |sys req resp blk' sys1 Hprofile Hdma Hbus
    |sys b uart' Hprofile Htx
    |sys b uart' Hprofile Hrx
    |sys]; intro Hmodes.
  all: unfold sys_mie_supported in *; cbn [sys_harts] in *.
  - eapply mie_support_hart_map_insert; [exact Hmodes|].
    eapply board_hart_step_preserves_mie_support; [exact Hhart|].
    now apply (Hmodes hid h Hlookup).
  - eapply mie_support_hart_map_insert.
    + eapply bus_txns_preserve_mie_support; eassumption.
    + eapply board_hart_step_preserves_mie_support; [exact Hhart|].
      now apply (Hmodes hid h Hlookup).
  - eapply bus_route_preserves_mie_support; eassumption.
  - exact Hmodes.
  - exact Hmodes.
  - exact Hmodes.
Qed.

Lemma reset_hart_mie_supported pc dtb hid :
  hart_mie_supported (init_hart_state pc dtb hid).
Proof.
  intros bit Hmask.
  change (Z.testbit 0 (Z.of_N bit) = false).
  apply Z.bits_0.
Qed.

Lemma reset_system_mie_supported board pc dtb ram disk sectors :
  sys_mie_supported (init_sys_state board pc dtb ram disk sectors).
Proof.
  change (forall hid h, (init_harts_map (vb_num_harts board)
    pc (Z_to_bv 64 (vb_dtb_addr board))) !! hid = Some h ->
    hart_mie_supported h).
  generalize (vb_num_harts board) as n. intro n. induction n as [|n IH].
  - intros hid h Hlookup.
    change ((∅ : gmap nat HartState) !! hid = Some h) in Hlookup.
    rewrite lookup_empty in Hlookup. discriminate.
  - cbn [init_harts_map]. eapply mie_support_hart_map_insert.
    + exact IH.
    + apply reset_hart_mie_supported.
Qed.

Theorem reachable_system_mie_supported `{FloatOps} board
    pc dtb ram disk sectors sys :
  clos_refl_trans SysState (fun before after => exists ev, sys_step board before ev after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_mie_supported sys.
Proof.
  intro Hsteps. pose proof (reset_system_mie_supported
    board pc dtb ram disk sectors) as Hinit.
  revert Hinit. induction Hsteps as
    [before after [ev Hstep] | before | before middle after _ IH1 _ IH2]; intro Hmodes.
  - eapply sys_step_preserves_mie_support; eassumption.
  - exact Hmodes.
  - apply IH2. now apply IH1.
Qed.
