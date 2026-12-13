From Stdlib Require Import ZArith Bool Lia Relations.Relation_Operators.
From stdpp Require Import base decidable gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacro IrqEquivSelect
  IrqEquivMtiComposition DirectRelaxedHartStep.
From RocqVMProofs.SailEquiv Require MtvecInvariant.

Open Scope Z_scope.

Definition stvec_mode_supported (tvec : word64) : Prop :=
  bv_bit tvec 1%N = false.

Lemma stvec_mode_supported_values tvec :
  stvec_mode_supported tvec ->
  bv_extract 0 2 tvec = Z_to_bv 2 0 \/ bv_extract 0 2 tvec = Z_to_bv 2 1.
Proof.
  unfold stvec_mode_supported. intro Hbit.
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

Lemma legalize_xtvec_preserves_stvec_mode old new :
  stvec_mode_supported old -> stvec_mode_supported (legalize_xtvec old new).
Proof.
  unfold stvec_mode_supported, legalize_xtvec.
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

Local Ltac solve_stvec_csr_write H Hold :=
  lazymatch type of H with
  | Some _ = Some _ =>
      inversion H; subst; first [exact Hold | now apply legalize_xtvec_preserves_stvec_mode]
  | None = Some _ => discriminate H
  | (if ?c then _ else _) = Some _ =>
      destruct c; cbn beta iota zeta in H; solve_stvec_csr_write H Hold
  | _ =>
      match goal with p : positive |- _ =>
        destruct p; cbn beta iota zeta in H; solve_stvec_csr_write H Hold
      end
  end.

Lemma csr_write_preserves_stvec_mode cs priv addr v cs' :
  csr_write cs priv addr v = Some cs' ->
  stvec_mode_supported (csr_stvec cs) ->
  stvec_mode_supported (csr_stvec cs').
Proof.
  intros Hwrite Hold. unfold csr_write in Hwrite.
  destruct (csr_is_readonly addr); try discriminate Hwrite.
  destruct (priv_le (csr_min_priv addr) priv); try discriminate Hwrite.
  destruct (bv_unsigned addr) as [|p|p]; cbn beta iota zeta in Hwrite;
    solve_stvec_csr_write Hwrite Hold.
Qed.

Local Lemma apply_trap_preserves_stvec h is_irq code tval :
  csr_stvec (hart_csr (apply_trap h is_irq code tval)) = csr_stvec (hart_csr h).
Proof.
  unfold apply_trap, take_trap. cbn beta zeta.
  destruct (_ && _); reflexivity.
Qed.

Local Lemma bump_stvec retired cs :
  csr_stvec (bump_counters retired cs) = csr_stvec cs.
Proof. reflexivity. Qed.

Local Lemma bump_with_stvec cy ir cs :
  csr_stvec (bump_counters_with cy ir cs) = csr_stvec cs.
Proof. reflexivity. Qed.

Local Lemma accrue_fflags_preserves_stvec cs flags :
  csr_stvec (accrue_fflags cs flags) = csr_stvec cs.
Proof. unfold accrue_fflags. cbn beta zeta. destruct (bool_decide _); reflexivity. Qed.

Local Lemma step_waiting_wfi_preserves_stvec irqs mtime h :
  csr_stvec (hart_csr (step_waiting_wfi irqs mtime h)) = csr_stvec (hart_csr h).
Proof.
  unfold step_waiting_wfi.
  destruct (bool_decide _), (irq_exit_wfi irqs), (wfi_tw_fault h);
    try reflexivity; apply apply_trap_preserves_stvec.
Qed.

Local Lemma write_xreg_preserves_csr_stvec h r value :
  hart_csr (write_xreg h r value) = hart_csr h.
Proof. unfold write_xreg. destruct (bool_decide _); reflexivity. Qed.

Local Lemma csr_latch_preserves_stvec addr mtime before after :
  csr_stvec (csr_latch_stip_on_stce_disable addr mtime before after) = csr_stvec after.
Proof. unfold csr_latch_stip_on_stce_disable. destruct (_ && _); reflexivity. Qed.

Theorem hart_step_using_preserves_stvec_mode `{FloatOps}
    translate E (emit : HartOutcome -> HartEvent -> E) cfg irqs mtime h ev h' :
  hart_step_using translate E emit cfg irqs mtime h ev h' ->
  stvec_mode_supported (csr_stvec (hart_csr h)) ->
  stvec_mode_supported (csr_stvec (hart_csr h')).
Proof.
  intros Hstep Hmode. destruct Hstep; try exact Hmode;
    try solve [rewrite apply_trap_preserves_stvec; exact Hmode];
    try solve [rewrite step_waiting_wfi_preserves_stvec; exact Hmode].
  all: try solve [unfold enter_wfi; destruct (cfg_wfi_is_nop cfg); exact Hmode].
  all: try solve [unfold exec_mret, exec_sret; cbn beta zeta; exact Hmode].
  all: try unfold h2 in *; try unfold h1 in *.
  all: cbn [retire_to retire_csr_to set_pc set_csr set_tlb set_icache
    set_sbuf set_reservation set_wait write_freg bump_counters bump_counters_with
    set_counters hart_csr];
    repeat rewrite write_xreg_preserves_csr_stvec;
    rewrite ?bump_stvec, ?bump_with_stvec;
    cbn [set_csr hart_csr];
    rewrite ?accrue_fflags_preserves_stvec;
    try exact Hmode.
  all: match goal with
  | Hwrite : (if ?do_write then csr_write _ _ _ _ = Some _ else _) |- _ =>
    try unfold after; destruct do_write; cbn beta iota zeta in *;
    rewrite ?csr_latch_preserves_stvec;
    first [eapply csr_write_preserves_stvec_mode; eassumption | now rewrite Hwrite]
  end.
Qed.

Theorem hart_step_direct_preserves_stvec_mode `{FloatOps} cfg irqs mtime h ev h' :
  hart_step_direct cfg irqs mtime h ev h' ->
  stvec_mode_supported (csr_stvec (hart_csr h)) ->
  stvec_mode_supported (csr_stvec (hart_csr h')).
Proof.
  intros Hstep Hmode. eapply hart_step_using_preserves_stvec_mode; [exact Hstep|exact Hmode].
Qed.

Corollary paired_steps_preserve_stvec_mode {FO : FloatOps} {B : Type}
    cfg irqs mtime (bus : BusSlaveRel B) h b txns h' b' :
  paired_steps cfg irqs mtime bus h b txns h' b' ->
  stvec_mode_supported (csr_stvec (hart_csr h)) ->
  stvec_mode_supported (csr_stvec (hart_csr h')).
Proof.
  induction 1 as [h b | h b ev h1 b1 ts h2 b2 Hstep Hbus Htail IH].
  - exact (fun H => H).
  - intro H. apply IH. eapply hart_step_using_preserves_stvec_mode; eassumption.
Qed.

(** A direct or relaxed translation schedule is represented by the same
    [paired_steps] relation; both trap-vector mode bits therefore remain legal
    across every finite microstep sequence. *)
Corollary paired_steps_preserve_both_trap_vector_modes {FO : FloatOps} {B : Type}
    cfg irqs mtime (bus : BusSlaveRel B) h b txns h' b' :
  paired_steps cfg irqs mtime bus h b txns h' b' ->
  MtvecInvariant.mtvec_mode_supported (csr_mtvec (hart_csr h)) ->
  stvec_mode_supported (csr_stvec (hart_csr h)) ->
  MtvecInvariant.mtvec_mode_supported (csr_mtvec (hart_csr h')) /\
  stvec_mode_supported (csr_stvec (hart_csr h')).
Proof.
  intros Hsteps Hm Hs. split.
  - eapply MtvecInvariant.paired_steps_preserve_mtvec_mode; eassumption.
  - eapply paired_steps_preserve_stvec_mode; eassumption.
Qed.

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

Lemma legalize_xtvec_preserves_mtvec_mode old new :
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
      inversion H; subst; first [exact Hold | now apply legalize_xtvec_preserves_mtvec_mode]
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

Local Lemma write_xreg_preserves_csr_mtvec h r value :
  hart_csr (write_xreg h r value) = hart_csr h.
Proof. unfold write_xreg. destruct (bool_decide _); reflexivity. Qed.

Local Lemma csr_latch_preserves_mtvec addr mtime before after :
  csr_mtvec (csr_latch_stip_on_stce_disable addr mtime before after) = csr_mtvec after.
Proof. unfold csr_latch_stip_on_stce_disable. destruct (_ && _); reflexivity. Qed.

Theorem hart_step_using_preserves_mtvec_mode `{FloatOps}
    translate E (emit : HartOutcome -> HartEvent -> E) cfg irqs mtime h ev h' :
  hart_step_using translate E emit cfg irqs mtime h ev h' ->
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
    repeat rewrite write_xreg_preserves_csr_mtvec;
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

Theorem hart_step_direct_preserves_mtvec_mode `{FloatOps} cfg irqs mtime h ev h' :
  hart_step_direct cfg irqs mtime h ev h' ->
  mtvec_mode_supported (csr_mtvec (hart_csr h)) ->
  mtvec_mode_supported (csr_mtvec (hart_csr h')).
Proof.
  intros Hstep Hmode. eapply hart_step_using_preserves_mtvec_mode; [exact Hstep|exact Hmode].
Qed.

Corollary board_paired_steps_preserve_mtvec_mode {FO : FloatOps} {B : Type}
    cfg irqs mtime (bus : BusSlaveRel B) h b txns h' b' :
  paired_steps cfg irqs mtime bus h b txns h' b' ->
  mtvec_mode_supported (csr_mtvec (hart_csr h)) ->
  mtvec_mode_supported (csr_mtvec (hart_csr h')).
Proof.
  induction 1 as [h b | h b ev h1 b1 ts h2 b2 Hstep Hbus Htail IH].
  - exact (fun H => H).
  - intro H. apply IH. eapply hart_step_using_preserves_mtvec_mode; eassumption.
Qed.
Definition hart_trap_vector_modes_supported (h : HartState) : Prop :=
  mtvec_mode_supported (csr_mtvec (hart_csr h)) /\
  stvec_mode_supported (csr_stvec (hart_csr h)).

Definition sys_trap_vector_modes_supported (sys : SysState) : Prop :=
  forall hid h, sys_harts sys !! hid = Some h -> hart_trap_vector_modes_supported h.

Local Lemma vector_modes_hart_map_insert (harts : gmap nat HartState)
    (hid : nat) (h : HartState) :
  (forall k old, harts !! k = Some old -> hart_trap_vector_modes_supported old) ->
  hart_trap_vector_modes_supported h ->
  forall (k : nat) (new : HartState), (<[hid := h]> harts) !! k = Some new ->
    hart_trap_vector_modes_supported new.
Proof.
  intros Hmap Hh k new Hlookup. apply lookup_insert_Some in Hlookup.
  destruct Hlookup as [[_ ->] | [_ Hold]]; [exact Hh|eauto].
Qed.

Local Lemma snoop_hart_preserves_csr_trap_vectors bcfg master req hid h :
  hart_csr (snoop_hart_reservation bcfg master req hid h) = hart_csr h.
Proof.
  unfold snoop_hart_reservation.
  destruct (bus_req_write_range req) as [[pa n] |]; [|reflexivity].
  destruct master, req; cbn beta iota zeta;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end);
    destruct (hart_reservation h); cbn beta iota;
    try destruct (rsrv_overlaps _ _ _ _); reflexivity.
Qed.

Local Lemma snoop_all_harts_preserves_trap_vectors bcfg master req harts :
  (forall hid h, harts !! hid = Some h -> hart_trap_vector_modes_supported h) ->
  forall hid h, (snoop_all_harts bcfg master req harts) !! hid = Some h ->
    hart_trap_vector_modes_supported h.
Proof.
  intros Hmap hid h Hlookup.
  change (snoop_all_harts bcfg master req harts !! hid = Some h) in Hlookup.
  unfold snoop_all_harts in Hlookup. rewrite map_lookup_imap in Hlookup.
  destruct (harts !! hid) as [before|] eqn:Hbefore; cbn in Hlookup;
    try discriminate Hlookup.
  injection Hlookup as <-. unfold hart_trap_vector_modes_supported in *.
  rewrite snoop_hart_preserves_csr_trap_vectors. now apply (Hmap hid before Hbefore).
Qed.

Local Lemma bus_route_preserves_trap_vectors board master req resp sys sys' :
  bus_route_step board master req sys resp sys' ->
  sys_trap_vector_modes_supported sys -> sys_trap_vector_modes_supported sys'.
Proof.
  intro Hroute. destruct Hroute; intro Hmodes; try exact Hmodes.
  destruct resp; try exact Hmodes.
  unfold sys_trap_vector_modes_supported in *. cbn [sys_harts] in *.
  eapply snoop_all_harts_preserves_trap_vectors; exact Hmodes.
Qed.

Local Lemma bus_txns_preserve_trap_vectors board master txns sys sys' :
  bus_txns_step (bus_route_step board master) txns sys sys' ->
  sys_trap_vector_modes_supported sys -> sys_trap_vector_modes_supported sys'.
Proof.
  induction 1; intro Hmodes; [exact Hmodes|].
  apply IHbus_txns_step. eapply bus_route_preserves_trap_vectors; eassumption.
Qed.

Local Lemma board_hart_step_preserves_trap_vectors `{FloatOps}
    board hid sys h ev h' :
  board_hart_step board hid sys h ev h' ->
  hart_trap_vector_modes_supported h -> hart_trap_vector_modes_supported h'.
Proof.
  intro Hstep. unfold board_hart_step in Hstep.
  intro Hmodes. destruct Hmodes as [Hmt Hst].
  destruct (vb_sail_profile board) eqn:Hprofile.
  - split.
    + eapply hart_step_direct_preserves_mtvec_mode; eassumption.
    + eapply hart_step_direct_preserves_stvec_mode; eassumption.
  - split.
    + eapply hart_step_using_preserves_mtvec_mode; eassumption.
    + eapply hart_step_using_preserves_stvec_mode; eassumption.
Qed.

Theorem sys_step_preserves_trap_vector_modes `{FloatOps} board sys ev sys' :
  sys_step board sys ev sys' ->
  sys_trap_vector_modes_supported sys -> sys_trap_vector_modes_supported sys'.
Proof.
  intro Hstep. destruct Hstep as
    [sys hid h h' Hlookup Hhart
    |sys hid h h' txns sys1 Hlookup Hhart Hbus
    |sys req resp blk' sys1 Hprofile Hdma Hbus
    |sys b uart' Hprofile Htx
    |sys b uart' Hprofile Hrx
    |sys]; intro Hmodes.
  all: unfold sys_trap_vector_modes_supported in *; cbn [sys_harts] in *.
  - eapply vector_modes_hart_map_insert; [exact Hmodes|].
    eapply board_hart_step_preserves_trap_vectors; [exact Hhart|].
    now apply (Hmodes hid h Hlookup).
  - eapply vector_modes_hart_map_insert.
    + eapply bus_txns_preserve_trap_vectors; eassumption.
    + eapply board_hart_step_preserves_trap_vectors; [exact Hhart|].
      now apply (Hmodes hid h Hlookup).
  - eapply bus_route_preserves_trap_vectors; eassumption.
  - exact Hmodes.
  - exact Hmodes.
  - exact Hmodes.
Qed.

Lemma reset_hart_trap_vector_modes_supported pc dtb hid :
  hart_trap_vector_modes_supported (init_hart_state pc dtb hid).
Proof. unfold hart_trap_vector_modes_supported, mtvec_mode_supported,
  stvec_mode_supported. vm_compute; auto. Qed.

Lemma reset_system_trap_vector_modes_supported board pc dtb ram disk sectors :
  sys_trap_vector_modes_supported (init_sys_state board pc dtb ram disk sectors).
Proof.
  change (forall hid h, (init_harts_map (vb_num_harts board)
    pc (Z_to_bv 64 (vb_dtb_addr board))) !! hid = Some h ->
    hart_trap_vector_modes_supported h).
  generalize (vb_num_harts board) as n. intro n. induction n as [|n IH].
  - intros hid h Hlookup.
    change ((∅ : gmap nat HartState) !! hid = Some h) in Hlookup.
    rewrite lookup_empty in Hlookup. discriminate.
  - cbn [init_harts_map]. eapply vector_modes_hart_map_insert.
    + exact IH.
    + apply reset_hart_trap_vector_modes_supported.
Qed.

Theorem reachable_system_trap_vector_modes_supported `{FloatOps} board
    pc dtb ram disk sectors sys :
  clos_refl_trans SysState (fun before after => exists ev, sys_step board before ev after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_trap_vector_modes_supported sys.
Proof.
  intro Hsteps. pose proof (reset_system_trap_vector_modes_supported
    board pc dtb ram disk sectors) as Hinit.
  revert Hinit. induction Hsteps as
    [before after [ev Hstep] | before | before middle after _ IH1 _ IH2]; intro Hmodes.
  - eapply sys_step_preserves_trap_vector_modes; eassumption.
  - exact Hmodes.
  - apply IH2. now apply IH1.
Qed.
