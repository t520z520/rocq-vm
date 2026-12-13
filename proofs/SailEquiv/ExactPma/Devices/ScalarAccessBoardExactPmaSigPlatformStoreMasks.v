(** * Individual SIG platform interrupt enables in a native word store *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface SailInterruptGenerator.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate SigEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull FenceEquiv ScalarAccessBoardSigStoreRouteFocused.

Open Scope Z_scope.

Definition scalar_sig_platform_mask_word (level meip seip msip ssip : bool) : word32 :=
  Z_to_bv 32 ((if level then 0x80000000 else 0) +
    (if meip then 0x800 else 0) + (if seip then 0x200 else 0) +
    (if msip then 0x8 else 0) + (if ssip then 0x2 else 0)).

Lemma scalar_sig_platform_mask_word_source level meip seip msip ssip st :
  sail_sig_platform_write st (zext64 (scalar_sig_platform_mask_word level meip seip msip ssip)) =
  Some (mkSailSigState
    (if msip then level else sail_sig_msip st)
    (if meip then level else sail_sig_meip st)
    (if seip then level else sail_sig_seip st)
    (if ssip then level else sail_sig_ssip st)).
Proof. destruct level, meip, seip, msip, ssip; reflexivity. Qed.

Local Definition sig_write_if (enabled : bool) r value :=
  if enabled then ST.Defs.write_reg r value else ST.returnM tt.

Local Definition scalar_sig_platform_generated_mask_body (level meip seip msip ssip : bool) :=
  let value := bool_to_bv 1 level in
  ST.Defs.bind (sig_write_if meip (ST.R_bitvector_1 ST.sig_meip) value) (fun _ =>
  ST.Defs.bind (sig_write_if seip (ST.R_bitvector_1 ST.sig_seip) value) (fun _ =>
  ST.Defs.bind (sig_write_if msip (ST.R_bitvector_1 ST.sig_msip) value) (fun _ =>
  ST.Defs.bind (sig_write_if ssip (ST.R_bitvector_1 ST.sig_ssip) value) (fun _ =>
  ST.Defs.bind (Sail.read_mip ST.IncludePlatformInterrupts) (fun _ =>
  ST.returnM (Values.Ok true : Values.result bool (ST.physaddr * ST.ExceptionType))))))).

Local Definition pa : paddr := scalar_board_sig_platform_write_pa_focused.

Lemma scalar_sig_platform_generated_mask_body_eq level meip seip msip ssip :
  Sail.sig_store (ST.Physaddr pa) 4 (scalar_sig_platform_mask_word level meip seip msip ssip) =
  scalar_sig_platform_generated_mask_body level meip seip msip ssip.
Proof. destruct level, meip, seip, msip, ssip; reflexivity. Qed.

Local Definition sig_set_if (enabled : bool) r value s :=
  if enabled then ST.register_set r value s else s.

Definition scalar_sig_platform_set_mask level meip seip msip ssip (s : ST.regstate) :=
  let value := bool_to_bv 1 level in
  sig_set_if ssip (ST.R_bitvector_1 ST.sig_ssip) value
    (sig_set_if msip (ST.R_bitvector_1 ST.sig_msip) value
      (sig_set_if seip (ST.R_bitvector_1 ST.sig_seip) value
        (sig_set_if meip (ST.R_bitvector_1 ST.sig_meip) value s))).

Local Lemma scalar_sig_mask_other enabled written value s r :
  r <> written ->
  ST.register_lookup r (sig_set_if enabled written value s) = ST.register_lookup r s.
Proof. intro H. destruct enabled; [apply register_lookup_set_other, register_beq_false_of_neq; exact H | reflexivity]. Qed.

Local Lemma scalar_sig_mask_same enabled r value s :
  ST.register_lookup r (sig_set_if enabled r value s) =
  if enabled then value else ST.register_lookup r s.
Proof. destruct enabled; [apply register_lookup_set_same | reflexivity]. Qed.

Lemma scalar_sig_platform_set_mask_frame level meip seip msip ssip s r :
  r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
  r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
  ST.register_lookup r (scalar_sig_platform_set_mask level meip seip msip ssip s) =
  ST.register_lookup r s.
Proof.
  intros Hssip Hmsip Hseip Hmeip. unfold scalar_sig_platform_set_mask.
  repeat rewrite scalar_sig_mask_other by assumption. reflexivity.
Qed.

Lemma scalar_sig_platform_set_mask_reflect (level meip seip msip ssip : bool) st s :
  R_sail_sig st s ->
  R_sail_sig (mkSailSigState
    (if msip then level else sail_sig_msip st)
    (if meip then level else sail_sig_meip st)
    (if seip then level else sail_sig_seip st)
    (if ssip then level else sail_sig_ssip st))
    (scalar_sig_platform_set_mask level meip seip msip ssip s).
Proof.
  unfold R_sail_sig, scalar_sig_platform_set_mask.
  intros (Hmsip & Hmeip & Hseip & Hssip).
  cbn [sail_sig_msip sail_sig_meip sail_sig_seip sail_sig_ssip].
  repeat split;
    repeat first [rewrite scalar_sig_mask_same | rewrite scalar_sig_mask_other by discriminate];
    rewrite ?Hmsip, ?Hmeip, ?Hseip, ?Hssip;
    destruct meip, seip, msip, ssip; reflexivity.
Qed.

Local Lemma scalar_sig_platform_mask_write_runs enabled r value s :
  exists trace, sail_run (with_registers reject_effects) (sig_write_if enabled r value)
    s tt (sig_set_if enabled r value s) trace.
Proof. destruct enabled; [apply write_reg_runs | apply return_runs]. Qed.

Theorem scalar_sig_platform_set_mask_runs level meip seip msip ssip s :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.mmio_write (ST.Physaddr pa) 4 (scalar_sig_platform_mask_word level meip seip msip ssip))
    s (Values.Ok true) (scalar_sig_platform_set_mask level meip seip msip ssip s) trace.
Proof.
  intro Hsupervisor.
  assert (Hclint : exists trace, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr pa) 4) s false s trace).
  { unfold pa, Sail.within_clint. eexists. eapply SailRunNext; [reflexivity|].
    cbn beta zeta. destruct (Z.geb (uint (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s)) 4095);
      constructor. }
  unfold Sail.mmio_write. eapply bind_exists; [exact Hclint |].
  change (exists trace, sail_run (with_registers reject_effects)
    (Sail.sig_store (ST.Physaddr pa) 4 (scalar_sig_platform_mask_word level meip seip msip ssip))
    s (Values.Ok true) (scalar_sig_platform_set_mask level meip seip msip ssip s) trace).
  rewrite scalar_sig_platform_generated_mask_body_eq.
  unfold scalar_sig_platform_generated_mask_body. cbv zeta.
  eapply bind_exists; [apply scalar_sig_platform_mask_write_runs |].
  eapply bind_exists; [apply scalar_sig_platform_mask_write_runs |].
  eapply bind_exists; [apply scalar_sig_platform_mask_write_runs |].
  eapply bind_exists; [apply scalar_sig_platform_mask_write_runs |].
  change (exists trace, sail_run (with_registers reject_effects)
    (ST.Defs.bind (Sail.read_mip ST.IncludePlatformInterrupts) (fun _ => ST.returnM (Values.Ok true : Values.result bool (ST.physaddr * ST.ExceptionType))))
    (scalar_sig_platform_set_mask level meip seip msip ssip s) (Values.Ok true)
    (scalar_sig_platform_set_mask level meip seip msip ssip s) trace).
  eapply bind_exists.
  - apply sail_read_mip_with_signals.
    rewrite scalar_sig_platform_set_mask_frame by discriminate. exact Hsupervisor.
  - apply return_runs.
Qed.
