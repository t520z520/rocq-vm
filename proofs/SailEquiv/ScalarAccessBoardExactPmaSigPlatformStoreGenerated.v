(** * Generated SIG platform writes setting or clearing the four interrupt lines *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface SailInterruptGenerator.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate SigEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull FenceEquiv ScalarAccessBoardSigStoreRouteFocused.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_sig_platform_interrupt_word (level : bool) : word32 :=
  Z_to_bv 32 (if level then 0x80000A0A else 0xA0A).

Definition scalar_sig_platform_set_interrupts (level : bool) (s : ST.regstate) : ST.regstate :=
  let value := bool_to_bv 1 level in
  ST.register_set (ST.R_bitvector_1 ST.sig_ssip) value
    (ST.register_set (ST.R_bitvector_1 ST.sig_msip) value
      (ST.register_set (ST.R_bitvector_1 ST.sig_seip) value
        (ST.register_set (ST.R_bitvector_1 ST.sig_meip) value s))).

Lemma scalar_sig_platform_interrupt_word_source level st :
  sail_sig_platform_write st (zext64 (scalar_sig_platform_interrupt_word level)) =
  Some (mkSailSigState level level level level).
Proof. destruct level; reflexivity. Qed.

Lemma scalar_sig_platform_set_interrupts_frame level s r :
  r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
  r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
  ST.register_lookup r (scalar_sig_platform_set_interrupts level s) = ST.register_lookup r s.
Proof.
  intros Hssip Hmsip Hseip Hmeip. unfold scalar_sig_platform_set_interrupts.
  repeat rewrite register_lookup_set_other by (apply register_beq_false_of_neq; assumption). reflexivity.
Qed.

Lemma scalar_sig_platform_set_interrupts_reflect level s :
  R_sail_sig (mkSailSigState level level level level) (scalar_sig_platform_set_interrupts level s).
Proof.
  unfold R_sail_sig, scalar_sig_platform_set_interrupts.
  repeat split;
    repeat first [rewrite register_lookup_set_same | rewrite register_lookup_set_other by reflexivity];
    reflexivity.
Qed.

Local Definition pa : paddr := scalar_board_sig_platform_write_pa_focused.

Local Definition scalar_sig_platform_generated_body (level : bool) :=
  let value := bool_to_bv 1 level in
  ST.Defs.bind (ST.Defs.write_reg (ST.R_bitvector_1 ST.sig_meip) value) (fun _ =>
  ST.Defs.bind (ST.Defs.write_reg (ST.R_bitvector_1 ST.sig_seip) value) (fun _ =>
  ST.Defs.bind (ST.Defs.write_reg (ST.R_bitvector_1 ST.sig_msip) value) (fun _ =>
  ST.Defs.bind (ST.Defs.write_reg (ST.R_bitvector_1 ST.sig_ssip) value) (fun _ =>
  ST.Defs.bind (Sail.read_mip ST.IncludePlatformInterrupts) (fun _ =>
  ST.returnM (Values.Ok true : Values.result bool (ST.physaddr * ST.ExceptionType))))))).

Local Lemma scalar_sig_platform_generated_body_eq level :
  Sail.sig_store (ST.Physaddr pa) 4 (scalar_sig_platform_interrupt_word level) =
  scalar_sig_platform_generated_body level.
Proof. destruct level; reflexivity. Qed.

Theorem scalar_sig_platform_set_interrupts_runs level s :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.mmio_write (ST.Physaddr pa) 4 (scalar_sig_platform_interrupt_word level))
    s (Values.Ok true) (scalar_sig_platform_set_interrupts level s) trace.
Proof.
  intro Hsupervisor.
  assert (Hclint : exists trace, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr pa) 4) s false s trace).
  { unfold pa, Sail.within_clint. eexists. eapply SailRunNext; [reflexivity|].
    cbn beta zeta. destruct (Z.geb (uint (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s)) 4095);
      constructor. }
  unfold Sail.mmio_write. eapply bind_exists; [exact Hclint |].
  change (exists trace, sail_run (with_registers reject_effects)
    (Sail.sig_store (ST.Physaddr pa) 4 (scalar_sig_platform_interrupt_word level))
    s (Values.Ok true) (scalar_sig_platform_set_interrupts level s) trace).
  rewrite scalar_sig_platform_generated_body_eq.
  unfold scalar_sig_platform_generated_body. cbv zeta.
  eapply bind_exists; [apply write_reg_runs |].
  eapply bind_exists; [apply write_reg_runs |].
  eapply bind_exists; [apply write_reg_runs |].
  eapply bind_exists; [apply write_reg_runs |].
  change (exists trace, sail_run (with_registers reject_effects)
    (ST.Defs.bind (Sail.read_mip ST.IncludePlatformInterrupts) (fun _ => ST.returnM (Values.Ok true : Values.result bool (ST.physaddr * ST.ExceptionType))))
    (scalar_sig_platform_set_interrupts level s) (Values.Ok true)
    (scalar_sig_platform_set_interrupts level s) trace).
  eapply bind_exists.
  - apply sail_read_mip_with_signals.
    rewrite scalar_sig_platform_set_interrupts_frame by discriminate. exact Hsupervisor.
  - apply return_runs.
Qed.
