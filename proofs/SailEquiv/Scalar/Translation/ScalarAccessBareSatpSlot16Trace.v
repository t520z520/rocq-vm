(** * Read-only Sail Bare translation mode selection *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord Instances.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv SailBareTranslate
  ScalarAccessPaging ScalarAccessPmpSlot16Trace ScalarAccessReadMipSlot16Trace.
From RocqVMProofs.SailEquiv Require Sv39Equiv.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_bare_satp_mode_rv64_slot16_safe_run fallback s satp priv bits :
  Instances.generic_eq priv ST.Machine = false ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = satp ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) s))
    (MachineWord.N_to_word 1 1) = true ->
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 ->
  Sail._get_Satp64_Mode (Sail.Mk_Satp64 satp) = bits ->
  Sail.satpMode_of_bits ST.RV64 bits = ST.returnM (Some ST.Bare) ->
  exists tr, sail_run (with_registers fallback) (Sail.satp_mode priv) s ST.Bare s tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros Hnonmachine Hsatp Hmisa Hsxl Hbits Hdec.
  destruct (ScalarAccessReadMipSlot16Trace.scalar_pmp_slot16_ext_s_runs fallback s Hmisa)
    as (t_s & Hs & Hsafe_s).
  assert (Hor : forall m : ST.M bool,
    ST.Defs.or_boolM (ST.returnM false) m = m) by reflexivity.
  unfold Sail.satp_mode. rewrite Hnonmachine, Hor.
  eexists. split.
  - eapply sail_run_bind.
    + eapply sail_run_bind; [exact Hs | constructor].
    + cbn beta iota. unfold Sail.architecture.
      eapply SailRunNext; [reflexivity |]. cbn beta.
      rewrite Hsxl. cbn beta iota.
      eapply SailRunNext; [reflexivity |]. cbn beta.
      rewrite Hsatp, Hbits. cbn [ST.returnM ST.Defs.returnm ST.Interface.iMon_bind].
      rewrite Hdec. constructor.
  - rewrite app_nil_r. apply Forall_app. split; [exact Hsafe_s|]. repeat constructor.
Qed.

Theorem sail_scalar_bare_satp_mode_slot16_safe_run fallback cs eff s :
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  exists tr, sail_run (with_registers fallback) (Sail.satp_mode (pmp_sail_priv eff))
    s ST.Bare s tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros Hprofile Hbare.
  destruct (decide (eff = PrivM)) as [-> | Hnonmachine].
  { change (exists tr, sail_run (with_registers fallback) (Sail.satp_mode ST.Machine)
      s ST.Bare s tr /\ Forall scalar_pmp_slot16_event_safe tr).
    rewrite satp_mode_machine. exists []; split; constructor. }
  destruct (Hprofile Hnonmachine) as (Hsatp & Hmisa & Hsxl & [Hmode | Hmode]).
  2: { unfold translation_active in Hbare. rewrite bool_decide_eq_false_2 in Hbare by exact Hnonmachine.
       rewrite Hmode in Hbare. discriminate. }
  assert (Hnonmachine_sail : Instances.generic_eq (pmp_sail_priv eff) ST.Machine = false)
    by (destruct eff; [reflexivity | reflexivity | contradiction]).
  assert (Hbits : bv_unsigned (Sail._get_Satp64_Mode (Sail.Mk_Satp64 (csr_satp cs))) =
    satp_mode (csr_satp cs)).
  { exact (Sv39Equiv.Sv39Equiv.sail_satp_mode_eq (csr_satp cs)). }
  eapply scalar_bare_satp_mode_rv64_slot16_safe_run with (satp := csr_satp cs)
    (bits := MachineWord.N_to_word 4 0); try eassumption.
  - apply bv_eq. now rewrite Hbits, Hmode.
  - reflexivity.
Qed.
