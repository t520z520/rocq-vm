(** * Exact result and register effects for each native SIG platform word *)
From Stdlib Require Import ZArith.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import SailInterruptGenerator.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SigEquiv IrqEquivTimerProfile
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaSigPlatformStoreAccepted
  ScalarAccessBoardExactPmaSigPlatformStoreRejected.

Open Scope Z_scope.

Theorem scalar_sig_platform_word_runs (value : word32) sig s :
  R_sail_sig sig s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) (MachineWord.N_to_word 1 1) = true ->
  let pa := ST.Physaddr scalar_board_sig_platform_write_pa_focused in
  let source := sail_sig_platform_write sig (zext64 value) in
  let result := match source with
    | Some _ => Values.Ok true
    | None => Values.Err (pa, ST.E_SAMO_Access_Fault tt)
    end in
  exists post trace,
    sail_run (with_registers reject_effects) (Sail.mmio_write pa 4 value) s result post trace /\
    (match source with
      | Some sig' => R_sail_sig sig' post
      | None => post = s
      end) /\
    (forall r,
      r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
      r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
      ST.register_lookup r post = ST.register_lookup r s).
Proof.
  intros Hsig Hmisa pa source result.
  unfold result, source.
  destruct (sail_sig_platform_write sig (zext64 value)) as [sig' |] eqn:Hwrite.
  - exact (scalar_sig_platform_accepted_word_runs value sig sig' s Hwrite Hsig Hmisa).
  - destruct (scalar_sig_platform_rejected_word_runs value sig s Hwrite) as (trace & Hrun).
    exists s, trace. split; [exact Hrun|]. split; [reflexivity|].
    intros r _ _ _ _. reflexivity.
Qed.
