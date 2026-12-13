(** Generic generated LUI decode and execution, with slot-16-safe traces. *)
From Stdlib Require Import List.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ExecEquiv_Upper
  DecodeEquiv_Upper XRegBridge ScalarAccessPmpSlot16Trace.

Import ListNotations.

Theorem sail_lui_generated_decode_and_slot16_execute fallback s
    (imm : bv 20) (rd : reg_id) :
  exists decode_trace execute_trace,
    sail_run (with_registers fallback)
      (Sail.ext_decode (encode_upper ST.LUI imm rd)) s
      (ST.UTYPE (imm, ST.Regidx rd, ST.LUI)) s decode_trace /\
    Forall scalar_pmp_slot16_event_safe decode_trace /\
    sail_run (with_registers fallback)
      (Sail.execute (ST.UTYPE (imm, ST.Regidx rd, ST.LUI))) s
      Sail.RETIRE_SUCCESS (sail_xwrite s rd (upper_imm imm)) execute_trace /\
    Forall scalar_pmp_slot16_event_safe execute_trace.
Proof.
  assert (Hwrite : exists tw,
    sail_run (with_registers fallback) (Sail.wX_bits (ST.Regidx rd) (upper_imm imm))
      s tt (sail_xwrite s rd (upper_imm imm)) tw /\
    Forall scalar_pmp_slot16_event_safe tw).
  { rewrite sail_wX_bits_shape. unfold sail_xwrite.
    destruct (sail_xreg rd); eexists; split.
    - econstructor; [reflexivity|constructor].
    - repeat constructor.
    - constructor.
    - constructor. }
  destruct Hwrite as (tw & Hw & Hsafe_w).
  exists [], tw. split.
  - change (sail_run (with_registers fallback)
      (Sail.ext_decode (encode_upper ST.LUI imm rd)) s
      (ST.UTYPE (imm, ST.Regidx rd, ST.LUI)) s []).
    rewrite sail_decode_upper. constructor.
  - split; [constructor|]. split.
    + change (sail_run (with_registers fallback)
        (Sail.execute_UTYPE imm (ST.Regidx rd) ST.LUI) s
        Sail.RETIRE_SUCCESS (sail_xwrite s rd (upper_imm imm)) tw).
      unfold Sail.execute_UTYPE.
      rewrite <- (app_nil_r tw).
      eapply (sail_run_bind _ (Sail.wX_bits (ST.Regidx rd) (upper_imm imm)));
        [exact Hw|constructor].
    + exact Hsafe_w.
Qed.
