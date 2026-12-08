(** * Generated narrow writes to the SIG version register fault without changing device state *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface SailInterruptGenerator.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun.
Import ListNotations.
Open Scope Z_scope.

Lemma sail_sig_version_rejected_store w s (value : mword (8 * width_bytes_Z w)) :
  let hartid_reg := ST.R_bitvector_64 ST.mhartid in
  let address := ST.Physaddr (Z_to_bv 64 sail_sig_base) in
  let trace := [SI.IEvent (SI.RegRead hartid_reg None)
    (ST.register_lookup hartid_reg s)] in
  w <> W4 ->
  sail_run (with_registers reject_effects)
    (Sail.mmio_write address (width_bytes_Z w) value) s
    (Values.Err (address, ST.E_SAMO_Access_Fault tt)) s trace.
Proof.
  intros hartid_reg address trace Hw.
  assert (Hclint : sail_run (with_registers reject_effects)
    (Sail.within_clint address (width_bytes_Z w)) s false s trace).
  { unfold address, Sail.within_clint, trace, hartid_reg.
    eapply SailRunNext; [reflexivity|]. cbn beta zeta.
    destruct (Z.geb (Operators_mwords.uint
      (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s)) 4095);
      destruct w; try contradiction; constructor. }
  unfold Sail.mmio_write.
  replace trace with (trace ++ [])%list by now rewrite app_nil_r.
  eapply sail_run_bind; [exact Hclint|].
  destruct w; try contradiction; constructor.
Qed.
