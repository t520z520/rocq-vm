From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface SailInterruptGenerator.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun.

Import ListNotations.
Open Scope Z_scope.

Definition R_sail_sig (st : SailSigState) (s : ST.regstate) : Prop :=
  ST.register_lookup (ST.R_bitvector_1 ST.sig_msip) s = bool_to_bv 1 (sail_sig_msip st) /\
  ST.register_lookup (ST.R_bitvector_1 ST.sig_meip) s = bool_to_bv 1 (sail_sig_meip st) /\
  ST.register_lookup (ST.R_bitvector_1 ST.sig_seip) s = bool_to_bv 1 (sail_sig_seip st) /\
  ST.register_lookup (ST.R_bitvector_1 ST.sig_ssip) s = bool_to_bv 1 (sail_sig_ssip st).

Lemma sail_sig_reset_registers_agree :
  R_sail_sig init_sail_sig_state ST.init_regstate.
Proof. unfold R_sail_sig. repeat split; apply bv_eq; reflexivity. Qed.

Theorem sail_sig_version_load st s :
  sail_run (with_registers reject_effects)
    (Sail.sig_load (ST.Load ST.Data) (ST.Physaddr (Z_to_bv 64 sail_sig_base)) 4)
    s (Values.Ok (Z_to_bv 32 0x10001)) s [] /\
  sail_sig_transaction (BusLoad (Z_to_bv 64 sail_sig_base) W4 RData) st =
    (BusOk (Z_to_bv 64 0x10001), st).
Proof.
  split; [|reflexivity].
  assert (Hs :
    Sail.sig_load (ST.Load ST.Data) (ST.Physaddr (Z_to_bv 64 sail_sig_base)) 4 =
      ST.returnM (Values.Ok (Z_to_bv 32 0x10001))) by (vm_compute; reflexivity).
  rewrite Hs. constructor.
Qed.

Theorem sail_sig_platform_load st s :
  let pa := Z_to_bv 64 (sail_sig_base + 4) in
  sail_run (with_registers reject_effects)
    (Sail.sig_load (ST.Load ST.Data) (ST.Physaddr pa) 4)
    s (Values.Ok (Z_to_bv 32 0)) s [] /\
  sail_sig_transaction (BusLoad pa W4 RData) st = (BusOk (Z_to_bv 64 0), st).
Proof.
  intro pa. split; [|reflexivity].
  assert (Hs : Sail.sig_load (ST.Load ST.Data) (ST.Physaddr pa) 4 =
      ST.returnM (Values.Ok (Z_to_bv 32 0))) by (vm_compute; do 2 f_equal; apply bv_eq; reflexivity).
  rewrite Hs. constructor.
Qed.

Theorem sail_sig_guest_word_fault st s :
  let pa := Z_to_bv 64 (sail_sig_base + 8) in
  sail_run (with_registers reject_effects)
    (Sail.sig_load (ST.Load ST.Data) (ST.Physaddr pa) 4)
    s (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) s [] /\
  sail_sig_transaction (BusLoad pa W4 RData) st = (BusFault, st).
Proof.
  intro pa. split; [|reflexivity].
  assert (Hs : Sail.sig_load (ST.Load ST.Data) (ST.Physaddr pa) 4 =
      ST.returnM (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)))
    by (vm_compute; reflexivity).
  rewrite Hs. constructor.
Qed.

Local Definition signal_platform_address : paddr := Z_to_bv 64 (sail_sig_base + 4).

Local Definition signal_store (s : ST.regstate) (value : Z) :=
  run_sail 128 (with_registers reject_effects)
    (Sail.sig_store (ST.Physaddr signal_platform_address) 4 (Z_to_bv 32 value)) s.

Local Definition all_signals_set (s : ST.regstate) : ST.regstate :=
  ST.register_set (ST.R_bitvector_1 ST.sig_msip) (Z_to_bv 1 1)
    (ST.register_set (ST.R_bitvector_1 ST.sig_meip) (Z_to_bv 1 1)
      (ST.register_set (ST.R_bitvector_1 ST.sig_seip) (Z_to_bv 1 1)
        (ST.register_set (ST.R_bitvector_1 ST.sig_ssip) (Z_to_bv 1 1) s))).

Local Definition signal_store_result s value :=
  match signal_store s value with
  | inl (r, s', _) =>
      Some (r,
        bv_unsigned (ST.register_lookup (ST.R_bitvector_1 ST.sig_msip) s'),
        bv_unsigned (ST.register_lookup (ST.R_bitvector_1 ST.sig_meip) s'),
        bv_unsigned (ST.register_lookup (ST.R_bitvector_1 ST.sig_seip) s'),
        bv_unsigned (ST.register_lookup (ST.R_bitvector_1 ST.sig_ssip) s'))
  | inr _ => None
  end.

Example sail_signal_store_sets_and_clears_all_four :
  let reset := ST.init_regstate in
  let high := 1 in
  let low := 0 in
  signal_store_result reset 0x80000A0A =
    Some (Values.Ok true, high, high, high, high) /\
  signal_store_result (all_signals_set reset) 0xA0A =
    Some (Values.Ok true, low, low, low, low).
Proof. vm_compute. split; reflexivity. Qed.

Example sail_signal_store_rejects_reserved_bit :
  let low := 0 in
  signal_store_result ST.init_regstate 0x80000A0B =
    Some (Values.Err (ST.Physaddr signal_platform_address, ST.E_SAMO_Access_Fault tt),
      low, low, low, low).
Proof. vm_compute. reflexivity. Qed.

Lemma sail_sig_version_store_leaves_device_state st s (value : word32) :
  let hartid_reg := ST.R_bitvector_64 ST.mhartid in
  let address := ST.Physaddr (Z_to_bv 64 sail_sig_base) in
  let trace := [SI.IEvent (SI.RegRead hartid_reg None)
    (ST.register_lookup hartid_reg s)] in
  sail_run (with_registers reject_effects)
    (Sail.mmio_write address 4 value) s (Values.Ok true) s trace /\
  sail_sig_transaction
    (BusStore (Z_to_bv 64 sail_sig_base) W4 (zext64 value)) st =
    (BusOk (Z_to_bv 64 0), st).
Proof.
  intros hartid_reg address trace. split; [|reflexivity].
  assert (Hclint : sail_run (with_registers reject_effects)
    (Sail.within_clint address 4) s false s trace).
  { unfold address, Sail.within_clint, trace, hartid_reg.
    eapply SailRunNext; [reflexivity |]. cbn beta zeta.
    destruct (Z.geb (Operators_mwords.uint
      (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s)) 4095);
      constructor. }
  unfold Sail.mmio_write.
  replace trace with (trace ++ [])%list by now rewrite app_nil_r.
  eapply sail_run_bind; [exact Hclint | constructor].
Qed.
