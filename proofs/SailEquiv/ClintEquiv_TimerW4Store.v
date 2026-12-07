(** * Match source and generated CLINT time and compare register half writes *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT Interface.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate ClintEquiv_Profile
  PrivEquiv_MretSret TrapEquivProjection AmoEquiv_Op.

Open Scope Z_scope.

Definition sail_clint_timer_word_store_pa (compare high : bool) : paddr :=
  Z_to_bv 64 (if compare then (if high then 0x02004004 else 0x02004000)
    else (if high then 0x0200BFFC else 0x0200BFF8)).

Definition sail_clint_timer_word_store_value (high : bool) (before : word64) (data : word32) : word64 :=
  bv_set_field before (if high then 32%N else 0%N) data.

Definition sail_clint_timer_word_store_state (compare high : bool) st data : ClintState :=
  if compare then
    mkClintState (clint_msip_map st)
      (<[0%nat := sail_clint_timer_word_store_value high (clint_get_mtimecmp st 0) data]>
        (clint_mtimecmp_map st)) (clint_mtime st)
  else
    mkClintState (clint_msip_map st) (clint_mtimecmp_map st)
      (sail_clint_timer_word_store_value high (clint_mtime st) data).

Definition sail_clint_timer_word_store_registers (compare high : bool) st s data : ST.regstate :=
  if compare then ST.register_set r_mtimecmp
    (sail_clint_timer_word_store_value high (clint_get_mtimecmp st 0) data) s
  else ST.register_set r_mtime
    (sail_clint_timer_word_store_value high (clint_mtime st) data) s.

Local Lemma scalar_clint_timer_word_zero_extend (data : word32) :
  @Sail.zero_extend' 32 32 data = data.
Proof.
  apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
  cbn. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma scalar_clint_timer_word_update_low (before : word64) (data : word32) :
  @update_subrange_vec_dec 64 before 31 0 data = sail_clint_timer_word_store_value false before data.
Proof.
  unfold update_subrange_vec_dec, sail_clint_timer_word_store_value.
  rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  apply update_slice_eq_bv_set_field. lia.
Qed.

Local Lemma scalar_clint_timer_word_update_high (before : word64) (data : word32) :
  @update_subrange_vec_dec 64 before 63 32 data = sail_clint_timer_word_store_value true before data.
Proof.
  unfold update_subrange_vec_dec, sail_clint_timer_word_store_value.
  rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  apply update_slice_eq_bv_set_field. lia.
Qed.

Theorem sail_clint_timer_word_store_halves (high : bool) (before : word64) (data : word32) :
  let after := sail_clint_timer_word_store_value high before data in
  bv_extract (if high then 32%N else 0%N) 32 after = data /\
  bv_extract (if high then 0%N else 32%N) 32 after =
    bv_extract (if high then 0%N else 32%N) 32 before.
Proof.
  cbv beta iota zeta. unfold sail_clint_timer_word_store_value.
  destruct high; cbn beta iota zeta;
    rewrite <- update_slice_eq_bv_set_field by lia; split.
  all: first [apply extract_update_slice_same; lia | apply extract_update_slice_other; lia].
Qed.

Local Lemma scalar_clint_timer_word_source_store st compare high (data : word32) :
  sail_clint_transaction 0x02000000 0xC0000
    (BusStore (sail_clint_timer_word_store_pa compare high) W4 (zext64 data)) st =
  (BusOk (Z_to_bv 64 0),
    sail_clint_timer_word_store_state compare high st (bv_extract 0 32 (zext64 data))).
Proof. destruct compare, high; reflexivity. Qed.

Theorem sail_clint_timer_w4_store_agrees fallback st s compare high (data : word32) :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  let pa := sail_clint_timer_word_store_pa compare high in
  let st' := sail_clint_timer_word_store_state compare high st data in
  let s' := sail_clint_timer_word_store_registers compare high st s data in
  exists tr,
    sail_run (with_registers fallback) (Sail.clint_store (ST.Physaddr pa) 4 data)
      s (Values.Ok true) s' tr /\
    sail_clint_transaction 0x02000000 0xC0000 (BusStore pa W4 (zext64 data)) st =
      (BusOk (Z_to_bv 64 0), st') /\
    R_clint_hart_zero st' s'.
Proof.
  intros Hhart [Hmsip Hcmp Htime] pa st' s'.
  assert (Hgen : exists tr, sail_run (with_registers fallback)
    (Sail.clint_store (ST.Physaddr pa) 4 data) s (Values.Ok true) s' tr).
  { unfold pa, s', sail_clint_timer_word_store_pa, sail_clint_timer_word_store_registers.
    destruct compare, high.
    all: eexists; unfold Sail.clint_store.
    all: do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
    all: eapply SailRunNext; [reflexivity|]; cbn beta zeta.
    all: unfold r_mtimecmp in Hcmp; unfold ClockBridge.sail_mtime_reg in Htime.
    all: rewrite ?Hcmp, ?Htime, ?autocast_refl, ?scalar_clint_timer_word_zero_extend,
      ?scalar_clint_timer_word_update_low, ?scalar_clint_timer_word_update_high.
    all: eapply SailRunNext; [reflexivity|].
    all: unfold r_mtime, r_mtimecmp; apply SailRunRet. }
  destruct Hgen as [tr Hgen]. exists tr. split; [exact Hgen|]. split.
  - unfold pa, st'. rewrite scalar_clint_timer_word_source_store.
    unfold zext64. now rewrite bv_extract_zero_extend32.
  - unfold st', s', sail_clint_timer_word_store_state, sail_clint_timer_word_store_registers.
    destruct compare; constructor.
    + rewrite register_lookup_set_other by reflexivity. exact Hmsip.
    + rewrite register_lookup_set_same. unfold clint_get_mtimecmp. cbn [clint_mtimecmp_map].
      now rewrite lookup_insert_eq.
    + rewrite register_lookup_set_other by reflexivity. exact Htime.
    + rewrite register_lookup_set_other by reflexivity. exact Hmsip.
    + rewrite register_lookup_set_other by reflexivity. exact Hcmp.
    + apply register_lookup_set_same.
Qed.
