(** * Geometry of the generated Sail scalar access splitters *)
From Stdlib Require Import ZArith Lia Bool Sumbool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types.
From Riscv Require sail_riscv_types sail_riscv.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Open Scope Z_scope.

(** An aligned range keeps its original size. Otherwise, each physical
    access takes the largest power of two dividing both its starting
    address and the requested byte count. *)
Local Definition scalar_largest_common_pow2 (address bytes : Z) : Z :=
  if ((address mod 8 =? 0) && (bytes mod 8 =? 0))%bool then 8
  else if ((address mod 4 =? 0) && (bytes mod 4 =? 0))%bool then 4
  else if ((address mod 2 =? 0) && (bytes mod 2 =? 0))%bool then 2
  else 1.

Definition sail_scalar_uniform_width (address bytes : Z) : Z :=
  if address mod bytes =? 0 then bytes else
    scalar_largest_common_pow2 address bytes.

Local Lemma scalar_foreach_down_cap (cap from to off : Z) (fuel : nat)
    (seed : Z) (body capped : Z -> Z -> Z) :
  (forall i r, Z.min cap (body i r) = capped i (Z.min cap r)) ->
  Z.min cap (foreach_Z_down' from to 1 off fuel seed body) =
  foreach_Z_down' from to 1 off fuel (Z.min cap seed) capped.
Proof.
  intro Hbody. revert off seed.
  induction fuel as [|fuel IH]; intros off seed;
    cbn [foreach_Z_down']; destruct (sumbool_of_bool (to <=? from + off));
    try reflexivity.
  now rewrite IH, Hbody.
Qed.

Local Lemma scalar_address_bit (pa : paddr) (i : Z) :
  0 <= i < 64 ->
  @eq_vec 1 (@access_vec_dec 64 pa i) (mword_of_int 1) =
  Z.testbit (bv_unsigned pa) i.
Proof.
  intro Hi.
  apply Bool.eq_true_iff_eq. rewrite eq_vec_true_iff.
  change ((@bv_extract 64 (Z.to_N i) 1 pa) = Z_to_bv 1 1 <->
    Z.testbit (bv_unsigned pa) i = true).
  assert (Hb : bv_unsigned (@bv_extract 64 (Z.to_N i) 1 pa) =
    Z.b2z (Z.testbit (bv_unsigned pa) i)).
  { rewrite bv_extract_unsigned, Z2N.id by lia.
    rewrite bv_wrap_land, Z.land_ones by lia.
    change (2 ^ Z.of_N 1) with 2. rewrite <- Z.bit0_mod.
    f_equal.
    pose proof (Z.shiftr_spec (bv_unsigned pa) i 0 ltac:(lia)) as H.
    now rewrite Z.add_0_l in H. }
  split.
  - intro Heq. apply (f_equal bv_unsigned) in Heq.
    rewrite Hb in Heq. change (bv_unsigned (Z_to_bv 1 1)) with 1 in Heq.
    destruct (Z.testbit (bv_unsigned pa) i); [reflexivity|discriminate].
  - intro Htest. apply bv_eq. rewrite Hb, Htest. reflexivity.
Qed.

Local Lemma scalar_uint64 (a : paddr) : @uint 64 a = bv_unsigned a.
Proof.
  change (Z.of_N (Z.to_N (bv_unsigned a)) = bv_unsigned a).
  rewrite Z2N.id by apply bv_unsigned_in_range. reflexivity.
Qed.

Local Lemma scalar_foreach_down_append (from to off : Z) (first last : nat)
    (seed : Z) (body : Z -> Z -> Z) :
  foreach_Z_down' from to 1 off (first + last) seed body =
  foreach_Z_down' from to 1 (off - Z.of_nat first) last
    (foreach_Z_down' from to 1 off first seed body) body.
Proof.
  revert off seed. induction first as [|first IH]; intros off seed.
  - replace (off - Z.of_nat 0) with off by lia.
    cbn [Nat.add foreach_Z_down']. destruct (sumbool_of_bool (to <=? from + off));
      reflexivity.
  - cbn [Nat.add foreach_Z_down'].
    destruct (sumbool_of_bool (to <=? from + off)) as [Hrun|Hstop].
    + rewrite IH. replace (off - 1 - Z.of_nat first) with (off - Z.of_nat (S first))
        by lia. reflexivity.
    + assert (Hstop' : (to <=? from + (off - Z.of_nat (S first))) = false).
      { apply Z.leb_gt.
        apply Z.leb_gt in Hstop. lia. }
      destruct last; cbn [foreach_Z_down']; rewrite Hstop'; reflexivity.
Qed.

Local Definition scalar_capped_ctz_step (pa : paddr) (i r : Z) : Z :=
  if @eq_vec 1 (@access_vec_dec 64 pa i) (mword_of_int 1)
  then Z.min 3 i else r.

Local Lemma scalar_ctz_high_fold (pa : paddr) (from to off : Z) (fuel : nat) :
  3 <= from + off - Z.of_nat fuel + 1 ->
  foreach_Z_down' from to 1 off fuel 3 (scalar_capped_ctz_step pa) = 3.
Proof.
  revert off. induction fuel as [|fuel IH]; intros off Hmin;
    cbn [foreach_Z_down']; destruct (sumbool_of_bool (to <=? from + off));
    try reflexivity.
  assert (Hstep : scalar_capped_ctz_step pa (from + off) 3 = 3).
  { unfold scalar_capped_ctz_step.
    destruct (@eq_vec 1 (@access_vec_dec 64 pa (from + off)) (mword_of_int 1)).
    - lia.
    - reflexivity. }
  rewrite Hstep. apply IH. lia.
Qed.

Lemma scalar_ctz_low_bits (pa : paddr) :
  Z.min 3 (@count_trailing_zeros 64 pa) =
    if Z.testbit (bv_unsigned pa mod 8) 0 then 0
    else if Z.testbit (bv_unsigned pa mod 8) 1 then 1
    else if Z.testbit (bv_unsigned pa mod 8) 2 then 2
    else 3.
Proof.
  unfold count_trailing_zeros, foreach_Z_down.
  erewrite (scalar_foreach_down_cap _ _ _ _ _ _
    _ (scalar_capped_ctz_step pa)).
  2: { intros i r. unfold scalar_capped_ctz_step.
       now destruct (@eq_vec 1 (@access_vec_dec 64 pa i) (mword_of_int 1)). }
  change (Z.min 3 64) with 3.
  change (S (Z.abs_nat ((64 - 1) - 0))) with (61 + 3)%nat.
  rewrite scalar_foreach_down_append.
  rewrite scalar_ctz_high_fold by lia.
  change
    ((if @eq_vec 1 (@access_vec_dec 64 pa 0) (mword_of_int 1) then 0
      else if @eq_vec 1 (@access_vec_dec 64 pa 1) (mword_of_int 1) then 1
      else if @eq_vec 1 (@access_vec_dec 64 pa 2) (mword_of_int 1) then 2
      else 3) =
      (if Z.testbit (bv_unsigned pa mod 8) 0 then 0
       else if Z.testbit (bv_unsigned pa mod 8) 1 then 1
       else if Z.testbit (bv_unsigned pa mod 8) 2 then 2
       else 3)).
  rewrite !scalar_address_bit by lia.
  change 8 with (2 ^ 3).
  rewrite !Z.testbit_mod_pow2 by lia.
  reflexivity.
Qed.

Local Lemma scalar_mod8_low_bits (address : Z) :
  (address mod 8) mod 4 = address mod 4 /\
  (address mod 8) mod 2 = address mod 2.
Proof.
  pose proof (Z.div_mod address 8 ltac:(lia)) as Hd.
  split.
  - replace (address mod 4) with ((address mod 8 + (2 * (address / 8)) * 4) mod 4)
      by (f_equal; lia).
    now rewrite Z.mod_add by lia.
  - replace (address mod 2) with ((address mod 8 + (4 * (address / 8)) * 2) mod 2)
      by (f_equal; lia).
    now rewrite Z.mod_add by lia.
Qed.

Local Lemma scalar_capped_min (address_align width_align : Z) :
  width_align <= 3 ->
  Z.min address_align width_align = Z.min (Z.min 3 address_align) width_align.
Proof. lia. Qed.

Local Lemma scalar_no_granule (addr : mword 64) (bytes : Z) :
  1 < bytes -> Sail.allowed_misaligned addr bytes 0 = false.
Proof.
  intro Hbytes.
  unfold Sail.allowed_misaligned.
  change (pow2 0) with 1.
  assert (Hg : (Z.gtb bytes 1) = true) by (apply Z.gtb_lt; lia).
  now rewrite Hg.
Qed.

Theorem sail_scalar_uniform_split (pa : paddr) (bytes : Z) :
  1 <= bytes <= 8 ->
  let width := sail_scalar_uniform_width (bv_unsigned pa) bytes in
  Sail.split_misaligned (ST.Physaddr pa) bytes 0 ST.CanSplit =
    ST.returnM (bytes / width, width).
Proof.
  intro Hbytes.
  pose proof (scalar_ctz_low_bits pa) as Hctz.
  pose proof (bv_unsigned_in_range 64 pa) as Hpa.
  pose proof (Z.mod_pos_bound (bv_unsigned pa) 8 ltac:(lia)) as Hbound.
  destruct (scalar_mod8_low_bits (bv_unsigned pa)) as [H4 H2].
  unfold Sail.split_misaligned, sail_scalar_uniform_width.
  change (Instances.generic_eq ST.CanSplit ST.CannotSplit) with false.
  cbn beta iota zeta.
  rewrite scalar_uint64.
  rewrite Z.rem_mod_nonneg by lia.
  destruct (bv_unsigned pa mod bytes =? 0) eqn:Haligned.
  { cbn [orb]. replace (bytes / bytes) with 1 by (symmetry; apply Z.div_same; lia).
    reflexivity. }
  assert (Hgt : 1 < bytes).
  { apply Z.eqb_neq in Haligned.
    assert (bytes <> 1) by (intro H; subst bytes; rewrite Z.mod_1_r in Haligned; contradiction).
    lia. }
  rewrite scalar_no_granule by exact Hgt.
  change Sail.sys_misaligned_byte_by_byte with false.
  cbn [orb].
  unfold scalar_largest_common_pow2.
  rewrite <- H4, <- H2.
  remember (bv_unsigned pa mod 8) as low eqn:Hlow.
  assert (Hlow_cases : low = 0 \/ low = 1 \/ low = 2 \/ low = 3 \/
    low = 4 \/ low = 5 \/ low = 6 \/ low = 7) by lia.
  assert (Hbyte_cases : bytes = 2 \/ bytes = 3 \/ bytes = 4 \/
    bytes = 5 \/ bytes = 6 \/ bytes = 7 \/ bytes = 8) by lia.
  destruct Hbyte_cases as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]].
  all: destruct Hlow_cases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]].
  all: unfold Sail.split_access; cbn beta iota zeta.
  all: cbv [Z.testbit] in Hctz.
  all: match goal with
    | |- context [Z.min (@count_trailing_zeros 64 ?physical) ?n] =>
      let c := eval vm_compute in n in
      change n with c;
      rewrite (scalar_capped_min (@count_trailing_zeros 64 physical) c) by lia;
      rewrite Hctz; reflexivity
    end.
Qed.

(** The generated eight-byte shortcut agrees with the number of bytes
    left in the 4 KiB page whenever the access crosses its edge. *)
Definition scalar_first_page_bytes (address bytes : Z) : Z :=
  Z.min bytes (4096 - address mod 4096).

Local Definition scalar_page_mask : bv 64 := Z_to_bv 64 (2 ^ 64 - 4096).

Local Lemma scalar_mask_page (va : vaddr) :
  bv_unsigned (bv_and va scalar_page_mask) = 4096 * (bv_unsigned va / 4096).
Proof.
  rewrite bv_and_unsigned.
  change (Z.land (bv_unsigned va) (Z.land (Z.lnot 4095) (Z.ones 64)) =
    4096 * (bv_unsigned va / 4096)).
  rewrite Z.land_assoc, <- Z.sub_land_same_l.
  replace 4095 with (Z.ones 12) by reflexivity.
  rewrite !Z.land_ones by lia.
  pose proof (bv_unsigned_in_range 64 va) as Hrange.
  change (0 <= bv_unsigned va < 2 ^ 64) in Hrange.
  pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)) as Hr.
  pose proof (Z.div_mod (bv_unsigned va) 4096 ltac:(lia)) as Hd.
  change (2 ^ 12) with 4096.
  rewrite Z.mod_small by lia. lia.
Qed.

Local Lemma scalar_last_byte_unsigned (va : vaddr) (bytes : Z) :
  1 <= bytes <= 8 ->
  bv_unsigned (@sub_vec_int 64 (@add_vec_int 64 va bytes) 1) =
  (bv_unsigned va + bytes - 1) mod (2 ^ 64).
Proof.
  intro Hbytes.
  change (bv_unsigned (bv_sub (bv_add va (Z_to_bv 64 bytes)) (Z_to_bv 64 1)) =
    (bv_unsigned va + bytes - 1) mod (2 ^ 64)).
  rewrite bv_sub_unsigned, bv_add_unsigned.
  rewrite (Z_to_bv_small 64 bytes) by (change (0 <= bytes < 2 ^ 64); lia).
  change (bv_unsigned (Z_to_bv 64 1)) with 1.
  unfold bv_wrap, bv_modulus.
  apply Zminus_mod_idemp_l.
Qed.

Local Lemma scalar_page_test_arithmetic (address bytes : Z) :
  0 <= address < 2 ^ 64 ->
  1 <= bytes <= 8 ->
  (address / 4096 =? (address + bytes - 1) mod (2 ^ 64) / 4096) =
  (address mod 4096 + bytes <=? 4096).
Proof.
  intros Ha Hb.
  pose proof (Z.div_mod address 4096 ltac:(lia)) as Hd.
  pose proof (Z.mod_pos_bound address 4096 ltac:(lia)) as Hr.
  assert (Hq : address / 4096 < 2 ^ 52) by (apply Z.div_lt_upper_bound; lia).
  destruct (address mod 4096 + bytes <=? 4096) eqn:Hsame.
  - apply Z.leb_le in Hsame. rewrite Z.mod_small by lia.
    apply Z.eqb_eq. apply Z.div_unique_pos with (address mod 4096 + bytes - 1); lia.
  - apply Z.leb_gt in Hsame. apply Z.eqb_neq.
    destruct (Z_lt_ge_dec (address + bytes - 1) (2 ^ 64)) as [Hnowrap|Hwrap].
    + rewrite Z.mod_small by lia.
      assert (Hnext : address / 4096 + 1 = (address + bytes - 1) / 4096).
      { apply Z.div_unique_pos with (address mod 4096 + bytes - 1 - 4096); lia. }
      rewrite <- Hnext. lia.
    + replace (address + bytes - 1) with
        ((address + bytes - 1 - 2 ^ 64) + 1 * 2 ^ 64) by lia.
      rewrite Z.mod_add by lia.
      rewrite Z.mod_small by lia.
      rewrite (Z.div_small (address + bytes - 1 - 2 ^ 64) 4096) by lia.
      lia.
Qed.

Local Lemma scalar_page_mask_test (va : vaddr) (bytes : Z) :
  1 <= bytes <= 8 ->
  @eq_vec 64 (@and_vec 64 va scalar_page_mask)
    (@and_vec 64 (@sub_vec_int 64 (@add_vec_int 64 va bytes) 1) scalar_page_mask) =
  (bv_unsigned va mod 4096 + bytes <=? 4096).
Proof.
  intro Hbytes.
  transitivity ((bv_unsigned va / 4096) =?
    ((bv_unsigned va + bytes - 1) mod (2 ^ 64) / 4096)).
  - apply Bool.eq_true_iff_eq.
    rewrite eq_vec_true_iff, Z.eqb_eq.
    change (bv_and va scalar_page_mask =
      bv_and (@sub_vec_int 64 (@add_vec_int 64 va bytes) 1) scalar_page_mask <->
      bv_unsigned va / 4096 = ((bv_unsigned va + bytes - 1) mod (2 ^ 64) / 4096)).
    split.
    + intro H. apply (f_equal bv_unsigned) in H.
      rewrite !scalar_mask_page, scalar_last_byte_unsigned in H by exact Hbytes. lia.
    + intro H. apply bv_eq.
      rewrite !scalar_mask_page, scalar_last_byte_unsigned by exact Hbytes. lia.
  - apply scalar_page_test_arithmetic; [apply bv_unsigned_in_range|exact Hbytes].
Qed.

Local Lemma scalar_page_low_bits (va : vaddr) (bytes : Z) :
  1 <= bytes <= 8 -> 4096 < bv_unsigned va mod 4096 + bytes ->
  @uint 3 (@subrange_vec_dec 64 va 2 0) = bv_unsigned va mod 4096 - (4096 - 8).
Proof.
  intros Hbytes Hcross.
  change (Z.of_N (Z.to_N (bv_unsigned (bv_extract 0 3 va))) =
    bv_unsigned va mod 4096 - (4096 - 8)).
  rewrite Z2N.id by apply bv_unsigned_in_range.
  rewrite bv_extract_unsigned, Z.shiftr_0_r.
  change (bv_unsigned va mod 8 = bv_unsigned va mod 4096 - (4096 - 8)).
  pose proof (Z.div_mod (bv_unsigned va) 4096 ltac:(lia)) as Hd.
  pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)) as Hr.
  replace (bv_unsigned va) with
    ((bv_unsigned va mod 4096 - (4096 - 8)) +
      (511 + 512 * (bv_unsigned va / 4096)) * 8) at 1 by lia.
  rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Theorem sail_scalar_page_split (va : vaddr) (bytes : Z) :
  1 <= bytes <= 8 ->
  let first := scalar_first_page_bytes (bv_unsigned va) bytes in
  @Sail.split_on_page_boundary 64 va bytes = ST.returnM (first, bytes - first).
Proof.
  intro Hbytes.
  unfold Sail.split_on_page_boundary, scalar_first_page_bytes.
  cbn beta zeta.
  match goal with
  | |- context [@update_subrange_vec_dec 64 ?w ?hi ?lo ?b] =>
      change (@update_subrange_vec_dec 64 w hi lo b) with scalar_page_mask
  end.
  rewrite scalar_page_mask_test by exact Hbytes.
  destruct (bv_unsigned va mod 4096 + bytes <=? 4096) eqn:Hsame.
  - apply Z.leb_le in Hsame. rewrite Z.min_l by lia.
    replace (bytes - bytes) with 0 by lia. reflexivity.
  - apply Z.leb_gt in Hsame. rewrite Z.min_r by lia.
    match goal with
    | |- context [@uint ?dim (@subrange_vec_dec ?n ?w ?hi ?lo)] =>
        change (@uint dim (@subrange_vec_dec n w hi lo)) with
          (@uint 3 (@subrange_vec_dec 64 va 2 0))
    end.
    rewrite (scalar_page_low_bits va bytes) by assumption.
    change (pow2 3) with 8.
    replace (8 - (bv_unsigned va mod 4096 - (4096 - 8))) with
      (4096 - bv_unsigned va mod 4096) by lia.
    assert (Hfirst : (4096 - bv_unsigned va mod 4096 <? bytes) = true)
      by (apply Z.ltb_lt; lia).
    rewrite Hfirst. reflexivity.
Qed.

Lemma sail_scalar_address_offset (addr : paddr) (offset : Z) :
  @add_vec_int 64 addr offset = bv_add_Z addr offset.
Proof.
  change (bv_add addr (Z_to_bv 64 offset) = bv_add_Z addr offset).
  apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned, Z_to_bv_unsigned.
  unfold bv_wrap. apply Zplus_mod_idemp_r.
Qed.

Lemma sail_scalar_chunk_order (chunks : Z) :
  Sail.misaligned_order chunks = (0, chunks - 1, 1).
Proof. reflexivity. Qed.

Lemma sail_scalar_cannot_split (pa : paddr) (bytes exp : Z) :
  Sail.split_misaligned (ST.Physaddr pa) bytes exp ST.CannotSplit =
  ST.returnM (1, bytes).
Proof. reflexivity. Qed.
