(** * Reserved raw integer LOAD and STORE decode rejection *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  ScalarAccessBoardExactPmaIllegalBaseFromFetch ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessFpSignDecode SailWordOps MemComposition MulEquiv_DecodeFull.

Open Scope Z_scope.

Lemma scalar_raw_integer_reserved_load_source_decode raw :
  bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
  bv_extract 12 3 raw = Z_to_bv 3 7 ->
  decode32 raw = None.
Proof.
  intros Hopcode Hfunct3. unfold decode32. cbn beta zeta.
  rewrite Hopcode. cbn beta iota zeta. rewrite Hfunct3. reflexivity.
Qed.

Lemma scalar_raw_integer_reserved_store_source_decode raw :
  bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
  4 <= bv_unsigned (bv_extract 12 3 raw) ->
  decode32 raw = None.
Proof.
  intros Hopcode Hfunct3. unfold decode32. cbn beta zeta.
  pose proof (f_equal bv_unsigned Hopcode) as HopcodeZ.
  change (bv_unsigned (bv_extract 0 7 raw) = 0x23) in HopcodeZ.
  assert (Hrange : 0 <= bv_unsigned (bv_extract 12 3 raw) < 8).
  { apply bv_unsigned_in_range. }
  assert (Hcases : bv_unsigned (bv_extract 12 3 raw) = 4 \/
    bv_unsigned (bv_extract 12 3 raw) = 5 \/
    bv_unsigned (bv_extract 12 3 raw) = 6 \/
    bv_unsigned (bv_extract 12 3 raw) = 7) by lia.
  destruct Hcases as [Hbad|[Hbad|[Hbad|Hbad]]];
    rewrite HopcodeZ, Hbad; reflexivity.
Qed.

Lemma scalar_raw_integer_reserved_load_width_guard raw :
  bv_extract 12 3 raw = Z_to_bv 3 7 ->
  Sail.valid_load_encdec
    (Sail.width_enc_backwards (@subrange_vec_dec 32 raw 13 12))
    (Sail.bool_bit_backwards (@subrange_vec_dec 32 raw 14 14)) = false.
Proof.
  intro Hfunct3.
  assert (Htop : @subrange_vec_dec 32 raw 14 14 = bv_extract 14 1 raw).
  { unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx.
    rewrite MachineWord.cast_idx_refl. reflexivity. }
  assert (Hlow : @subrange_vec_dec 32 raw 13 12 = bv_extract 12 2 raw).
  { unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx.
    rewrite MachineWord.cast_idx_refl. reflexivity. }
  rewrite Htop, Hlow.
  pose proof (MemComposition.bv_extract_extract 2 1 12 3 32 raw ltac:(lia)) as Htop_extract.
  pose proof (MemComposition.bv_extract_extract 0 2 12 3 32 raw ltac:(lia)) as Hlow_extract.
  change (bv_extract 2 1 (bv_extract 12 3 raw) = bv_extract 14 1 raw) in Htop_extract.
  change (bv_extract 0 2 (bv_extract 12 3 raw) = bv_extract 12 2 raw) in Hlow_extract.
  rewrite <- Htop_extract, <- Hlow_extract, Hfunct3.
  cbv [Sail.valid_load_encdec Sail.width_enc_backwards Sail.bool_bit_backwards Sail.xlen_bytes].
  reflexivity.
Qed.

Theorem scalar_raw_integer_reserved_memory_uses_illegal_schedule `{FloatOps}
    initial_ram disk sectors raw :
  (bv_extract 0 7 raw = Z_to_bv 7 0x03 /\
   bv_extract 12 3 raw = Z_to_bv 3 7 /\
   Sail.ext_decode raw = ST.returnM (ST.ILLEGAL raw) \/
   bv_extract 0 7 raw = Z_to_bv 7 0x23 /\
   4 <= bv_unsigned (bv_extract 12 3 raw) /\
   Sail.ext_decode raw = ST.returnM (ST.ILLEGAL raw)) ->
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_illegal_base_fetch_input raw).
Proof.
  intros Hclass. destruct Hclass as [[Hopcode [Hfunct3 Hsail]] |
    [Hopcode [Hfunct3 Hsail]]].
  - apply scalar_exact_board_illegal_base_fetch_ram_outcome_matcher.
    + now apply scalar_raw_integer_reserved_load_source_decode.
    + exact Hsail.
  - apply scalar_exact_board_illegal_base_fetch_ram_outcome_matcher.
    + now apply scalar_raw_integer_reserved_store_source_decode.
    + exact Hsail.
Qed.

Lemma scalar_raw_integer_reserved_7003_sail_decode :
  Sail.ext_decode (Z_to_bv 32 0x7003) =
    ST.returnM (ST.ILLEGAL (Z_to_bv 32 0x7003)).
Proof. vm_compute. reflexivity. Qed.

Corollary scalar_raw_integer_reserved_7003_uses_illegal_schedule `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_illegal_base_fetch_input (Z_to_bv 32 0x7003)).
Proof.
  apply scalar_raw_integer_reserved_memory_uses_illegal_schedule.
  left. split; [apply bv_eq; vm_compute; reflexivity|].
  split; [apply bv_eq; vm_compute; reflexivity|].
  exact scalar_raw_integer_reserved_7003_sail_decode.
Qed.

Lemma scalar_raw_integer_reserved_4023_sail_decode :
  Sail.ext_decode (Z_to_bv 32 0x4023) =
    ST.returnM (ST.ILLEGAL (Z_to_bv 32 0x4023)).
Proof. vm_compute. reflexivity. Qed.

Corollary scalar_raw_integer_reserved_4023_uses_illegal_schedule `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_illegal_base_fetch_input (Z_to_bv 32 0x4023)).
Proof.
  apply scalar_raw_integer_reserved_memory_uses_illegal_schedule.
  right. split; [apply bv_eq; vm_compute; reflexivity|].
  split; [vm_compute; discriminate|].
  exact scalar_raw_integer_reserved_4023_sail_decode.
Qed.

Lemma scalar_raw_integer_reserved_5023_sail_decode :
  Sail.ext_decode (Z_to_bv 32 0x5023) =
    ST.returnM (ST.ILLEGAL (Z_to_bv 32 0x5023)).
Proof. vm_compute. reflexivity. Qed.

Corollary scalar_raw_integer_reserved_5023_uses_illegal_schedule `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_illegal_base_fetch_input (Z_to_bv 32 0x5023)).
Proof.
  apply scalar_raw_integer_reserved_memory_uses_illegal_schedule.
  right. split; [apply bv_eq; vm_compute; reflexivity|].
  split; [vm_compute; discriminate|].
  exact scalar_raw_integer_reserved_5023_sail_decode.
Qed.

Lemma scalar_raw_integer_reserved_6023_sail_decode :
  Sail.ext_decode (Z_to_bv 32 0x6023) =
    ST.returnM (ST.ILLEGAL (Z_to_bv 32 0x6023)).
Proof. vm_compute. reflexivity. Qed.

Corollary scalar_raw_integer_reserved_6023_uses_illegal_schedule `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_illegal_base_fetch_input (Z_to_bv 32 0x6023)).
Proof.
  apply scalar_raw_integer_reserved_memory_uses_illegal_schedule.
  right. split; [apply bv_eq; vm_compute; reflexivity|].
  split; [vm_compute; discriminate|].
  exact scalar_raw_integer_reserved_6023_sail_decode.
Qed.

Lemma scalar_raw_integer_reserved_7023_sail_decode :
  Sail.ext_decode (Z_to_bv 32 0x7023) =
    ST.returnM (ST.ILLEGAL (Z_to_bv 32 0x7023)).
Proof. vm_compute. reflexivity. Qed.

Corollary scalar_raw_integer_reserved_7023_uses_illegal_schedule `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_illegal_base_fetch_input (Z_to_bv 32 0x7023)).
Proof.
  apply scalar_raw_integer_reserved_memory_uses_illegal_schedule.
  right. split; [apply bv_eq; vm_compute; reflexivity|].
  split; [vm_compute; discriminate|].
  exact scalar_raw_integer_reserved_7023_sail_decode.
Qed.
