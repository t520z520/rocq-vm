From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode PMP Sv39.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailWordOps Bitfield XRegBridge PCBridge
  RamReadAdapter ClockBridge CounterCsrWrite SeqMacro SailMacro
  TryStepSuccess BareFetch SailEarlyReturn.
From RocqVMProofs.SailEquiv Require SailPostlude SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.

Definition vm_csrop (op : ST.csrop) : CsrOp :=
  match op with
  | ST.CSRRW => CsrRW
  | ST.CSRRS => CsrRS
  | ST.CSRRC => CsrRC
  end.

Definition csr_funct3 (imm : bool) (op : ST.csrop) : bv 3 :=
  Z_to_bv 3 ((if imm then 4 else 0) +
    match op with ST.CSRRW => 1 | ST.CSRRS => 2 | ST.CSRRC => 3 end).

Definition encode_csr_raw (csr : csr_addr) (src rd : reg_id) (imm : bool) (op : ST.csrop) : word32 :=
  bv_concat 32 csr
    (bv_concat 20 src
      (bv_concat 15 (csr_funct3 imm op)
        (bv_concat 12 rd (Z_to_bv 7 0x73)))).

Definition encode_csr_reg (csr : csr_addr) (rs1 rd : reg_id) (op : ST.csrop) : word32 :=
  encode_csr_raw csr rs1 rd false op.

Definition encode_csr_imm (csr : csr_addr) (uimm rd : reg_id) (op : ST.csrop) : word32 :=
  encode_csr_raw csr uimm rd true op.

Local Ltac low_concat n m := rewrite (extract_concat_low n m) by lia.
Local Ltac high_concat n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma encode_csr_opcode csr src rd imm op :
  bv_extract 0 7 (encode_csr_raw csr src rd imm op) = Z_to_bv 7 0x73.
Proof.
  unfold encode_csr_raw.
  low_concat 12%N 20%N. low_concat 5%N 15%N. low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply extract_all.
Qed.

Lemma encode_csr_rd csr src rd imm op :
  bv_extract 7 5 (encode_csr_raw csr src rd imm op) = rd.
Proof.
  unfold encode_csr_raw.
  low_concat 12%N 20%N. low_concat 5%N 15%N. low_concat 3%N 12%N. high_concat 5%N 7%N.
Qed.

Lemma encode_csr_funct3 csr src rd imm op :
  bv_extract 12 3 (encode_csr_raw csr src rd imm op) = csr_funct3 imm op.
Proof.
  unfold encode_csr_raw.
  low_concat 12%N 20%N. low_concat 5%N 15%N. high_concat 3%N 12%N.
Qed.

Lemma encode_csr_src csr src rd imm op :
  bv_extract 15 5 (encode_csr_raw csr src rd imm op) = src.
Proof.
  unfold encode_csr_raw.
  low_concat 12%N 20%N. high_concat 5%N 15%N.
Qed.

Lemma encode_csr_csr csr src rd imm op :
  bv_extract 20 12 (encode_csr_raw csr src rd imm op) = csr.
Proof.
  unfold encode_csr_raw. high_concat 12%N 20%N.
Qed.

Theorem vm_decode_csr_reg csr rs1 rd op :
  decode32 (encode_csr_reg csr rs1 rd op) = Some (I_CSRReg (vm_csrop op) rd rs1 csr).
Proof.
  unfold decode32, encode_csr_reg. cbn beta zeta.
  rewrite encode_csr_opcode. change (bv_unsigned (Z_to_bv 7 0x73)) with 0x73.
  cbn iota.
  rewrite encode_csr_funct3, encode_csr_rd, encode_csr_src, encode_csr_csr.
  destruct op; reflexivity.
Qed.

Theorem vm_decode_csr_imm csr uimm rd op :
  decode32 (encode_csr_imm csr uimm rd op) = Some (I_CSRImm (vm_csrop op) rd uimm csr).
Proof.
  unfold decode32, encode_csr_imm. cbn beta zeta.
  rewrite encode_csr_opcode. change (bv_unsigned (Z_to_bv 7 0x73)) with 0x73.
  cbn iota.
  rewrite encode_csr_funct3, encode_csr_rd, encode_csr_src, encode_csr_csr.
  destruct op; reflexivity.
Qed.

Lemma ram_csr_not_compressed ram pc csr src rd imm op :
  ram_word32 ram pc = encode_csr_raw csr src rd imm op ->
  is_compressed (ram_half ram pc) = false.
Proof.
  intro Hword. apply ram_word32_not_compressed. rewrite Hword.
  unfold encode_csr_raw.
  low_concat 12%N 20%N. low_concat 5%N 15%N. low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply bv_eq. reflexivity.
Qed.

Local Lemma reg_decoding_matches (r : reg_id) : Sail.encdec_reg_backwards_matches r = true.
Proof. reflexivity. Qed.

Local Lemma reg_decoding_id (r : reg_id) :
  Sail.encdec_reg_backwards r = ST.returnM (ST.Regidx r).
Proof.
  unfold Sail.encdec_reg_backwards. cbn [Sail.base_E_enabled Sail.regidx_bit_width].
  change (ST.returnM (ST.Regidx (TypeCasts.autocast (T := Values.mword)
    (@subrange_vec_dec 5 r 4 0))) = ST.returnM (ST.Regidx r)).
  now rewrite TypeCasts.autocast_refl, (sail_low5 5), extract_all.
Qed.

Local Lemma csr_not_zicbop csr src rd imm op :
  @eq_vec 15 (@subrange_vec_dec 32 (encode_csr_raw csr src rd imm op) 14 0)
    (Z_to_bv 15 0x6013) = false.
Proof.
  apply eq_vec_false_iff. rewrite (sail_low15 32).
  unfold encode_csr_raw. low_concat 12%N 20%N. low_concat 5%N 15%N.
  rewrite extract_all. intro He. apply (f_equal (bv_extract 0 7)) in He.
  rewrite (extract_concat_low 3 12), (extract_concat_low 5 7) in He by lia.
  rewrite extract_all in He. apply (f_equal bv_unsigned) in He. discriminate He.
Qed.

Local Lemma ntl_disabled : Sail.currentlyEnabled ST.Ext_Zihintntl = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Local Lemma pause_disabled : Sail.currentlyEnabled ST.Ext_Zihintpause = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Local Lemma lp_disabled : Sail.currentlyEnabled ST.Ext_Zicfilp = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Local Lemma ntl_decode_succeeds (code : bv 5) :
  Sail.encdec_ntl_backwards_matches code = true ->
  exists op, Sail.encdec_ntl_backwards code = ST.returnM op.
Proof.
  unfold Sail.encdec_ntl_backwards_matches, Sail.encdec_ntl_backwards.
  cbn zeta. intros Hmatch.
  repeat match type of Hmatch with
  | context [if ?c then _ else _] => destruct c
  end; try discriminate Hmatch; eexists; reflexivity.
Qed.

Local Lemma skip_disabled_ntl (code : bv 5) matches :
  (if (Sail.encdec_ntl_backwards_matches code && matches)%bool then
    ST.Defs.bind (Sail.encdec_ntl_backwards code) (fun op =>
      ST.Defs.bind (Sail.currentlyEnabled ST.Ext_Zihintntl) (fun enabled =>
        ST.returnM (if enabled then Some (ST.NTL op) else None)))
   else ST.returnM None) = ST.returnM None.
Proof.
  rewrite ntl_disabled.
  destruct (Sail.encdec_ntl_backwards_matches code) eqn:H; [|reflexivity].
  destruct matches; [|reflexivity].
  destruct (ntl_decode_succeeds code H) as [op ->]. reflexivity.
Qed.

Local Lemma bind_return {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

Local Lemma and_boolM_false (m : ST.M bool) :
  ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false.
Proof. reflexivity. Qed.

Local Lemma csr_neq_funct3_zero csr src rd imm op (w : Values.mword 32) :
  bv_unsigned (bv_extract 12 3 w) = 0 ->
  @eq_vec 32 (encode_csr_raw csr src rd imm op) w = false.
Proof.
  intro Hw. apply eq_vec_false_iff. intro He.
  apply (f_equal (fun x => bv_unsigned (bv_extract 12 3 x))) in He.
  rewrite encode_csr_funct3, Hw in He.
  destruct imm, op; vm_compute in He; discriminate He.
Qed.

Local Lemma csr_neq_low15_funct3_0_or_4 csr src rd imm op (w : Values.mword 15) :
  (bool_decide (bv_unsigned (bv_extract 12 3 w) = 0) ||
   bool_decide (bv_unsigned (bv_extract 12 3 w) = 4))%bool = true ->
  @eq_vec 15 (@subrange_vec_dec 32 (encode_csr_raw csr src rd imm op) 14 0) w = false.
Proof.
  intro Hw. apply eq_vec_false_iff. rewrite (sail_low15 32). intro He.
  apply (f_equal (fun x => bv_unsigned (bv_extract 12 3 x))) in He.
  unfold encode_csr_raw in He.
  rewrite (extract_concat_low 12 20), (extract_concat_low 5 15) in He by lia.
  rewrite extract_all in He.
  rewrite (extract_concat_high 3 12), extract_all in He.
  rewrite <- He in Hw.
  destruct imm, op; vm_compute in Hw; discriminate Hw.
Qed.

Local Lemma sail_slice_bit14 (w : word32) :
  @subrange_vec_dec 32 w 14 14 = bv_extract 14 1 w.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx. rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Local Lemma sail_slice_bits13_12 (w : word32) :
  @subrange_vec_dec 32 w 13 12 = bv_extract 12 2 w.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx. rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Local Lemma sail_slice_bits31_20 (w : word32) :
  @subrange_vec_dec 32 w 31 20 = bv_extract 20 12 w.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx. rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Local Lemma encode_csr_bit14 csr src rd imm op :
  bv_extract 14 1 (encode_csr_raw csr src rd imm op) = Z_to_bv 1 (if imm then 1 else 0).
Proof.
  transitivity (bv_extract 2 1 (bv_extract 12 3 (encode_csr_raw csr src rd imm op))).
  - apply bv_eq. rewrite !bv_extract_unsigned.
    unfold bv_wrap, bv_modulus. cbn [Z.of_N]. apply Z.bits_inj_iff. intro k.
    destruct (Z.lt_ge_cases k 0) as [Hk | Hk].
    + rewrite !Z.testbit_neg_r by lia. reflexivity.
    + destruct (Z.lt_ge_cases k 1) as [Hk1 | Hk1].
      * assert (k = 0) by lia; subst k.
        rewrite !Z.mod_pow2_bits_low by lia.
        rewrite !Z.shiftr_spec by lia.
        rewrite Z.mod_pow2_bits_low by lia.
        rewrite Z.shiftr_spec by lia.
        try (f_equal; lia).
      * rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
  - rewrite encode_csr_funct3. destruct imm, op; apply bv_eq; vm_compute; reflexivity.
Qed.

Local Lemma encode_csr_op2 csr src rd imm op :
  bv_extract 12 2 (encode_csr_raw csr src rd imm op) =
  Z_to_bv 2 (match op with ST.CSRRW => 1 | ST.CSRRS => 2 | ST.CSRRC => 3 end).
Proof.
  transitivity (bv_extract 0 2 (bv_extract 12 3 (encode_csr_raw csr src rd imm op))).
  - apply bv_eq. rewrite !bv_extract_unsigned.
    unfold bv_wrap, bv_modulus. cbn [Z.of_N]. apply Z.bits_inj_iff. intro k.
    destruct (Z.lt_ge_cases k 0) as [Hk | Hk].
    + rewrite !Z.testbit_neg_r by lia. reflexivity.
    + destruct (Z.lt_ge_cases k 2) as [Hk2 | Hk2].
      * rewrite !Z.mod_pow2_bits_low by lia.
        rewrite !Z.shiftr_spec by lia.
        rewrite Z.mod_pow2_bits_low by lia.
        rewrite Z.shiftr_spec by lia.
        try (f_equal; lia).
      * rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
  - rewrite encode_csr_funct3. destruct imm, op; apply bv_eq; vm_compute; reflexivity.
Qed.

Local Lemma csrop_decoding_matches op :
  Sail.encdec_csrop_backwards_matches
    (Z_to_bv 2 (match op with ST.CSRRW => 1 | ST.CSRRS => 2 | ST.CSRRC => 3 end)) = true.
Proof. destruct op; vm_compute; reflexivity. Qed.

Local Lemma csrop_decoding_id op :
  Sail.encdec_csrop_backwards
    (Z_to_bv 2 (match op with ST.CSRRW => 1 | ST.CSRRS => 2 | ST.CSRRC => 3 end)) =
  ST.returnM op.
Proof. destruct op; vm_compute; reflexivity. Qed.

Local Lemma peel_if_false {A B} (b : bool) (t e : ST.M A) (k : A -> ST.M B) :
  b = false ->
  ST.Defs.bind (if b then t else e) k = ST.Defs.bind e k.
Proof. intros ->. reflexivity. Qed.

Local Lemma peel_true_branch {A B} (b : bool) (t e : ST.M (option A)) (k : option A -> ST.M B) :
  b = true ->
  ST.Defs.bind (if b then t else e) k = ST.Defs.bind t k.
Proof. intros ->. reflexivity. Qed.

Local Lemma peel_some {A} (ins : A) (k : ST.M A) :
  ST.Defs.bind (ST.returnM (Some ins))
    (fun w : option A => match w with Some i => ST.returnM i | None => k end) =
  ST.returnM ins.
Proof. reflexivity. Qed.

Local Lemma peel_root_if_false {A} (t e : ST.M A) :
  (if false then t else e) = e.
Proof. reflexivity. Qed.

Local Lemma peel_false_branch {A B} (b : bool) (t : ST.M (option A)) (k : option A -> ST.M B) :
  b = false ->
  ST.Defs.bind (if b then t else ST.returnM None) k = ST.Defs.bind (ST.returnM None) k.
Proof. intros ->. reflexivity. Qed.

Local Lemma peel_none {A} (k : ST.M A) :
  ST.Defs.bind (ST.returnM None)
    (fun w : option A => match w with Some i => ST.returnM i | None => k end) = k.
Proof. reflexivity. Qed.

Local Ltac simplify_csr_guard :=
  rewrite ?(sail_low7 32), ?encode_csr_opcode,
          ?sail_slice_funct3, ?encode_csr_funct3,
          ?reg_decoding_matches;
  try unfold Sail.encdec_uop_backwards_matches;
  try (erewrite csr_neq_funct3_zero; [| vm_compute; reflexivity]);
  try (erewrite csr_neq_low15_funct3_0_or_4; [| vm_compute; reflexivity]; rewrite ?Bool.andb_false_r);
  repeat match goal with
  | |- context [@eq_vec ?width ?lhs ?literal] =>
    lazymatch lhs with
    | Z_to_bv _ _ => idtac
    | csr_funct3 _ _ => idtac
    end;
    let flag := eval vm_compute in (@eq_vec width lhs literal) in
    let H := fresh in
    assert (H : @eq_vec width lhs literal = flag) by (vm_compute; reflexivity);
    rewrite H; try rewrite !Bool.andb_false_r; try rewrite !Bool.andb_false_l
  end.

Theorem sail_decode_csr_reg csr rs1 rd op :
  Sail.ext_decode (encode_csr_reg csr rs1 rd op) =
    ST.returnM (ST.CSRReg (csr, ST.Regidx rs1, ST.Regidx rd, op)).
Proof.
  unfold Sail.ext_decode, Sail.encdec_backwards, encode_csr_reg. cbn beta zeta.
  erewrite peel_false_branch; [| rewrite csr_not_zicbop, !Bool.andb_false_r; reflexivity].
  rewrite peel_none at 1.
  rewrite skip_disabled_ntl at 1. rewrite peel_none at 1.
  rewrite pause_disabled at 1. rewrite and_boolM_false at 1. rewrite bind_return at 1.
  try rewrite peel_root_if_false at 1.
  try (erewrite peel_false_branch; [| reflexivity]; rewrite peel_none at 1).
  rewrite lp_disabled at 1. rewrite and_boolM_false at 1. rewrite bind_return at 1.
  try rewrite peel_root_if_false at 1.
  try (erewrite peel_false_branch; [| reflexivity]; rewrite peel_none at 1).
  repeat (lazymatch goal with
  | |- ST.Defs.bind (if ?b then ?t else ?e) ?k = _ =>
    let H := fresh in
    assert (H : b = false) by (destruct op; simplify_csr_guard; reflexivity);
    rewrite (peel_if_false _ _ _ _ H); clear H;
    lazymatch goal with
    | |- ST.Defs.bind (ST.returnM None) _ = _ => rewrite peel_none at 1
    | _ => idtac
    end
  end).
  erewrite peel_true_branch.
  2: {
    rewrite sail_slice_rs1, sail_slice_bits13_12, sail_slice_rd, sail_slice_bit14, (sail_low7 32).
    rewrite encode_csr_src, encode_csr_op2, encode_csr_rd, encode_csr_bit14, encode_csr_opcode.
    rewrite !reg_decoding_matches, csrop_decoding_matches.
    vm_compute. reflexivity.
  }
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = _ =>
    let H := fresh in
    assert (H : body = ST.returnM (Some (ST.CSRReg (csr, ST.Regidx rs1, ST.Regidx rd, op)))) by
      (rewrite sail_slice_bits31_20, sail_slice_rs1, sail_slice_rd, sail_slice_bits13_12,
               encode_csr_csr, encode_csr_src, encode_csr_rd, encode_csr_op2,
               !reg_decoding_id, csrop_decoding_id; reflexivity);
    rewrite H at 1; clear H
  end.
  apply peel_some.
Qed.

Theorem sail_decode_csr_imm csr uimm rd op :
  Sail.ext_decode (encode_csr_imm csr uimm rd op) =
    ST.returnM (ST.CSRImm (csr, uimm, ST.Regidx rd, op)).
Proof.
  unfold Sail.ext_decode, Sail.encdec_backwards, encode_csr_imm. cbn beta zeta.
  erewrite peel_false_branch; [| rewrite csr_not_zicbop, !Bool.andb_false_r; reflexivity].
  rewrite peel_none at 1.
  rewrite skip_disabled_ntl at 1. rewrite peel_none at 1.
  rewrite pause_disabled at 1. rewrite and_boolM_false at 1. rewrite bind_return at 1.
  try rewrite peel_root_if_false at 1.
  try (erewrite peel_false_branch; [| reflexivity]; rewrite peel_none at 1).
  rewrite lp_disabled at 1. rewrite and_boolM_false at 1. rewrite bind_return at 1.
  try rewrite peel_root_if_false at 1.
  try (erewrite peel_false_branch; [| reflexivity]; rewrite peel_none at 1).
  repeat (lazymatch goal with
  | |- ST.Defs.bind (if ?b then ?t else ?e) ?k = _ =>
    let H := fresh in
    assert (H : b = false) by (destruct op; simplify_csr_guard; reflexivity);
    rewrite (peel_if_false _ _ _ _ H); clear H;
    lazymatch goal with
    | |- ST.Defs.bind (ST.returnM None) _ = _ => rewrite peel_none at 1
    | _ => idtac
    end
  end).
  (* Now at CSRReg: bit 14 is 1, so CSRReg guard is false *)
  erewrite peel_false_branch.
  2: {
    rewrite sail_slice_bit14, encode_csr_bit14.
    change (@eq_vec 1 (Z_to_bv 1 1) (MachineWord.MachineWord.Z_idx 1 'b "0")) with false.
    rewrite !Bool.andb_false_r, !Bool.andb_false_l. reflexivity.
  }
  rewrite peel_none at 1.
  (* Now at CSRImm *)
  erewrite peel_true_branch.
  2: {
    rewrite sail_slice_bits13_12, sail_slice_rd, sail_slice_bit14, (sail_low7 32).
    rewrite encode_csr_op2, encode_csr_rd, encode_csr_bit14, encode_csr_opcode.
    rewrite !reg_decoding_matches, csrop_decoding_matches.
    vm_compute. reflexivity.
  }
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = _ =>
    let H := fresh in
    assert (H : body = ST.returnM (Some (ST.CSRImm (csr, uimm, ST.Regidx rd, op)))) by
      (rewrite sail_slice_bits31_20, sail_slice_rs1, sail_slice_rd, sail_slice_bits13_12,
               encode_csr_csr, encode_csr_src, encode_csr_rd, encode_csr_op2,
               reg_decoding_id, csrop_decoding_id; reflexivity);
    rewrite H at 1; clear H
  end.
  apply peel_some.
Qed.

