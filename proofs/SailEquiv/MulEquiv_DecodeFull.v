From Stdlib Require Import List ZArith Lia FunctionalExtensionality.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps Bitfield
  MulEquiv_Op MulEquiv_Decode.

Open Scope Z_scope.
Module ST := sail_riscv_types.
Module Sail := sail_riscv.

(* Symbolic decoding for the RV64 M multiplication instructions.

   [sail_decode_mul] and [sail_decode_mul_run] are parameterised by an
   arbitrary [mul_op] [m] with [vm_mulop m = Some op]; instantiating [m]
   gives MUL, MULH, MULHSU and MULHU (explicit corollaries are provided at
   the end).  [sail_decode_mulw] and [sail_decode_mulw_run] cover MULW.

   The run statements use [with_registers reject_effects], so the only
   observable effect is the [misa] read performed by
   [currentlyEnabled Ext_M].  The hypothesis on [misa.M] is needed there;
   note that the exported [currentlyEnabled Ext_M] is not a pure
   [returnM], whereas [currentlyEnabled Ext_Zmmul] is.

   DIV/DIVU/REM/REMU/DIVW/DIVUW/REMW/REMUW have separate Sail decoder
   arms and are not covered here. *)

Local Ltac low_concat n m := rewrite (extract_concat_low n m) by lia.

(* ------------------------------------------------------------------ *)
(* Early extension/decoder guards.                                     *)
(* ------------------------------------------------------------------ *)

Local Lemma op_not_zicbop m rs1 rs2 rd :
  @eq_vec 15 (@subrange_vec_dec 32 (encode_mul m rs1 rs2 rd) 14 0)
    (Z_to_bv 15 0x6013) = false.
Proof.
  apply eq_vec_false_iff. rewrite (sail_low15 32).
  unfold encode_mul. low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N.
  rewrite extract_all. intro He. apply (f_equal (bv_extract 0 7)) in He.
  rewrite (extract_concat_low 3 12), (extract_concat_low 5 7) in He by lia.
  rewrite extract_all in He. apply (f_equal bv_unsigned) in He. discriminate He.
Qed.

(* A whole-word comparison can never match because the low opcode differs. *)
Local Lemma encode_mul_neq_word m rs1 rs2 rd (lit : word32) :
  bv_extract 0 7 lit <> Z_to_bv 7 0x33 ->
  @eq_vec 32 (encode_mul m rs1 rs2 rd) lit = false.
Proof.
  intros Hneq. apply eq_vec_false_iff. intro H.
  apply (f_equal (bv_extract 0 7)) in H.
  rewrite encode_mul_opcode in H.
  apply Hneq. symmetry. exact H.
Qed.

(* A 15-bit comparison likewise has the constant M opcode in its low bits. *)
Local Lemma encode_mul_neq_low15 m rs1 rs2 rd (lit : bv 15) :
  bv_extract 0 7 lit <> Z_to_bv 7 0x33 ->
  @eq_vec 15 (@subrange_vec_dec 32 (encode_mul m rs1 rs2 rd) 14 0) lit = false.
Proof.
  intros Hneq. apply eq_vec_false_iff. rewrite (sail_low15 32).
  unfold encode_mul. low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N.
  rewrite extract_all. intro He. apply (f_equal (bv_extract 0 7)) in He.
  rewrite (extract_concat_low 3 12), (extract_concat_low 5 7) in He by lia.
  rewrite extract_all in He. apply Hneq. symmetry. exact He.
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

Local Lemma and_boolM_true (m : ST.M bool) :
  ST.Defs.and_boolM (ST.returnM true) m = m.
Proof. reflexivity. Qed.

Local Lemma step_none {A B} (k1 : A -> ST.M B) (k2 : ST.M B) :
  ST.Defs.bind (ST.returnM (@None A)) (fun merge_var =>
    match merge_var with None => k2 | Some v => k1 v end) = k2.
Proof. reflexivity. Qed.

Local Lemma step_none_left {A B} (k1 : A -> ST.M B) (k2 : ST.M B) :
  ST.Defs.bind (ST.returnM (@None A))
    (fun merge_var => match merge_var with Some v => k1 v | None => k2 end) = k2.
Proof. reflexivity. Qed.

Local Lemma skip_pause_lp {A B} (bp bl : bool)
    (tp tl eu : ST.M (option A)) (K : option A -> ST.M B) :
  ST.Defs.bind
    (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Zihintpause) (ST.returnM bp))
    (fun w => ST.Defs.bind
       (if w then tp else
          ST.Defs.bind
            (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Zicfilp) (ST.returnM bl))
            (fun w' => if w' then tl else eu))
       K)
  = ST.Defs.bind eu K.
Proof. rewrite pause_disabled, lp_disabled. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Guard peeling.                                                      *)
(* ------------------------------------------------------------------ *)

Local Lemma peel_false_chain {A B} (test : bool) (X rest : ST.M (option A))
    (k : option A -> ST.M B) :
  test = false ->
  ST.Defs.bind (if test then X else rest) k = ST.Defs.bind rest k.
Proof. intros ->. reflexivity. Qed.

Local Ltac step_none_tac :=
  lazymatch goal with
  | |- ST.Defs.bind _ (fun _ => match _ with Some _ => _ | None => ?k2 end) = _ =>
    etransitivity; [apply step_none_left |]
  end.

Local Ltac peel_false_guard solve_guard :=
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then _ else _) _ = _ =>
    let Htest := fresh in
    assert (Htest : test = false) by solve_guard;
    refine (eq_trans (peel_false_chain test _ _ _ Htest) _);
    clear Htest; try step_none_tac
  end.

Local Ltac skip_pause_lp_guard :=
  lazymatch goal with
  | |- ST.Defs.bind
        (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Zihintpause) (ST.returnM ?bp))
        (fun w => ST.Defs.bind
           (if w then _ else
              ST.Defs.bind
                (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Zicfilp) (ST.returnM ?bl))
                (fun w' => if w' then _ else _))
           ?K) = _ =>
    refine (eq_trans (skip_pause_lp bp bl _ _ _ K) _)
  end.

Local Lemma reg_decoding_matches (r : reg_id) :
  Sail.encdec_reg_backwards_matches r = true.
Proof. reflexivity. Qed.

Local Lemma reg_decoding_id (r : reg_id) :
  Sail.encdec_reg_backwards r = ST.returnM (ST.Regidx r).
Proof.
  unfold Sail.encdec_reg_backwards. cbn [Sail.base_E_enabled Sail.regidx_bit_width].
  change (ST.returnM (ST.Regidx (TypeCasts.autocast (T := Values.mword)
    (@subrange_vec_dec 5 r 4 0))) = ST.returnM (ST.Regidx r)).
  now rewrite TypeCasts.autocast_refl, (sail_low5 5), extract_all.
Qed.

Local Ltac reduce_const_eq_vec :=
  match goal with
  | |- context [@eq_vec ?width (Z_to_bv ?n ?z) ?literal] =>
      let flag := eval vm_compute in (@eq_vec width (Z_to_bv n z) literal) in
      lazymatch flag with
      | true =>
          let H := fresh in
          assert (H : @eq_vec width (Z_to_bv n z) literal = true)
            by (vm_compute; reflexivity);
          rewrite H; clear H
      | false =>
          let H := fresh in
          assert (H : @eq_vec width (Z_to_bv n z) literal = false)
            by (vm_compute; reflexivity);
          rewrite H; clear H
      end
  end.

Local Ltac solve_false_branch :=
  try rewrite (sail_low7 32);
  try rewrite sail_slice_funct7;
  try rewrite sail_slice_funct3;
  try rewrite sail_slice_rs1;
  try rewrite sail_slice_rs2;
  try rewrite sail_slice_rd;
  try rewrite encode_mul_opcode;
  try rewrite encode_mul_funct7;
  try rewrite encode_mul_funct3;
  try rewrite encode_mul_rs1;
  try rewrite encode_mul_rs2;
  try rewrite encode_mul_rd;
  try rewrite !reg_decoding_matches;
  repeat (first
    [ match goal with
      | |- context [@eq_vec ?w (encode_mul ?m ?r1 ?r2 ?r3) ?lit] =>
          let H := fresh in
          assert (H : @eq_vec w (encode_mul m r1 r2 r3) lit = false)
            by (apply encode_mul_neq_word;
                let He := fresh in intro He;
                apply (f_equal bv_unsigned) in He;
                vm_compute in He; discriminate He);
          rewrite H; clear H
      end
    | match goal with
      | |- context [@eq_vec 15 (@subrange_vec_dec 32 (encode_mul ?m ?r1 ?r2 ?r3) 14 0) ?lit] =>
          let H := fresh in
          assert (H : @eq_vec 15 (@subrange_vec_dec 32 (encode_mul m r1 r2 r3) 14 0) lit = false)
            by (apply encode_mul_neq_low15;
                let He := fresh in intro He;
                apply (f_equal bv_unsigned) in He;
                vm_compute in He; discriminate He);
          rewrite H; clear H
      end
    | reduce_const_eq_vec ]);
  try rewrite !Bool.andb_false_r;
  try rewrite !Bool.andb_false_l;
  try rewrite !Bool.andb_true_r;
  try rewrite !Bool.andb_true_l;
  reflexivity.

(* ------------------------------------------------------------------ *)
(* The M extension guard and the final instruction.                    *)
(* ------------------------------------------------------------------ *)

Local Lemma currentlyEnabled_Zmmul_exact :
  Sail.currentlyEnabled ST.Ext_Zmmul = ST.returnM true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma currentlyEnabled_M_exact :
  Sail.currentlyEnabled ST.Ext_M =
    ST.Interface.Next
      (ST.Interface.RegRead (ST.R_bitvector_64 ST.misa) None)
      (fun x => ST.Interface.Ret
        (@eq_vec 1 (Sail._get_Misa_M x) ('b"1"))).
Proof. vm_compute. reflexivity. Qed.

Local Lemma currentlyEnabled_M_run s
    (Hmisa : @eq_vec 1 (Sail._get_Misa_M
      (ST.register_lookup (ST.R_bitvector_64 ST.misa) s)) ('b"1") = true) :
    sail_run (with_registers reject_effects)
      (Sail.currentlyEnabled ST.Ext_M) s true s
      [ST.Interface.IEvent (ST.Interface.RegRead (ST.R_bitvector_64 ST.misa) None)
         (ST.register_lookup (ST.R_bitvector_64 ST.misa) s)].
Proof.
  rewrite currentlyEnabled_M_exact.
  econstructor.
  - reflexivity.
  - cbn beta iota zeta. rewrite Hmisa. constructor.
Qed.

Local Lemma bind_or_boolM_enabled {A} (ins : A) :
  ST.Defs.bind
    (ST.Defs.or_boolM (Sail.currentlyEnabled ST.Ext_M) (Sail.currentlyEnabled ST.Ext_Zmmul))
    (fun w => ST.returnM (if w then Some ins else None)) =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_M)
    (fun _ => ST.returnM (Some ins)).
Proof.
  rewrite currentlyEnabled_Zmmul_exact, currentlyEnabled_M_exact.
  unfold ST.Defs.or_boolM, ST.Defs.bind, ST.Interface.iMon_bind.
  cbn beta iota zeta.
  apply f_equal.
  apply functional_extensionality. intro x.
  cbn beta iota zeta.
  destruct (@eq_vec 1 (Sail._get_Misa_M x) ('b"1")); reflexivity.
Qed.

Local Lemma bind_or_effect_some {A} (ins : A)
    (Ksome : A -> ST.M A) (k2 : ST.M A) :
  ST.Defs.bind
    (ST.Defs.bind (Sail.currentlyEnabled ST.Ext_M)
       (fun _ => ST.returnM (Some ins)))
    (fun w => match w with Some r => Ksome r | None => k2 end) =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_M)
    (fun _ => Ksome ins).
Proof.
  rewrite currentlyEnabled_M_exact.
  unfold ST.Defs.bind, ST.Interface.iMon_bind.
  cbn beta iota zeta.
  apply f_equal.
  apply functional_extensionality. intro x.
  cbn beta iota zeta.
  destruct (@eq_vec 1 (Sail._get_Misa_M x) ('b"1")); reflexivity.
Qed.

Local Lemma bind_or_effect_some_any {A} (ins : A) (K : option A -> ST.M A) :
  K (Some ins) = ST.returnM ins ->
  ST.Defs.bind
    (ST.Defs.bind (Sail.currentlyEnabled ST.Ext_M)
       (fun _ => ST.returnM (Some ins))) K =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_M)
    (fun _ => ST.returnM ins).
Proof.
  intros HK.
  rewrite currentlyEnabled_M_exact.
  unfold ST.Defs.bind, ST.Interface.iMon_bind.
  cbn beta iota zeta.
  apply f_equal.
  apply functional_extensionality. intro x.
  cbn beta iota zeta.
  exact HK.
Qed.

Local Ltac solve_mul_guard Hm :=
  rewrite (sail_low7 32), encode_mul_opcode,
    sail_slice_funct3, sail_slice_funct7, encode_mul_funct3, encode_mul_funct7,
    !reg_decoding_matches;
  rewrite (proj2 (sail_encdec_mul_op_matches_valid _ _ Hm));
  vm_compute; reflexivity.

(* ------------------------------------------------------------------ *)
(* MULW (RV64 M).                                                       *)
(* ------------------------------------------------------------------ *)

Definition encode_mulw (rs1 rs2 rd : reg_id) : word32 :=
  bv_concat 32 (Z_to_bv 7 0x01)
    (bv_concat 25 rs2 (bv_concat 20 rs1 (bv_concat 15 (Z_to_bv 3 0)
      (bv_concat 12 rd (Z_to_bv 7 0x3B))))).

Local Ltac high_concat n m := rewrite (extract_concat_high n m); apply extract_all.

Local Lemma encode_mulw_opcode rs1 rs2 rd :
  bv_extract 0 7 (encode_mulw rs1 rs2 rd) = Z_to_bv 7 0x3B.
Proof.
  unfold encode_mulw. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply extract_all.
Qed.

Local Lemma encode_mulw_rd rs1 rs2 rd :
  bv_extract 7 5 (encode_mulw rs1 rs2 rd) = rd.
Proof.
  unfold encode_mulw. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. low_concat 3%N 12%N. high_concat 5%N 7%N.
Qed.

Local Lemma encode_mulw_funct3 rs1 rs2 rd :
  bv_extract 12 3 (encode_mulw rs1 rs2 rd) = Z_to_bv 3 0.
Proof.
  unfold encode_mulw. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. high_concat 3%N 12%N.
Qed.

Local Lemma encode_mulw_rs1 rs1 rs2 rd :
  bv_extract 15 5 (encode_mulw rs1 rs2 rd) = rs1.
Proof.
  unfold encode_mulw. low_concat 7%N 25%N. low_concat 5%N 20%N.
  high_concat 5%N 15%N.
Qed.

Local Lemma encode_mulw_rs2 rs1 rs2 rd :
  bv_extract 20 5 (encode_mulw rs1 rs2 rd) = rs2.
Proof. unfold encode_mulw. low_concat 7%N 25%N. high_concat 5%N 20%N. Qed.

Local Lemma encode_mulw_funct7 rs1 rs2 rd :
  bv_extract 25 7 (encode_mulw rs1 rs2 rd) = Z_to_bv 7 0x01.
Proof. unfold encode_mulw. high_concat 7%N 25%N. Qed.

Theorem vm_decode_mulw rs1 rs2 rd :
  decode32 (encode_mulw rs1 rs2 rd) = Some (I_MulDiv32 Md32MUL rd rs1 rs2).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_mulw_opcode.
  change (bv_unsigned (Z_to_bv 7 0x3B)) with 0x3B.
  cbn iota.
  rewrite encode_mulw_funct7, encode_mulw_funct3,
    encode_mulw_rd, encode_mulw_rs1, encode_mulw_rs2.
  reflexivity.
Qed.

Local Lemma mulw_not_zicbop rs1 rs2 rd :
  @eq_vec 15 (@subrange_vec_dec 32 (encode_mulw rs1 rs2 rd) 14 0)
    (Z_to_bv 15 0x6013) = false.
Proof.
  apply eq_vec_false_iff. rewrite (sail_low15 32).
  unfold encode_mulw. low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N.
  rewrite extract_all. intro He. apply (f_equal (bv_extract 0 7)) in He.
  rewrite (extract_concat_low 3 12), (extract_concat_low 5 7) in He by lia.
  rewrite extract_all in He. apply (f_equal bv_unsigned) in He. discriminate He.
Qed.

Local Lemma encode_mulw_neq_word rs1 rs2 rd (lit : word32) :
  bv_extract 0 7 lit <> Z_to_bv 7 0x3B ->
  @eq_vec 32 (encode_mulw rs1 rs2 rd) lit = false.
Proof.
  intros Hneq. apply eq_vec_false_iff. intro H.
  apply (f_equal (bv_extract 0 7)) in H.
  rewrite encode_mulw_opcode in H.
  apply Hneq. symmetry. exact H.
Qed.

Local Lemma encode_mulw_neq_low15 rs1 rs2 rd (lit : bv 15) :
  bv_extract 0 7 lit <> Z_to_bv 7 0x3B ->
  @eq_vec 15 (@subrange_vec_dec 32 (encode_mulw rs1 rs2 rd) 14 0) lit = false.
Proof.
  intros Hneq. apply eq_vec_false_iff. rewrite (sail_low15 32).
  unfold encode_mulw. low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N.
  rewrite extract_all. intro He. apply (f_equal (bv_extract 0 7)) in He.
  rewrite (extract_concat_low 3 12), (extract_concat_low 5 7) in He by lia.
  rewrite extract_all in He. apply Hneq. symmetry. exact He.
Qed.

Local Ltac solve_false_branch_mulw :=
  try rewrite (sail_low7 32);
  try rewrite sail_slice_funct7;
  try rewrite encode_mulw_opcode;
  try rewrite encode_mulw_funct7;
  try rewrite !reg_decoding_matches;
  repeat (first
    [ match goal with
      | |- context [@eq_vec ?w (encode_mulw ?r1 ?r2 ?r3) ?lit] =>
          let H := fresh in
          assert (H : @eq_vec w (encode_mulw r1 r2 r3) lit = false)
            by (apply encode_mulw_neq_word;
                let He := fresh in intro He;
                apply (f_equal bv_unsigned) in He;
                vm_compute in He; discriminate He);
          rewrite H; clear H
      end
    | match goal with
      | |- context [@eq_vec 15 (@subrange_vec_dec 32 (encode_mulw ?r1 ?r2 ?r3) 14 0) ?lit] =>
          let H := fresh in
          assert (H : @eq_vec 15 (@subrange_vec_dec 32 (encode_mulw r1 r2 r3) 14 0) lit = false)
            by (apply encode_mulw_neq_low15;
                let He := fresh in intro He;
                apply (f_equal bv_unsigned) in He;
                vm_compute in He; discriminate He);
          rewrite H; clear H
      end
    | reduce_const_eq_vec ]);
  try rewrite !Bool.andb_false_r;
  try rewrite !Bool.andb_false_l;
  try rewrite !Bool.andb_true_r;
  try rewrite !Bool.andb_true_l;
  reflexivity.

Local Lemma bind_and_or_boolM_enabled {A} (ins : A) :
  ST.Defs.bind
    (ST.Defs.and_boolM (ST.returnM (Z.eqb Sail.xlen 64))
       (ST.Defs.or_boolM (Sail.currentlyEnabled ST.Ext_M)
          (Sail.currentlyEnabled ST.Ext_Zmmul)))
    (fun w => ST.returnM (if w then Some ins else None)) =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_M)
    (fun _ => ST.returnM (Some ins)).
Proof.
  assert (Hx : Z.eqb Sail.xlen 64 = true) by (vm_compute; reflexivity).
  rewrite Hx.
  unfold ST.Defs.and_boolM, ST.Defs.bind, ST.Interface.iMon_bind.
  cbn beta iota zeta.
  apply bind_or_boolM_enabled.
Qed.

Local Ltac solve_mulw_guard :=
  rewrite (sail_low7 32), encode_mulw_opcode,
    sail_slice_funct3, sail_slice_funct7, encode_mulw_funct3, encode_mulw_funct7,
    !reg_decoding_matches;
  vm_compute; reflexivity.


Local Ltac solve_hi :=
  try rewrite (sail_low7 32);
  try rewrite sail_slice_funct7;
  try rewrite encode_mulw_opcode;
  try rewrite encode_mulw_funct7;
  try rewrite !reg_decoding_matches;
  repeat (first
    [ match goal with
      | |- context [@eq_vec ?w (encode_mulw ?r1 ?r2 ?r3) ?lit] =>
          let H := fresh in
          assert (H : @eq_vec w (encode_mulw r1 r2 r3) lit = false)
            by (apply encode_mulw_neq_word;
                let He := fresh in intro He;
                apply (f_equal bv_unsigned) in He;
                vm_compute in He; discriminate He);
          rewrite H; clear H
      end
    | match goal with
      | |- context [@eq_vec 15 (@subrange_vec_dec 32 (encode_mulw ?r1 ?r2 ?r3) 14 0) ?lit] =>
          let H := fresh in
          assert (H : @eq_vec 15 (@subrange_vec_dec 32 (encode_mulw r1 r2 r3) 14 0) lit = false)
            by (apply encode_mulw_neq_low15;
                let He := fresh in intro He;
                apply (f_equal bv_unsigned) in He;
                vm_compute in He; discriminate He);
          rewrite H; clear H
      end
    | reduce_const_eq_vec ]);
  try rewrite !Bool.andb_false_r;
  try rewrite !Bool.andb_false_l;
  try rewrite !Bool.andb_true_r;
  try rewrite !Bool.andb_true_l;
  reflexivity.


Local Ltac collapse_words :=
  progress (repeat (first
    [ match goal with
      | |- context [@eq_vec ?w (encode_mulw ?r1 ?r2 ?r3) ?lit] =>
          let H := fresh in
          assert (H : @eq_vec w (encode_mulw r1 r2 r3) lit = false)
            by (apply encode_mulw_neq_word;
                let He := fresh in intro He;
                apply (f_equal bv_unsigned) in He;
                vm_compute in He; discriminate He);
          rewrite H; clear H
      end
    | match goal with
      | |- context [@eq_vec 15 (@subrange_vec_dec 32 (encode_mulw ?r1 ?r2 ?r3) 14 0) ?lit] =>
          let H := fresh in
          assert (H : @eq_vec 15 (@subrange_vec_dec 32 (encode_mulw r1 r2 r3) 14 0) lit = false)
            by (apply encode_mulw_neq_low15;
                let He := fresh in intro He;
                apply (f_equal bv_unsigned) in He;
                vm_compute in He; discriminate He);
          rewrite H; clear H
      end ]));
  cbn beta iota zeta.


Local Ltac collapse_chain :=
  try rewrite (sail_low7 32);
  try rewrite sail_slice_funct7;
  try rewrite encode_mulw_opcode;
  try rewrite encode_mulw_funct7;
  try rewrite !reg_decoding_matches;
  repeat (first
    [ match goal with
      | |- context [@eq_vec ?w (encode_mulw ?r1 ?r2 ?r3) ?lit] =>
          let H := fresh in
          assert (H : @eq_vec w (encode_mulw r1 r2 r3) lit = false)
            by (apply encode_mulw_neq_word;
                let He := fresh in intro He;
                apply (f_equal bv_unsigned) in He;
                vm_compute in He; discriminate He);
          rewrite H; clear H
      end
    | match goal with
      | |- context [@eq_vec 15 (@subrange_vec_dec 32 (encode_mulw ?r1 ?r2 ?r3) 14 0) ?lit] =>
          let H := fresh in
          assert (H : @eq_vec 15 (@subrange_vec_dec 32 (encode_mulw r1 r2 r3) 14 0) lit = false)
            by (apply encode_mulw_neq_low15;
                let He := fresh in intro He;
                apply (f_equal bv_unsigned) in He;
                vm_compute in He; discriminate He);
          rewrite H; clear H
      end
    | reduce_const_eq_vec ]);
  try rewrite !Bool.andb_false_r;
  try rewrite !Bool.andb_false_l;
  try rewrite !Bool.andb_true_r;
  try rewrite !Bool.andb_true_l;
  cbn beta iota zeta; reflexivity.

Local Lemma bind_chain_congr {A B} (chain chain' : ST.M (option A))
    (K : option A -> ST.M B) (rhs : ST.M B) :
  chain = chain' -> ST.Defs.bind chain' K = rhs -> ST.Defs.bind chain K = rhs.
Proof. intros -> H. exact H. Qed.

Local Ltac peel_congr solve_guard :=
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?X else ?rest) ?K = ?rhs =>
      let H := fresh in
      assert (H : (if test then X else rest) = ST.returnM None) by
        (collapse_chain);
      refine (bind_chain_congr (if test then X else rest) (ST.returnM None) K rhs H _);
      unfold ST.Defs.bind, ST.Interface.iMon_bind; cbn beta iota zeta
  end.

Local Lemma peel_chain_congr {A B} (chain : ST.M (option A))
    (Ksome : A -> ST.M B) (k2 rhs : ST.M B) :
  chain = ST.returnM (@None A) ->
  k2 = rhs ->
  ST.Defs.bind chain
    (fun w => match w with Some r => Ksome r | None => k2 end) = rhs.
Proof. intros -> H. rewrite H. apply step_none_left. Qed.

Local Ltac peel_congr2 solve_guard :=
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?X else ?rest)
         (fun w => match w with Some r => ?Ksome r | None => ?k2 end) = ?rhs =>
      refine (peel_chain_congr (if test then X else rest) Ksome k2 rhs _ _);
      [ collapse_chain
      | ]
  end.

Local Ltac peel_all solve_guard :=
  first [ peel_congr2 solve_guard; peel_all solve_guard | idtac ].

Theorem sail_decode_mulw rs1 rs2 rd :
  Sail.ext_decode (encode_mulw rs1 rs2 rd) =
    ST.Defs.bind (Sail.currentlyEnabled ST.Ext_M)
      (fun _ => ST.returnM (ST.MULW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd))).
Proof.
  unfold Sail.ext_decode, Sail.encdec_backwards. cbn beta zeta.
  peel_false_guard ltac:(rewrite mulw_not_zicbop, !Bool.andb_false_r; reflexivity).
  rewrite skip_disabled_ntl at 1; step_none_tac.
  skip_pause_lp_guard.
  peel_false_guard ltac:(rewrite (sail_low7 32), encode_mulw_opcode,
    reg_decoding_matches; vm_compute; reflexivity).
  peel_all ltac:(solve_hi).
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then _ else _) _ = _ =>
      let Htest := fresh in
      assert (Htest : test = true) by solve_mulw_guard;
      rewrite Htest at 1; clear Htest; cbn beta iota zeta
  end.
  lazymatch goal with
  | |- ST.Defs.bind ?body ?K = _ =>
    let Hbody := fresh in
    assert (Hbody : body =
      ST.Defs.bind (Sail.currentlyEnabled ST.Ext_M)
        (fun _ => ST.returnM (Some (ST.MULW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd)))));
    [ rewrite sail_slice_rs2, sail_slice_rs1, sail_slice_rd,
        encode_mulw_rs2, encode_mulw_rs1, encode_mulw_rd,
        !reg_decoding_id;
      cbn beta iota zeta;
      rewrite !bind_return;
      assert (Hx : Z.eqb Sail.xlen 64 = true) by (vm_compute; reflexivity);
      rewrite Hx;
      rewrite and_boolM_true;
      rewrite bind_or_boolM_enabled;
      reflexivity
    | rewrite Hbody at 1; clear Hbody ]
  end.
  lazymatch goal with
  | |- ST.Defs.bind
         (ST.Defs.bind (Sail.currentlyEnabled ST.Ext_M)
            (fun _ => ST.returnM (Some ?ins)))
         (fun w => match w with Some r => ?Ksome r | None => ?k2 end) = _ =>
      let k2n := fresh "k2" in
      let Hk2 := fresh "Hk2" in
      remember k2 as k2n eqn:Hk2;
      clear Hk2;
      refine (bind_or_effect_some ins Ksome k2n)
  end.
Qed.
Theorem sail_decode_mulw_run rs1 rs2 rd (s : ST.regstate)
    (Hmisa : @eq_vec 1 (Sail._get_Misa_M
      (ST.register_lookup (ST.R_bitvector_64 ST.misa) s)) ('b"1") = true) :
  exists tr,
    sail_run (with_registers reject_effects)
      (Sail.ext_decode (encode_mulw rs1 rs2 rd))
      s (ST.MULW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd)) s tr /\
    tr = [ST.Interface.IEvent (ST.Interface.RegRead (ST.R_bitvector_64 ST.misa) None)
            (ST.register_lookup (ST.R_bitvector_64 ST.misa) s)] /\
    decode32 (encode_mulw rs1 rs2 rd) = Some (I_MulDiv32 Md32MUL rd rs1 rs2).
Proof.
  exists [ST.Interface.IEvent (ST.Interface.RegRead (ST.R_bitvector_64 ST.misa) None)
            (ST.register_lookup (ST.R_bitvector_64 ST.misa) s)].
  split; [| split].
  - rewrite (sail_decode_mulw rs1 rs2 rd).
    apply (sail_run_bind (with_registers reject_effects)
      (Sail.currentlyEnabled ST.Ext_M)
      (fun _ => ST.returnM (ST.MULW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd)))
      s true s
      [ST.Interface.IEvent (ST.Interface.RegRead (ST.R_bitvector_64 ST.misa) None)
         (ST.register_lookup (ST.R_bitvector_64 ST.misa) s)]
      (ST.MULW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd)) s []).
    + apply currentlyEnabled_M_run. exact Hmisa.
    + constructor.
  - reflexivity.
  - apply vm_decode_mulw.
Qed.

Theorem sail_decode_mul m op rs1 rs2 rd :
  vm_mulop m = Some op ->
  Sail.ext_decode (encode_mul m rs1 rs2 rd) =
    ST.Defs.bind (Sail.currentlyEnabled ST.Ext_M)
      (fun _ => ST.returnM (ST.MUL (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, m))).
Proof.
  intros Hm.
  unfold Sail.ext_decode, Sail.encdec_backwards. cbn beta zeta.
  peel_false_guard ltac:(rewrite op_not_zicbop, !Bool.andb_false_r; reflexivity).
  rewrite skip_disabled_ntl at 1; step_none_tac.
  skip_pause_lp_guard.
  peel_false_guard ltac:(rewrite (sail_low7 32), encode_mul_opcode,
    reg_decoding_matches; vm_compute; reflexivity).
  repeat (peel_false_guard ltac:(solve_false_branch)).
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then _ else _) _ = _ =>
      let Htest := fresh in
      assert (Htest : test = true) by solve_mul_guard Hm;
      rewrite Htest at 1; clear Htest; cbn beta iota zeta
  end.
  lazymatch goal with
  | |- ST.Defs.bind ?body ?K = _ =>
    let Hbody := fresh in
    assert (Hbody : body =
      ST.Defs.bind (Sail.currentlyEnabled ST.Ext_M)
        (fun _ => ST.returnM (Some (ST.MUL (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, m)))));
    [ rewrite sail_slice_rs2, sail_slice_rs1, sail_slice_funct3, sail_slice_rd,
        encode_mul_rs2, encode_mul_rs1, encode_mul_funct3, encode_mul_rd,
        !reg_decoding_id, (sail_encdec_mul_op_backwards_valid m op Hm);
      cbn beta iota zeta;
      rewrite !bind_return;
      rewrite bind_or_boolM_enabled;
      reflexivity
    | rewrite Hbody at 1; clear Hbody ]
  end.
  lazymatch goal with
  | |- ST.Defs.bind
         (ST.Defs.bind (Sail.currentlyEnabled ST.Ext_M)
            (fun _ => ST.returnM (Some ?ins)))
         (fun w => match w with Some r => ?Ksome r | None => ?k2 end) = _ =>
      let k2n := fresh "k2" in
      let Hk2 := fresh "Hk2" in
      remember k2 as k2n eqn:Hk2;
      clear Hk2;
      refine (bind_or_effect_some ins Ksome k2n)
  end.
Qed.

Theorem sail_decode_mul_run m op rs1 rs2 rd (s : ST.regstate)
    (Hm : vm_mulop m = Some op)
    (Hmisa : @eq_vec 1 (Sail._get_Misa_M
      (ST.register_lookup (ST.R_bitvector_64 ST.misa) s)) ('b"1") = true) :
  exists tr,
    sail_run (with_registers reject_effects)
      (Sail.ext_decode (encode_mul m rs1 rs2 rd))
      s (ST.MUL (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, m)) s tr /\
    tr = [ST.Interface.IEvent (ST.Interface.RegRead (ST.R_bitvector_64 ST.misa) None)
            (ST.register_lookup (ST.R_bitvector_64 ST.misa) s)] /\
    decode32 (encode_mul m rs1 rs2 rd) = Some (I_MulDiv op rd rs1 rs2).
Proof.
  exists [ST.Interface.IEvent (ST.Interface.RegRead (ST.R_bitvector_64 ST.misa) None)
            (ST.register_lookup (ST.R_bitvector_64 ST.misa) s)].
  split; [| split].
  - rewrite (sail_decode_mul m op rs1 rs2 rd Hm).
    apply (sail_run_bind (with_registers reject_effects)
      (Sail.currentlyEnabled ST.Ext_M)
      (fun _ => ST.returnM
        (ST.MUL (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, m)))
      s true s
      [ST.Interface.IEvent (ST.Interface.RegRead (ST.R_bitvector_64 ST.misa) None)
         (ST.register_lookup (ST.R_bitvector_64 ST.misa) s)]
      (ST.MUL (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, m)) s []).
    + apply currentlyEnabled_M_run. exact Hmisa.
    + constructor.
  - reflexivity.
  - apply vm_decode_mul. exact Hm.
Qed.


(* Explicit RV64M instances of the generic MUL-family decode run. *)

Corollary sail_decode_mul_ss_run rs1 rs2 rd (s : ST.regstate)
    (Hmisa : @eq_vec 1 (Sail._get_Misa_M
      (ST.register_lookup (ST.R_bitvector_64 ST.misa) s)) ('b"1") = true) :
  exists tr,
    sail_run (with_registers reject_effects)
      (Sail.ext_decode (encode_mul
        {| ST.mul_op_result_part := ST.Low;
           ST.mul_op_signed_rs1 := ST.Signed;
           ST.mul_op_signed_rs2 := ST.Signed |} rs1 rs2 rd))
      s (ST.MUL (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd,
        {| ST.mul_op_result_part := ST.Low;
           ST.mul_op_signed_rs1 := ST.Signed;
           ST.mul_op_signed_rs2 := ST.Signed |})) s tr /\
    decode32 (encode_mul
      {| ST.mul_op_result_part := ST.Low;
         ST.mul_op_signed_rs1 := ST.Signed;
         ST.mul_op_signed_rs2 := ST.Signed |} rs1 rs2 rd) =
      Some (I_MulDiv MdMUL rd rs1 rs2).
Proof.
  destruct (sail_decode_mul_run
    {| ST.mul_op_result_part := ST.Low;
       ST.mul_op_signed_rs1 := ST.Signed;
       ST.mul_op_signed_rs2 := ST.Signed |} MdMUL rs1 rs2 rd s ltac:(reflexivity) Hmisa)
    as (tr & Hrun & Htr & Hdec).
  exists tr; split; [exact Hrun | exact Hdec].
Qed.

Corollary sail_decode_mulh_run rs1 rs2 rd (s : ST.regstate)
    (Hmisa : @eq_vec 1 (Sail._get_Misa_M
      (ST.register_lookup (ST.R_bitvector_64 ST.misa) s)) ('b"1") = true) :
  exists tr,
    sail_run (with_registers reject_effects)
      (Sail.ext_decode (encode_mul
        {| ST.mul_op_result_part := ST.High;
           ST.mul_op_signed_rs1 := ST.Signed;
           ST.mul_op_signed_rs2 := ST.Signed |} rs1 rs2 rd))
      s (ST.MUL (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd,
        {| ST.mul_op_result_part := ST.High;
           ST.mul_op_signed_rs1 := ST.Signed;
           ST.mul_op_signed_rs2 := ST.Signed |})) s tr /\
    decode32 (encode_mul
      {| ST.mul_op_result_part := ST.High;
         ST.mul_op_signed_rs1 := ST.Signed;
         ST.mul_op_signed_rs2 := ST.Signed |} rs1 rs2 rd) =
      Some (I_MulDiv MdMULH rd rs1 rs2).
Proof.
  destruct (sail_decode_mul_run
    {| ST.mul_op_result_part := ST.High;
       ST.mul_op_signed_rs1 := ST.Signed;
       ST.mul_op_signed_rs2 := ST.Signed |} MdMULH rs1 rs2 rd s ltac:(reflexivity) Hmisa)
    as (tr & Hrun & Htr & Hdec).
  exists tr; split; [exact Hrun | exact Hdec].
Qed.

Corollary sail_decode_mulhsu_run rs1 rs2 rd (s : ST.regstate)
    (Hmisa : @eq_vec 1 (Sail._get_Misa_M
      (ST.register_lookup (ST.R_bitvector_64 ST.misa) s)) ('b"1") = true) :
  exists tr,
    sail_run (with_registers reject_effects)
      (Sail.ext_decode (encode_mul
        {| ST.mul_op_result_part := ST.High;
           ST.mul_op_signed_rs1 := ST.Signed;
           ST.mul_op_signed_rs2 := ST.Unsigned |} rs1 rs2 rd))
      s (ST.MUL (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd,
        {| ST.mul_op_result_part := ST.High;
           ST.mul_op_signed_rs1 := ST.Signed;
           ST.mul_op_signed_rs2 := ST.Unsigned |})) s tr /\
    decode32 (encode_mul
      {| ST.mul_op_result_part := ST.High;
         ST.mul_op_signed_rs1 := ST.Signed;
         ST.mul_op_signed_rs2 := ST.Unsigned |} rs1 rs2 rd) =
      Some (I_MulDiv MdMULHSU rd rs1 rs2).
Proof.
  destruct (sail_decode_mul_run
    {| ST.mul_op_result_part := ST.High;
       ST.mul_op_signed_rs1 := ST.Signed;
       ST.mul_op_signed_rs2 := ST.Unsigned |} MdMULHSU rs1 rs2 rd s ltac:(reflexivity) Hmisa)
    as (tr & Hrun & Htr & Hdec).
  exists tr; split; [exact Hrun | exact Hdec].
Qed.

Corollary sail_decode_mulhu_run rs1 rs2 rd (s : ST.regstate)
    (Hmisa : @eq_vec 1 (Sail._get_Misa_M
      (ST.register_lookup (ST.R_bitvector_64 ST.misa) s)) ('b"1") = true) :
  exists tr,
    sail_run (with_registers reject_effects)
      (Sail.ext_decode (encode_mul
        {| ST.mul_op_result_part := ST.High;
           ST.mul_op_signed_rs1 := ST.Unsigned;
           ST.mul_op_signed_rs2 := ST.Unsigned |} rs1 rs2 rd))
      s (ST.MUL (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd,
        {| ST.mul_op_result_part := ST.High;
           ST.mul_op_signed_rs1 := ST.Unsigned;
           ST.mul_op_signed_rs2 := ST.Unsigned |})) s tr /\
    decode32 (encode_mul
      {| ST.mul_op_result_part := ST.High;
         ST.mul_op_signed_rs1 := ST.Unsigned;
         ST.mul_op_signed_rs2 := ST.Unsigned |} rs1 rs2 rd) =
      Some (I_MulDiv MdMULHU rd rs1 rs2).
Proof.
  destruct (sail_decode_mul_run
    {| ST.mul_op_result_part := ST.High;
       ST.mul_op_signed_rs1 := ST.Unsigned;
       ST.mul_op_signed_rs2 := ST.Unsigned |} MdMULHU rs1 rs2 rd s ltac:(reflexivity) Hmisa)
    as (tr & Hrun & Htr & Hdec).
  exists tr; split; [exact Hrun | exact Hdec].
Qed.
