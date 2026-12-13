From Stdlib Require Import ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps Bitfield ExecEquiv_Op.

Open Scope Z_scope.

(* RTYPEW uses opcode 0x3B.  ADDW/SLLW/SRLW use funct7=0; SUBW/SRAW use
   funct7=0x20.  SLLW has funct3=1, SRLW/SRAW use funct3=5. *)
Definition ropw_funct3 (op : ST.ropw) : bv 3 :=
  Z_to_bv 3 (match op with
  | ST.ADDW | ST.SUBW => 0
  | ST.SLLW => 1
  | ST.SRLW | ST.SRAW => 5
  end).

Definition ropw_funct7 (op : ST.ropw) : bv 7 :=
  Z_to_bv 7 (match op with ST.SUBW | ST.SRAW => 0x20 | _ => 0 end).

Definition encode_opw (op : ST.ropw) (rs1 rs2 rd : reg_id) : word32 :=
  bv_concat 32 (ropw_funct7 op)
    (bv_concat 25 rs2 (bv_concat 20 rs1 (bv_concat 15 (ropw_funct3 op)
      (bv_concat 12 rd (Z_to_bv 7 0x3B))))).

Local Ltac low_concat n m := rewrite (extract_concat_low n m) by lia.
Local Ltac high_concat n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma encode_opw_opcode op rs1 rs2 rd :
  bv_extract 0 7 (encode_opw op rs1 rs2 rd) = Z_to_bv 7 0x3B.
Proof.
  unfold encode_opw. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply extract_all.
Qed.

Lemma encode_opw_rd op rs1 rs2 rd :
  bv_extract 7 5 (encode_opw op rs1 rs2 rd) = rd.
Proof.
  unfold encode_opw. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. low_concat 3%N 12%N. high_concat 5%N 7%N.
Qed.

Lemma encode_opw_funct3 op rs1 rs2 rd :
  bv_extract 12 3 (encode_opw op rs1 rs2 rd) = ropw_funct3 op.
Proof.
  unfold encode_opw. low_concat 7%N 25%N. low_concat 5%N 20%N.
  low_concat 5%N 15%N. high_concat 3%N 12%N.
Qed.

Lemma encode_opw_rs1 op rs1 rs2 rd :
  bv_extract 15 5 (encode_opw op rs1 rs2 rd) = rs1.
Proof.
  unfold encode_opw. low_concat 7%N 25%N. low_concat 5%N 20%N.
  high_concat 5%N 15%N.
Qed.

Lemma encode_opw_rs2 op rs1 rs2 rd :
  bv_extract 20 5 (encode_opw op rs1 rs2 rd) = rs2.
Proof. unfold encode_opw. low_concat 7%N 25%N. high_concat 5%N 20%N. Qed.

Lemma encode_opw_funct7 op rs1 rs2 rd :
  bv_extract 25 7 (encode_opw op rs1 rs2 rd) = ropw_funct7 op.
Proof. unfold encode_opw. high_concat 7%N 25%N. Qed.

Theorem vm_decode_opw op rs1 rs2 rd :
  decode32 (encode_opw op rs1 rs2 rd) = Some (I_Op32 (vm_ropw op) rd rs1 rs2).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_opw_opcode.
  change (bv_unsigned (Z_to_bv 7 0x3B)) with 0x3B.
  cbn iota.
  rewrite encode_opw_funct7, encode_opw_funct3, encode_opw_rd,
    encode_opw_rs1, encode_opw_rs2.
  destruct op; reflexivity.
Qed.

Local Lemma reg_encoding_id (r : reg_id) :
  Sail.encdec_reg_forwards (ST.Regidx r) = r.
Proof.
  change (bv_zero_extend 5 r = r).
  apply bv_eq. now rewrite bv_zero_extend_unsigned by lia.
Qed.

Theorem sail_encode_opw op rs1 rs2 rd :
  Sail.encdec_forwards
    (ST.RTYPEW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, op)) =
  ST.returnM (encode_opw op rs1 rs2 rd).
Proof.
  destruct op; unfold Sail.encdec_forwards; cbn iota;
    rewrite !reg_encoding_id; reflexivity.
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

Local Lemma opw_not_zicbop op rs1 rs2 rd :
  @eq_vec 15 (@subrange_vec_dec 32 (encode_opw op rs1 rs2 rd) 14 0)
    (Z_to_bv 15 0x6013) = false.
Proof.
  apply eq_vec_false_iff. rewrite (sail_low15 32).
  unfold encode_opw. low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N.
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

Local Lemma step_none {A B} (k1 : A -> ST.M B) (k2 : ST.M B) :
  ST.Defs.bind (ST.returnM (@None A)) (fun merge_var =>
    match merge_var with None => k2 | Some v => k1 v end) = k2.
Proof. reflexivity. Qed.

Local Lemma step_none' {A B} (k1 : A -> ST.M B) (k2 : ST.M B) :
  ST.Defs.bind (ST.returnM (@None A)) (fun merge_var =>
    match merge_var with Some v => k1 v | None => k2 end) = k2.
Proof. reflexivity. Qed.

(* Collapse the disabled PAUSE and Zicfilp arms together in one rewrite.
   Rewriting the whole continuation is far too slow on the generated
   decoder. *)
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

Local Lemma if_false {A} (t e : A) :
  (if false then t else e) = e.
Proof. reflexivity. Qed.

Local Ltac step_none_tac :=
  lazymatch goal with
  | |- ST.Defs.bind _ (fun _ => match _ with Some _ => _ | None => ?k2 end) = _ =>
    transitivity k2; [reflexivity |]
  end.

Local Ltac step_false_if_tac :=
  lazymatch goal with
  | |- ST.Defs.bind (ST.returnM false) (fun _ => if _ then _ else ?k2) = _ =>
    transitivity k2; [reflexivity |]
  end.

Local Lemma peel_false_step {A B} (test : bool) (X : ST.M (option A))
    (k1 : A -> ST.M B) (k2 : ST.M B) :
  test = false ->
  ST.Defs.bind (if test then X else ST.returnM None)
    (fun merge_var => match merge_var with Some v => k1 v | None => k2 end) = k2.
Proof. intros ->. reflexivity. Qed.

Local Ltac peel_false_guard solve_guard :=
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then _ else _)
        (fun _ => match _ with Some _ => _ | None => ?k2 end) = _ =>
    let Htest := fresh in
    assert (Htest : test = false) by solve_guard;
    refine (eq_trans (peel_false_step test _ _ k2 Htest) _);
    clear Htest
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

Local Ltac simplify_opcode :=
  rewrite (sail_low7 32), encode_opw_opcode;
  (* Target the concrete opcode comparison specifically.  A generic
     [context] pattern can otherwise pick the operation-dependent funct7
     comparison first, and [vm_compute] on that stuck slice is extremely
     expensive. *)
  match goal with
  | |- context [@eq_vec ?width (Z_to_bv 7 0x3B) ?literal] =>
    let n := eval compute in width in constr_eq n 7%Z;
    let flag := eval vm_compute in (@eq_vec width (Z_to_bv 7 0x3B) literal) in
    let H := fresh in
    assert (H : @eq_vec width (Z_to_bv 7 0x3B) literal = flag)
      by (vm_compute; reflexivity);
    rewrite H; try rewrite !Bool.andb_false_r
  end.

Local Ltac solve_rtypew_guard :=
  rewrite (sail_low7 32), encode_opw_opcode,
    sail_slice_funct3, sail_slice_funct7, encode_opw_funct3, encode_opw_funct7,
    !reg_decoding_matches; vm_compute; reflexivity.

Local Lemma select_true_step {A B} (test : bool) (body : ST.M (option A))
    (k : option A -> ST.M B) (ins : A) (answer : ST.M B) :
  test = true ->
  body = ST.returnM (Some ins) ->
  k (Some ins) = answer ->
  ST.Defs.bind (if test then body else ST.returnM None) k = answer.
Proof. intros -> -> <-. reflexivity. Qed.

Local Ltac select_rtypew_arm op wanted :=
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then _ else _) _ = _ =>
    let Htest := fresh in
    let Heq := fresh in
    assert (Htest : test = ST.ropw_beq op wanted)
      by (destruct op; solve_rtypew_guard);
    destruct (ST.ropw_beq op wanted) eqn:Heq;
    [ apply ST.ropw_beq_iff in Heq; subst op;
      lazymatch goal with
      | |- ST.Defs.bind (if ?guard then ?body else _) ?k = ST.returnM ?ins =>
        refine (select_true_step guard body k ins _ Htest _ eq_refl);
        rewrite sail_slice_rs2, sail_slice_rs1, sail_slice_rd,
          encode_opw_rs2, encode_opw_rs1, encode_opw_rd, !reg_decoding_id;
        reflexivity
      end
    | peel_false_guard ltac:(exact Htest); clear Htest ]
  end.

Theorem sail_decode_opw op rs1 rs2 rd :
  Sail.ext_decode (encode_opw op rs1 rs2 rd) =
    ST.returnM (ST.RTYPEW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, op)).
Proof.
  unfold Sail.ext_decode, Sail.encdec_backwards. cbn beta zeta.
  peel_false_guard ltac:(rewrite opw_not_zicbop, !Bool.andb_false_r; reflexivity).
  rewrite skip_disabled_ntl at 1; step_none_tac.
  skip_pause_lp_guard.
  peel_false_guard ltac:(rewrite (sail_low7 32), encode_opw_opcode,
    reg_decoding_matches; vm_compute; reflexivity).
  repeat (peel_false_guard ltac:(simplify_opcode; reflexivity)).
  select_rtypew_arm op ST.ADDW.
  select_rtypew_arm op ST.SUBW.
  select_rtypew_arm op ST.SLLW.
  select_rtypew_arm op ST.SRLW.
  select_rtypew_arm op ST.SRAW.
  (* All five decoders reject the word only if [op] is none of the five
     constructors, which is impossible.  [exfalso] drops the large decoder
     continuation before destructing [op]. *)
  exfalso. destruct op; cbn in *; congruence.
Qed.
