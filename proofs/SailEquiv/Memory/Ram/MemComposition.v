From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn SailMacro
  SeqMacro StoreBuffer RamDrain RamChunks BareFetch BareMemMacro RamReadAdapter
  RamWriteAdapter XRegBridge PCBridge ClockBridge Bitfield SailWordOps SailByteAssembly
  SailPlainRamRead SailBareTranslate SailCheckedRamRead TryStepSuccess ActiveOpImm.
From RocqVMProofs.SailEquiv Require SailPostlude SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Part 1: Combined RAM Read + Write Effect Handler                          *)
(* ========================================================================= *)

Definition mem_ram_fallback base size : effect_handler_on (ST.regstate * RamState) :=
  with_plain_ram_writes base size (with_plain_ram_reads base size reject_effects).

Definition registers_and_ram base size : effect_handler_on (ST.regstate * RamState) :=
  with_registers_and_bus (mem_ram_fallback base size).

Lemma register_run_embeds_into_ram base size ram A (m : ST.M A) s v s' tr :
  sail_run (with_registers reject_effects) m s v s' tr ->
  sail_run (registers_and_ram base size) m (s, ram) v (s', ram) tr.
Proof.
  apply (sail_run_embed _ _ (fun sr => (sr, ram))).
  intros U oc p a p' H. destruct oc; cbn [with_registers reject_effects] in H;
    try discriminate; inversion H; reflexivity.
Qed.

Lemma ram_reads_embeds_into_ram base size A (m : ST.M A) sr v sr' tr :
  sail_run (registers_and_ram_reads base size) m sr v sr' tr ->
  sail_run (registers_and_ram base size) m sr v sr' tr.
Proof.
  apply (sail_run_embed _ _ (fun x => x)).
  intros U oc [s ram] a [s1 ram1] H.
  destruct oc; cbn [registers_and_ram_reads registers_and_ram mem_ram_fallback
    with_plain_ram_reads with_plain_ram_writes with_registers_and_bus reject_effects] in H |- *;
    try discriminate; exact H.
Qed.

Local Lemma plain_ram_reads_preserves_ram base size T (oc : SailOutcome T) sr v sr' :
  with_plain_ram_reads base size reject_effects T oc sr = Some (v, sr') ->
  snd sr' = snd sr.
Proof.
  destruct sr as [s ram]. destruct oc; cbn [with_plain_ram_reads reject_effects];
    intro H; try discriminate.
  destruct (plain_ram_read_access base size mr) as [[[pa w] k]|];
    inversion H; reflexivity.
Qed.

Lemma registers_and_ram_writes_sound base size A (m : ST.M A) s ram v s' ram' tr :
  (base + size < bv_modulus 64)%Z ->
  sail_run (registers_and_ram base size) m (s, ram) v (s', ram') tr ->
  ram' = fold_left apply_ram_write (ram_writes base size tr) ram /\
  bus_txns_step (ram_bus_step base size) (map write_txn (ram_writes base size tr)) ram ram' /\
  bus_txns_step (ram_bus_step base size) (flat_map write_drain_txns (ram_writes base size tr)) ram ram'.
Proof.
  intros Hlimit Hrun.
  assert (Hwr : sail_run (with_plain_ram_writes base size
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects)))
      m (s, ram) v (s', ram') tr).
  { apply (sail_run_embed (registers_and_ram base size) _ (fun x => x)); [|exact Hrun].
    intros U oc [s0 r0] a [s1 r1] H.
    destruct oc; cbn [registers_and_ram mem_ram_fallback with_registers_and_bus
      with_plain_ram_writes with_plain_ram_reads reject_effects] in H |- *;
      try discriminate; exact H. }
  assert (Hro : forall T oc sr0 a sr1,
    with_registers_and_bus (with_plain_ram_reads base size reject_effects) T oc sr0 = Some (a, sr1) ->
    snd sr1 = snd sr0).
  { intros T oc [s0 r0] a [s1 r1] H.
    destruct oc; cbn [with_registers_and_bus with_plain_ram_reads reject_effects] in H;
      try discriminate; try (inversion H; reflexivity).
    destruct (plain_ram_read_access base size mr) as [[[pa w] k]|];
      inversion H; reflexivity. }
  pose proof (sail_run_ram_writes base size
    (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    Hro m (s, ram) v (s', ram') tr Hwr) as Hfold.
  pose proof (sail_ram_writes_refine_to_byte_drains base size
    (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    Hro m (s, ram) v (s', ram') tr Hlimit Hwr) as [Hwide Hdrain].
  exact (conj Hfold (conj Hwide Hdrain)).
Qed.

(* ========================================================================= *)
(* Part 2: Encoding and Decode Equivalence for LOAD and STORE                *)
(* ========================================================================= *)

Definition mem_width_bits (w : AccessWidth) : bv 2 :=
  Z_to_bv 2 (match w with W1 => 0 | W2 => 1 | W4 => 2 | W8 => 3 end).

Definition encode_load (w : AccessWidth) (signed : bool) (imm : bv 12) (rs rd : reg_id) : word32 :=
  let f3 : bv 3 := bv_concat 3 (Z_to_bv 1 (if negb signed then 1 else 0)) (mem_width_bits w) in
  bv_concat 32 imm (bv_concat 20 rs (bv_concat 15 f3 (bv_concat 12 rd (Z_to_bv 7 0x03)))).

Definition encode_store (w : AccessWidth) (imm : bv 12) (rs1 rs2 : reg_id) : word32 :=
  let imm_hi : bv 7 := bv_extract 5 7 imm in
  let imm_lo : bv 5 := bv_extract 0 5 imm in
  let f3 : bv 3 := bv_concat 3 (Z_to_bv 1 0) (mem_width_bits w) in
  bv_concat 32 imm_hi (bv_concat 25 rs2 (bv_concat 20 rs1 (bv_concat 15 f3
    (bv_concat 12 imm_lo (Z_to_bv 7 0x23))))).

Local Ltac low_concat n m := rewrite (extract_concat_low n m) by lia.
Local Ltac high_concat n m := rewrite (extract_concat_high n m); rewrite extract_all.

Local Lemma bv_extract_extract a b c d n (v : bv n) :
  (a + b <= d)%N ->
  bv_extract a b (bv_extract c d v) = bv_extract (c + a) b v.
Proof.
  intro Hab. apply bv_eq. rewrite !bv_extract_unsigned.
  unfold bv_wrap, bv_modulus. apply Z.bits_inj. intro k.
  destruct (Z_lt_ge_dec k 0) as [Hk|Hk]; [now rewrite !Z.testbit_neg_r|].
  destruct (Z_lt_ge_dec k (Z.of_N b)) as [Hkb|Hkb];
    [|rewrite !Z.mod_pow2_bits_high by lia; reflexivity].
  rewrite !Z.mod_pow2_bits_low by lia.
  rewrite !Z.shiftr_spec by lia.
  rewrite Z.mod_pow2_bits_low by lia.
  rewrite Z.shiftr_spec by lia.
  f_equal. lia.
Qed.

Lemma encode_load_opcode w signed imm rs rd :
  bv_extract 0 7 (encode_load w signed imm rs rd) = Z_to_bv 7 0x03.
Proof.
  unfold encode_load.
  low_concat 12%N 20%N. low_concat 5%N 15%N. low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply extract_all.
Qed.

Lemma encode_load_rd w signed imm rs rd :
  bv_extract 7 5 (encode_load w signed imm rs rd) = rd.
Proof.
  unfold encode_load. low_concat 12%N 20%N. low_concat 5%N 15%N. low_concat 3%N 12%N.
  high_concat 5%N 7%N. reflexivity.
Qed.

Lemma encode_load_funct3 w signed imm rs rd :
  bv_extract 12 3 (encode_load w signed imm rs rd) =
    bv_concat 3 (Z_to_bv 1 (if negb signed then 1 else 0)) (mem_width_bits w).
Proof.
  unfold encode_load. low_concat 12%N 20%N. low_concat 5%N 15%N.
  high_concat 3%N 12%N. reflexivity.
Qed.

Lemma encode_load_width_bits w signed imm rs rd :
  bv_extract 12 2 (encode_load w signed imm rs rd) = mem_width_bits w.
Proof.
  unfold encode_load.
  replace (bv_extract 12 2 _) with (bv_extract 0 2 (bv_extract 12 3 (encode_load w signed imm rs rd)))
    by (rewrite bv_extract_extract by lia; reflexivity).
  rewrite encode_load_funct3. low_concat 1%N 2%N. apply extract_all.
Qed.

Lemma encode_load_unsigned_bit w signed imm rs rd :
  bv_extract 14 1 (encode_load w signed imm rs rd) = Z_to_bv 1 (if negb signed then 1 else 0).
Proof.
  replace (bv_extract 14 1 (encode_load w signed imm rs rd))
    with (bv_extract 2 1 (bv_extract 12 3 (encode_load w signed imm rs rd)))
    by (rewrite bv_extract_extract by lia; reflexivity).
  rewrite encode_load_funct3. high_concat 1%N 2%N. reflexivity.
Qed.

Lemma encode_load_rs w signed imm rs rd :
  bv_extract 15 5 (encode_load w signed imm rs rd) = rs.
Proof. unfold encode_load. low_concat 12%N 20%N. high_concat 5%N 15%N. reflexivity. Qed.

Lemma encode_load_imm w signed imm rs rd :
  bv_extract 20 12 (encode_load w signed imm rs rd) = imm.
Proof. unfold encode_load. high_concat 12%N 20%N. reflexivity. Qed.

Lemma encode_store_opcode w imm rs1 rs2 :
  bv_extract 0 7 (encode_store w imm rs1 rs2) = Z_to_bv 7 0x23.
Proof.
  unfold encode_store.
  low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N. low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply extract_all.
Qed.

Lemma encode_store_imm_lo w imm rs1 rs2 :
  bv_extract 7 5 (encode_store w imm rs1 rs2) = bv_extract 0 5 imm.
Proof.
  unfold encode_store.
  low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N. low_concat 3%N 12%N.
  high_concat 5%N 7%N. reflexivity.
Qed.

Lemma encode_store_funct3 w imm rs1 rs2 :
  bv_extract 12 3 (encode_store w imm rs1 rs2) = bv_concat 3 (Z_to_bv 1 0) (mem_width_bits w).
Proof.
  unfold encode_store.
  low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N.
  high_concat 3%N 12%N. reflexivity.
Qed.

Lemma encode_store_width_bits w imm rs1 rs2 :
  bv_extract 12 2 (encode_store w imm rs1 rs2) = mem_width_bits w.
Proof.
  replace (bv_extract 12 2 (encode_store w imm rs1 rs2))
    with (bv_extract 0 2 (bv_extract 12 3 (encode_store w imm rs1 rs2)))
    by (rewrite bv_extract_extract by lia; reflexivity).
  rewrite encode_store_funct3. low_concat 1%N 2%N. apply extract_all.
Qed.

Lemma encode_store_bit14 w imm rs1 rs2 :
  bv_extract 14 1 (encode_store w imm rs1 rs2) = Z_to_bv 1 0.
Proof.
  replace (bv_extract 14 1 (encode_store w imm rs1 rs2))
    with (bv_extract 2 1 (bv_extract 12 3 (encode_store w imm rs1 rs2)))
    by (rewrite bv_extract_extract by lia; reflexivity).
  rewrite encode_store_funct3. high_concat 1%N 2%N. reflexivity.
Qed.

Lemma encode_store_rs1 w imm rs1 rs2 :
  bv_extract 15 5 (encode_store w imm rs1 rs2) = rs1.
Proof.
  unfold encode_store. low_concat 7%N 25%N. low_concat 5%N 20%N.
  high_concat 5%N 15%N. reflexivity.
Qed.

Lemma encode_store_rs2 w imm rs1 rs2 :
  bv_extract 20 5 (encode_store w imm rs1 rs2) = rs2.
Proof.
  unfold encode_store. low_concat 7%N 25%N. high_concat 5%N 20%N. reflexivity.
Qed.

Lemma encode_store_imm_hi w imm rs1 rs2 :
  bv_extract 25 7 (encode_store w imm rs1 rs2) = bv_extract 5 7 imm.
Proof. unfold encode_store. high_concat 7%N 25%N. reflexivity. Qed.

Theorem vm_decode_load w signed imm rs rd :
  (w = W8 -> signed = true) ->
  decode32 (encode_load w signed imm rs rd) = Some (I_Load w signed rd rs (sext64 imm)).
Proof.
  intro Hw. unfold decode32. cbn beta zeta. rewrite encode_load_opcode.
  change (bv_unsigned (Z_to_bv 7 0x03)) with 0x03. cbn iota.
  unfold imm_I. rewrite encode_load_funct3, encode_load_rd, encode_load_rs, encode_load_imm.
  destruct w, signed; try reflexivity.
  specialize (Hw eq_refl). discriminate Hw.
Qed.

Theorem vm_decode_store w imm rs1 rs2 :
  decode32 (encode_store w imm rs1 rs2) = Some (I_Store w rs1 rs2 (sext64 imm)).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_store_opcode.
  change (bv_unsigned (Z_to_bv 7 0x23)) with 0x23. cbn iota.
  unfold imm_S.
  rewrite encode_store_imm_hi, encode_store_imm_lo, encode_store_funct3,
    encode_store_rs1, encode_store_rs2.
  replace (bv_concat 12 (bv_extract 5 7 imm) (bv_extract 0 5 imm)) with imm.
  2: { pose proof (extract_join 7 5 0 12 imm) as Hj.
       rewrite extract_all in Hj.
       change (0 + 5)%N with 5%N in Hj; change (7 + 5)%N with 12%N in Hj.
       now rewrite <- Hj. }
  destruct w; reflexivity.
Qed.

Local Lemma ram_word32_not_compressed ram pc :
  bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3 ->
  is_compressed (ram_half ram pc) = false.
Proof.
  intro Hlo. unfold is_compressed.
  apply negb_false_iff, bool_decide_eq_true.
  unfold ram_word32 in Hlo.
  change 32%N with (16 + 16)%N in Hlo.
  rewrite (extract_concat_low 16%N 16%N) in Hlo by lia.
  rewrite Hlo. reflexivity.
Qed.

Lemma ram_load_not_compressed ram pc w signed imm rs rd :
  ram_word32 ram pc = encode_load w signed imm rs rd ->
  is_compressed (ram_half ram pc) = false.
Proof.
  intro Hw. apply ram_word32_not_compressed. rewrite Hw.
  pose proof (encode_load_opcode w signed imm rs rd) as Hop.
  apply (f_equal (bv_extract 0 2)) in Hop.
  rewrite bv_extract_extract in Hop by lia.
  change (0 + 0)%N with 0%N in Hop.
  rewrite Hop. apply bv_eq. reflexivity.
Qed.

Lemma ram_store_not_compressed ram pc w imm rs1 rs2 :
  ram_word32 ram pc = encode_store w imm rs1 rs2 ->
  is_compressed (ram_half ram pc) = false.
Proof.
  intro Hw. apply ram_word32_not_compressed. rewrite Hw.
  pose proof (encode_store_opcode w imm rs1 rs2) as Hop.
  apply (f_equal (bv_extract 0 2)) in Hop.
  rewrite bv_extract_extract in Hop by lia.
  change (0 + 0)%N with 0%N in Hop.
  rewrite Hop. apply bv_eq. reflexivity.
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

Local Lemma bind_return_defs {A B} (a : A) (k : A -> ST.M B) :
  Defs.bind (Defs.returnm (E := ST.exception) a) k = k a.
Proof. reflexivity. Qed.

Local Lemma mr_lift_return_defs {A R} (x : A) :
  Defs.liftR (R := R) (ST.returnM x) = Defs.returnR R x.
Proof. reflexivity. Qed.

Local Lemma mr_bind_return_defs {A B R} (a : A)
    (k : A -> Defs.monadR R ST.exception B) :
  Defs.bind (Defs.returnR R a) k = k a.
Proof. reflexivity. Qed.

Local Lemma mr_seq_return_defs {B R} (k : Defs.monadR R ST.exception B) :
  Defs.bind0 (Defs.returnR R tt) k = k.
Proof. reflexivity. Qed.

Local Lemma mr_bind_returnm_defs {A B R} (a : A)
    (k : A -> Defs.monadR R ST.exception B) :
  Defs.bind (Defs.returnm (E := (R + ST.exception)%type) a) k = k a.
Proof. reflexivity. Qed.

Local Lemma and_boolM_false (m : ST.M bool) :
  ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false.
Proof. reflexivity. Qed.

Arguments encode_load : simpl never.
Arguments encode_store : simpl never.

Local Lemma peel_bool_bind_false {A B} (t e : ST.M A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM false) (fun b : bool => ST.Defs.bind (if b then t else e) k) =
  ST.Defs.bind e k.
Proof. reflexivity. Qed.

Local Lemma peel_bool_bind_false2 {A B} (t e : ST.M A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.Defs.bind (ST.returnM false) (fun b : bool => if b then t else e)) k =
  ST.Defs.bind e k.
Proof. reflexivity. Qed.

Local Lemma peel_bind_none {A B} (s : A -> ST.M B) (rest : ST.M B) :
  ST.Defs.bind (ST.returnM None)
    (fun w => match w with Some r => s r | None => rest end) = rest.
Proof. reflexivity. Qed.

Local Lemma peel_encdec_none {A B} (test : bool) (t e : ST.M (option A))
    (s : A -> ST.M B) (rest : ST.M B) :
  test = false ->
  e = ST.returnM None ->
  ST.Defs.bind (if test then t else e)
    (fun w => match w with Some r => s r | None => rest end) = rest.
Proof. intros -> ->. reflexivity. Qed.

Local Lemma peel_encdec_some {A B} (test : bool) (t e : ST.M (option A))
    (k : option A -> ST.M B) :
  test = true ->
  ST.Defs.bind (if test then t else e) k = ST.Defs.bind t k.
Proof. intros ->. reflexivity. Qed.

Local Ltac peel_false solve_guard :=
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?t else ?e)
      (fun w => match w with Some r => @?s r | None => ?rest end) = ?rhs =>
    let Htest := fresh in
    assert (Htest : test = false) by solve_guard;
    etransitivity; [exact (peel_encdec_none test t e s rest Htest eq_refl) | clear Htest]
  end.

Local Ltac peel_true solve_guard :=
  lazymatch goal with
  | |- ST.Defs.bind (if ?test then ?t else ?e) ?k = ?rhs =>
    let Htest := fresh in
    assert (Htest : test = true) by solve_guard;
    etransitivity; [exact (peel_encdec_some test t e k Htest) | clear Htest]
  end.

Local Lemma low15_not_zicbop (word : word32) :
  bv_extract 0 7 word <> Z_to_bv 7 0x13 ->
  @eq_vec 15 (@subrange_vec_dec 32 word 14 0) (Z_to_bv 15 0x6013) = false.
Proof.
  intro Hne. apply eq_vec_false_iff. rewrite (sail_low15 32).
  intro He. apply (f_equal (bv_extract 0 7)) in He.
  rewrite bv_extract_extract in He by lia.
  apply Hne. etransitivity; [exact He | apply bv_eq; reflexivity].
Qed.

Local Ltac simplify_mem_opcode low7 :=
  rewrite (sail_low7 32), low7;
  lazymatch goal with
  | |- context [@eq_vec ?w (Z_to_bv 7 ?op) ?literal] =>
    let flag := eval vm_compute in (@eq_vec w (Z_to_bv 7 op) literal) in
    let H := fresh in
    assert (H : @eq_vec w (Z_to_bv 7 op) literal = flag) by (vm_compute; reflexivity);
    rewrite H; try rewrite !Bool.andb_false_r
  end.

Local Lemma sail_slice_load_width (word : word32) :
  @subrange_vec_dec 32 word 13 12 = bv_extract 12 2 word.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx. rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Local Lemma sail_slice_load_unsigned (word : word32) :
  @subrange_vec_dec 32 word 14 14 = bv_extract 14 1 word.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx. rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Local Lemma sail_slice_imm_I (word : word32) :
  @subrange_vec_dec 32 word 31 20 = bv_extract 20 12 word.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx. rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Local Lemma sail_slice_imm_S_hi (word : word32) :
  @subrange_vec_dec 32 word 31 25 = bv_extract 25 7 word.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx. rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Local Lemma width_enc_backwards_matches_ok w :
  Sail.width_enc_backwards_matches (mem_width_bits w) = true.
Proof. destruct w; vm_compute; reflexivity. Qed.

Local Lemma width_enc_backwards_ok w :
  Sail.width_enc_backwards (mem_width_bits w) = width_bytes_Z w.
Proof. destruct w; vm_compute; reflexivity. Qed.

Local Lemma bool_bit_backwards_matches_ok (b : bool) :
  Sail.bool_bit_backwards_matches (Z_to_bv 1%N (if b then 1 else 0)) = true.
Proof. destruct b; vm_compute; reflexivity. Qed.

Local Lemma bool_bit_backwards_ok (b : bool) :
  Sail.bool_bit_backwards (Z_to_bv 1%N (if b then 1 else 0)) = b.
Proof. destruct b; vm_compute; reflexivity. Qed.

Local Lemma load_not_zicbop w signed imm rs rd :
  @eq_vec 15 (@subrange_vec_dec 32 (encode_load w signed imm rs rd) 14 0)
    (Z_to_bv 15 0x6013) = false.
Proof.
  apply low15_not_zicbop. rewrite encode_load_opcode.
  intro H. apply (f_equal bv_unsigned) in H. discriminate H.
Qed.

Local Lemma store_not_zicbop w imm rs1 rs2 :
  @eq_vec 15 (@subrange_vec_dec 32 (encode_store w imm rs1 rs2) 14 0)
    (Z_to_bv 15 0x6013) = false.
Proof.
  apply low15_not_zicbop. rewrite encode_store_opcode.
  intro H. apply (f_equal bv_unsigned) in H. discriminate H.
Qed.

Theorem sail_decode_load w signed imm rs rd :
  (w = W8 -> signed = true) ->
  Sail.ext_decode (encode_load w signed imm rs rd) =
    ST.returnM (ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, negb signed, width_bytes_Z w)).
Proof.
  intro Hw. unfold Sail.ext_decode, Sail.encdec_backwards. cbv zeta.
  peel_false ltac:(rewrite load_not_zicbop, !Bool.andb_false_r; reflexivity).
  rewrite skip_disabled_ntl at 1. rewrite peel_bind_none at 1.
  rewrite pause_disabled at 1. rewrite and_boolM_false at 1. rewrite peel_bool_bind_false at 1.
  rewrite lp_disabled at 1. rewrite and_boolM_false at 1. rewrite peel_bool_bind_false2 at 1.
  peel_false ltac:(rewrite (sail_low7 32), encode_load_opcode,
    reg_decoding_matches; vm_compute; reflexivity).
  do 17 (peel_false ltac:(simplify_mem_opcode encode_load_opcode; reflexivity)).
  peel_true ltac:(
    rewrite (sail_low7 32), encode_load_opcode,
      sail_slice_load_width, encode_load_width_bits,
      sail_slice_load_unsigned, encode_load_unsigned_bit,
      reg_decoding_matches, width_enc_backwards_matches_ok, bool_bit_backwards_matches_ok;
    vm_compute; reflexivity).
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = ST.returnM ?ins =>
    let H := fresh in
    assert (H : body = ST.returnM (Some ins)) by
      (rewrite sail_slice_imm_I, encode_load_imm,
         sail_slice_rs1, encode_load_rs,
         sail_slice_rd, encode_load_rd,
         sail_slice_load_width, encode_load_width_bits,
         sail_slice_load_unsigned, encode_load_unsigned_bit,
         !reg_decoding_id, width_enc_backwards_ok, bool_bit_backwards_ok;
       destruct w, signed; try reflexivity; exfalso; specialize (Hw eq_refl); discriminate Hw);
    rewrite H at 1; reflexivity
  end.
Qed.

Theorem sail_decode_store w imm rs1 rs2 :
  Sail.ext_decode (encode_store w imm rs1 rs2) =
    ST.returnM (ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w)).
Proof.
  unfold Sail.ext_decode, Sail.encdec_backwards. cbv zeta.
  peel_false ltac:(rewrite store_not_zicbop, !Bool.andb_false_r; reflexivity).
  rewrite skip_disabled_ntl at 1. rewrite peel_bind_none at 1.
  rewrite pause_disabled at 1. rewrite and_boolM_false at 1. rewrite peel_bool_bind_false at 1.
  rewrite lp_disabled at 1. rewrite and_boolM_false at 1. rewrite peel_bool_bind_false2 at 1.
  peel_false ltac:(rewrite (sail_low7 32), encode_store_opcode,
    reg_decoding_matches; vm_compute; reflexivity).
  do 18 (peel_false ltac:(simplify_mem_opcode encode_store_opcode; reflexivity)).
  peel_true ltac:(
    rewrite (sail_low7 32), encode_store_opcode,
      sail_slice_load_width, encode_store_width_bits,
      sail_slice_load_unsigned, encode_store_bit14,
      reg_decoding_matches, width_enc_backwards_matches_ok;
    vm_compute; reflexivity).
  lazymatch goal with
  | |- ST.Defs.bind ?body _ = ST.returnM ?ins =>
    let H := fresh in
    assert (H : body = ST.returnM (Some ins)) by
      (rewrite sail_slice_imm_S_hi, encode_store_imm_hi,
         sail_slice_rd, encode_store_imm_lo,
         sail_slice_rs2, encode_store_rs2,
         sail_slice_rs1, encode_store_rs1,
         sail_slice_load_width, encode_store_width_bits,
         !reg_decoding_id, width_enc_backwards_ok;
       change (@concat_vec 7 5 (bv_extract 5 7 imm) (bv_extract 0 5 imm))
         with (bv_concat 12 (bv_extract 5 7 imm) (bv_extract 0 5 imm));
       replace (bv_concat 12 (bv_extract 5 7 imm) (bv_extract 0 5 imm)) with imm
         by (pose proof (extract_join 7 5 0 12 imm) as Hj;
             rewrite extract_all in Hj;
             change (0 + 5)%N with 5%N in Hj; change (7 + 5)%N with 12%N in Hj;
             now rewrite <- Hj);
       destruct w; reflexivity);
    rewrite H at 1; reflexivity
  end.
Qed.

(* ========================================================================= *)
(* Part 3: Bare Aligned Machine Translation, mem_read, and mem_write         *)
(* ========================================================================= *)

Local Lemma split_chunks_unfold fuel va rem :
  split_chunks_aux (S fuel) va (S rem) =
  let w := max_aligned_width (bv_unsigned va) (S rem) in
  let n := width_bytes w in
  (va, w) :: split_chunks_aux fuel (bv_add_Z va (Z.of_nat n)) (S rem - n)%nat.
Proof. reflexivity. Qed.

Lemma split_access_chunks_aligned va w :
  Z.rem (bv_unsigned va) (width_bytes_Z w) = 0 ->
  split_access_chunks va w = [(va, w)].
Proof.
  intro Hrem.
  pose proof (bv_unsigned_in_range 64 va) as Hva.
  assert (Hmod : bv_unsigned va `mod` width_bytes_Z w = 0).
  { pose proof (Z.quot_rem' (bv_unsigned va) (width_bytes_Z w)) as Hqr.
    rewrite Hrem, Z.add_0_r in Hqr.
    rewrite Hqr, Z.mul_comm, Z_mod_mult. reflexivity. }
  assert (Hmax : max_aligned_width (bv_unsigned va) (width_bytes w) = w).
  { destruct w; unfold max_aligned_width; cbn [width_bytes Nat.leb andb];
      try (replace (bv_unsigned va mod 2) with 0 by (symmetry; exact Hmod));
      try (replace (bv_unsigned va mod 4) with 0 by (symmetry; exact Hmod));
      try (replace (bv_unsigned va mod 8) with 0 by (symmetry; exact Hmod));
      reflexivity. }
  unfold split_access_chunks.
  destruct w; cbn [width_bytes] in *;
    rewrite split_chunks_unfold, Hmax; reflexivity.
Qed.

Local Lemma uint_bv_unsigned64 (w : mword 64) :
  @Operators_mwords.uint 64 w = @bv_unsigned 64%N w.
Proof.
  unfold Operators_mwords.uint, MachineWord.MachineWord.word_to_N.
  cbn. apply Z2N.id, bv_unsigned_in_range.
Qed.

Local Lemma add_addr_zero (pa : paddr) : @add_vec_int 64 pa 0 = pa.
Proof.
  change (bv_add pa (Z_to_bv 64 0) = pa).
  apply bv_eq. rewrite bv_add_unsigned.
  change (bv_wrap 64 (bv_unsigned pa + 0) = bv_unsigned pa).
  rewrite Z.add_0_r. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma assert_true_returns msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

Local Lemma assert_exp_true_returns_defs msg :
  Defs.assert_exp (E := ST.exception) true msg = ST.returnM tt.
Proof. reflexivity. Qed.

Local Lemma run_lift_then_catch4 {S A B C D R} (handler : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handler T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (f : A -> ST.MR R B) (g : B -> ST.MR R C) (h : C -> ST.MR R D)
    (k : D -> ST.MR R R) s a sm tm r s' tk :
  sail_run handler m s a sm tm ->
  sail_run handler (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (f a) g) h) k))
    sm r s' tk ->
  sail_run handler (ST.Defs.catch_early_return
    (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (ST.Defs.liftR m) f) g) h) k))
    s r s' (tm ++ tk)%list.
Proof.
  induction 1 as [|T oc fx st v sf result sr trace Hhandle Hrun IH]; intro Hk.
  - exact Hk.
  - destruct oc; try solve [rewrite no_extra in Hhandle; discriminate].
    all: cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
      ST.Defs.bind ST.Interface.iMon_bind].
    all: econstructor; [exact Hhandle | now apply IH].
Qed.

Local Lemma sail_run_inv {S R} (handle : effect_handler_on S) (m : ST.M R) s r s' tr :
  sail_run handle m s r s' tr ->
  match m with
  | SI.Ret x => r = x /\ s' = s /\ tr = nil
  | SI.Next oc k => exists v s1 tr0,
      tr = SI.IEvent oc v :: tr0 /\ handle _ oc s = Some (v, s1) /\ sail_run handle (k v) s1 r s' tr0
  end.
Proof.
  destruct 1; [repeat split; reflexivity | exists v, s1, tr; repeat split; assumption].
Qed.

Local Lemma sail_run_catch_bind_assoc {S A B R} (handle : effect_handler_on S)
    (m : ST.MR R A) (f : A -> ST.MR R B) (g : B -> ST.MR R R) s r s' tr :
  sail_run handle (ST.Defs.catch_early_return (ST.Defs.bind m (fun x => ST.Defs.bind (f x) g))) s r s' tr ->
  sail_run handle (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.bind m f) g)) s r s' tr.
Proof.
  revert s r s' tr.
  induction m as [x|T oc k IH]; intros s r s' tr Hrun.
  - exact Hrun.
  - destruct oc.
    all: try (match goal with e : (_ + _)%type |- _ => destruct e as [r0|e0]; exact Hrun end).
    all: cbn [ST.Defs.catch_early_return ST.Defs.try_catch ST.Defs.bind ST.Interface.iMon_bind] in Hrun |- *.
    all: apply sail_run_inv in Hrun as (v & s1 & tr0 & -> & Hh & Hnext).
    all: econstructor; [exact Hh | apply IH; exact Hnext].
Qed.

Local Lemma is_svukte_qualified_machine_bare_access base size access s ram :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.is_svukte_qualified access ST.Machine ST.Bare)
      (s, ram) false (s, ram) tr.
Proof.
  unfold Sail.is_svukte_qualified.
  replace (Instances.generic_eq ST.Machine ST.VirtualUser) with false by (vm_compute; reflexivity).
  change (ST.Defs.and_boolM (ST.returnM false) _) with (ST.returnM false).
  rewrite bind_return. cbn beta iota.
  destruct (read_senvcfg_runs base size s ram) as (v & tr & Hread).
  eexists.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hread | constructor].
  - replace (Instances.generic_neq ST.Bare ST.Bare) with false by (vm_compute; reflexivity).
    cbn [andb]. constructor.
Qed.

Lemma translateAddr_machine_bare_access_runs base size access s ram (addr : word64) :
  Sail.is_shadow_stack_access access = ST.returnM false ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.translateAddr (ST.Virtaddr addr) access ST.Machine)
      (s, ram) (Values.Ok (ST.Physaddr addr, ST.PBMT_PMA, tt)) (s, ram) tr.
Proof.
  intro Hss.
  unfold Sail.translateAddr.
  replace (Instances.generic_eq ST.Machine ST.VirtualSupervisor) with false by (vm_compute; reflexivity).
  replace (Instances.generic_eq ST.Machine ST.VirtualUser) with false by (vm_compute; reflexivity).
  cbn [orb].
  rewrite satp_mode_machine, mr_lift_return, mr_bind_return.
  rewrite Hss, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  rewrite mr_seq_return.
  unfold ST.Defs.and_boolM.
  destruct (is_svukte_qualified_machine_bare_access base size access s ram) as (ts & Hs).
  eexists.
  eapply run_lift_then_catch2; [intros; reflexivity | exact Hs |].
  cbn beta iota zeta.
  rewrite mr_bind_returnm.
  cbn beta iota zeta.
  unfold Sail.translate_vs_stage.
  cbn [ST.Defs.or_boolM ST.Defs.bind ST.Defs.returnm ST.returnM].
  replace (Instances.generic_eq ST.Machine ST.VirtualSupervisor) with false by (vm_compute; reflexivity).
  replace (Instances.generic_eq ST.Machine ST.VirtualUser) with false by (vm_compute; reflexivity).
  cbn [orb]; cbn beta iota.
  rewrite satp_mode_machine. cbn [orb]; cbn beta iota.
  rewrite bind_return. cbn beta iota.
  rewrite bind_return. cbn beta iota.
  replace (Instances.generic_eq ST.Bare ST.Bare) with true by (vm_compute; reflexivity).
  cbn beta iota.
  rewrite mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_virtaddr].
  rewrite zero_extend_64_id.
  constructor.
Qed.

Lemma sail_split_misaligned_aligned (pa : paddr) w exp spl :
  Z.rem (bv_unsigned pa) (width_bytes_Z w) = 0 ->
  Sail.split_misaligned (ST.Physaddr pa) (width_bytes_Z w) exp spl =
    ST.returnM (1, width_bytes_Z w).
Proof.
  intro Hrem. unfold Sail.split_misaligned.
  change (if 64 =? 32 then 34 else 64) with 64.
  rewrite uint_bv_unsigned64, Hrem. cbn [Z.eqb orb]. rewrite orb_true_r. reflexivity.
Qed.

Local Lemma pmpMatchAddr_off pa width0 cfg pmpaddr prev_pmpaddr :
  Sail._get_Pmpcfg_ent_A cfg = Z_to_bv 2 0 ->
  Sail.pmpMatchAddr pa width0 cfg pmpaddr prev_pmpaddr = ST.returnM ST.PMP_NoMatch.
Proof.
  intro Hoff. destruct pa as [pa]. unfold Sail.pmpMatchAddr. cbn zeta. rewrite Hoff.
  change (Sail.pmpAddrMatchType_encdec_backwards (Z_to_bv 2 0)) with ST.OFF.
  reflexivity.
Qed.

Local Lemma pmpReadAddrReg_runs base size s ram i :
  exists v tr,
    sail_run (registers_and_ram_reads base size) (Sail.pmpReadAddrReg i)
      (s, ram) v (s, ram) tr.
Proof.
  unfold Sail.pmpReadAddrReg.
  eexists. eexists.
  econstructor; [reflexivity |].
  econstructor; [reflexivity |].
  constructor.
Qed.

Lemma sail_pmpCheck_off_runs_width base size s ram pa width0 access :
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) width0 access ST.Machine)
      (s, ram) None (s, ram) tr.
Proof.
  intro Hoff.
  unfold Sail.pmpCheck.
  change Sail.sys_pmp_count with 16.
  change (16 - 1) with 15.
  unfold ST.Defs.foreach_ZM_up.
  change (S (Z.abs_nat (0 - 15))) with 16%nat.
  assert (Hloop : forall n from,
    0 <= from -> from + Z.of_nat n = 16 ->
    exists tr,
      sail_run (registers_and_ram_reads base size)
        (ST.Defs.catch_early_return
          (ST.Defs.bind0
            (ST.Defs.foreach_ZM_up' from 15 1 n tt
              (fun i (_ : unit) =>
                ST.Defs.bind
                  (if i >? 0
                   then ST.Defs.liftR (Sail.pmpReadAddrReg (i - 1))
                   else ST.Defs.returnR (option ST.ExceptionType) (Sail.zeros' 64))
                  (fun prev_pmpaddr =>
                    ST.Defs.bind
                      (ST.Defs.liftR (ST.Defs.read_reg (ST.R_vector_64_bitvector_8 ST.pmpcfg_n)))
                      (fun w__1 =>
                        let cfg := Values.vec_access_dec w__1 i in
                        ST.Defs.bind
                          (ST.Defs.liftR (Sail.pmpReadAddrReg i))
                          (fun w__2 =>
                            ST.Defs.bind
                              (ST.Defs.liftR (Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 width0) cfg w__2 prev_pmpaddr))
                              (fun w__3 =>
                                match w__3 with
                                | ST.PMP_NoMatch => ST.Defs.returnR (option ST.ExceptionType) tt
                                | ST.PMP_PartialMatch =>
                                    ST.Defs.bind (ST.Defs.liftR (Sail.accessFaultFromAccessType access))
                                      (fun w__4 => ST.Defs.early_return (Some w__4))
                                | ST.PMP_Match =>
                                    ST.Defs.bind
                                      (ST.Defs.or_boolM (ST.Defs.liftR (Sail.pmpCheckRWX cfg access))
                                        (ST.Defs.returnR (option ST.ExceptionType)
                                          (Instances.generic_eq ST.Machine ST.Machine &&
                                           ST.not (Sail.pmpLocked cfg))))
                                      (fun w__6 =>
                                        ST.Defs.bind
                                          (if w__6
                                           then ST.Defs.returnR (option ST.ExceptionType) None
                                           else ST.Defs.bind (ST.Defs.liftR (Sail.accessFaultFromAccessType access))
                                                  (fun w__7 => ST.Defs.returnR (option ST.ExceptionType) (Some w__7)))
                                          (fun w__8 => ST.Defs.early_return w__8))
                                end))))))
            (if Instances.generic_eq ST.Machine ST.Machine
             then ST.Defs.returnR (option ST.ExceptionType) None
             else ST.Defs.bind (ST.Defs.liftR (Sail.accessFaultFromAccessType access))
                    (fun w__9 => ST.Defs.returnR (option ST.ExceptionType) (Some w__9)))))
        (s, ram) None (s, ram) tr).
  { induction n as [|n IH]; intros from Hlo Hhi.
    - cbn [ST.Defs.foreach_ZM_up' ST.Defs.bind0 ST.Defs.bind].
      replace (Instances.generic_eq ST.Machine ST.Machine) with true by (vm_compute; reflexivity).
      destruct (from <=? 15); cbn [ST.Interface.iMon_bind ST.Defs.returnm]; eexists; constructor.
    - cbn [ST.Defs.foreach_ZM_up'].
      destruct (from <=? 15) eqn:Hle.
      + assert (Hfrom : 0 <= from < 16) by (apply Z.leb_le in Hle; lia).
        destruct (pmpReadAddrReg_runs base size s ram (from - 1)) as (vprev & tprev & Hprev).
        destruct (pmpReadAddrReg_runs base size s ram from) as (vcur & tcur & Hcur).
        destruct (IH (from + 1) ltac:(lia) ltac:(lia)) as [trest Hrest].
        destruct (from >? 0); eexists.
        -- unfold ST.Defs.bind0 in *.
           apply sail_run_catch_bind_assoc.
           apply sail_run_catch_bind_assoc.
           eapply run_lift_then_catch; [intros; reflexivity | exact Hprev |].
           cbn beta iota.
           apply sail_run_catch_bind_assoc.
           eapply run_lift_then_catch; [intros; reflexivity | econstructor; [reflexivity | constructor] |].
           cbn beta iota.
           apply sail_run_catch_bind_assoc.
           eapply run_lift_then_catch; [intros; reflexivity | exact Hcur |].
           cbn beta iota.
           apply sail_run_catch_bind_assoc.
           eapply run_lift_then_catch; [intros; reflexivity |
             rewrite pmpMatchAddr_off by (now apply Hoff); constructor |].
           cbn beta iota.
           rewrite mr_bind_return.
           exact Hrest.
        -- unfold ST.Defs.bind0 in *.
           apply sail_run_catch_bind_assoc.
           apply sail_run_catch_bind_assoc.
           rewrite mr_bind_return.
           cbn beta iota.
           apply sail_run_catch_bind_assoc.
           eapply run_lift_then_catch; [intros; reflexivity | econstructor; [reflexivity | constructor] |].
           cbn beta iota.
           apply sail_run_catch_bind_assoc.
           eapply run_lift_then_catch; [intros; reflexivity | exact Hcur |].
           cbn beta iota.
           apply sail_run_catch_bind_assoc.
           eapply run_lift_then_catch; [intros; reflexivity |
             rewrite pmpMatchAddr_off by (now apply Hoff); constructor |].
           cbn beta iota.
           rewrite mr_bind_return.
           exact Hrest.
      + cbn [ST.Defs.bind0 ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm].
        replace (Instances.generic_eq ST.Machine ST.Machine) with true by (vm_compute; reflexivity). eexists. constructor. }
  apply Hloop; [lia | reflexivity].
Qed.

Lemma sail_within_mmio_readable_non_mmio_width base size s ram (pa : mword 64) width0 :
  0 <= width0 <= 8 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < @bv_unsigned 64%N pa + width0 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < @bv_unsigned 64%N pa + width0 ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.within_mmio_readable (ST.Physaddr pa) width0)
      (s, ram) false (s, ram) tr.
Proof.
  intros Hw Hhtif Hclint Hsig.
  unfold Sail.within_mmio_readable.
  change (Sail.get_config_rvfi tt) with false.
  unfold Sail.within_clint, Sail.within_sig, Sail.within_htif_readable,
    Sail.within_htif_writable, ST.Defs.or_boolM, ST.Defs.and_boolM.
  change (ST.not Sail.plat_have_clint) with false.
  change (ST.not Sail.plat_have_sig) with false.
  cbn beta iota.
  assert (Hclint_b : (if Operators_mwords.uint (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s) >=? 4095
                      then false
                      else (Operators_mwords.uint Sail.plat_clint_base <=? Operators_mwords.uint pa) &&
                           (Operators_mwords.uint pa + Sail.__id width0 <=?
                            Operators_mwords.uint Sail.plat_clint_base + Operators_mwords.uint Sail.plat_clint_size)) = false).
  { destruct (Operators_mwords.uint (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s) >=? 4095); [reflexivity|].
    change (if 64 =? 32 then 34 else 64) with 64.
    rewrite !uint_bv_unsigned64. unfold Sail.__id.
    change (if 64 =? 32 then 34 else 64) with 64 in *.
    change (MachineWord.MachineWord.Z_idx 64) with 64%N in *.
    apply andb_false_intro2; apply Z.leb_gt; lia. }
  assert (Hsig_b : ((Operators_mwords.uint Sail.plat_sig_base <=? Operators_mwords.uint pa) &&
                    (Operators_mwords.uint pa + Sail.__id width0 <=?
                     Operators_mwords.uint Sail.plat_sig_base + Operators_mwords.uint Sail.plat_sig_size)) = false).
  { change (if 64 =? 32 then 34 else 64) with 64 in *.
    rewrite !uint_bv_unsigned64. unfold Sail.__id.
    change (MachineWord.MachineWord.Z_idx 64) with 64%N in *.
    apply andb_false_intro2; apply Z.leb_gt; lia. }
  eexists.
  eapply sail_run_bind.
  { econstructor; [reflexivity |]. rewrite Hclint_b. constructor. }
  cbn beta iota.
  eapply sail_run_bind.
  { rewrite Hsig_b. constructor. }
  cbn beta iota.
  eapply sail_run_bind.
  { econstructor; [reflexivity |]. rewrite Hhtif. constructor. }
  cbn beta iota. constructor.
Qed.

Lemma sail_within_mmio_writable_non_mmio_width base size s ram (pa : mword 64) width0 :
  0 <= width0 <= 8 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < @bv_unsigned 64%N pa + width0 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < @bv_unsigned 64%N pa + width0 ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.within_mmio_writable (ST.Physaddr pa) width0)
      (s, ram) false (s, ram) tr.
Proof.
  intros Hw Hhtif Hclint Hsig.
  unfold Sail.within_mmio_writable.
  change (Sail.get_config_rvfi tt) with false.
  unfold Sail.within_clint, Sail.within_sig, Sail.within_htif_writable,
    ST.Defs.or_boolM, ST.Defs.and_boolM.
  change (ST.not Sail.plat_have_clint) with false.
  change (ST.not Sail.plat_have_sig) with false.
  cbn beta iota.
  assert (Hclint_b : (if Operators_mwords.uint (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s) >=? 4095
                      then false
                      else (Operators_mwords.uint Sail.plat_clint_base <=? Operators_mwords.uint pa) &&
                           (Operators_mwords.uint pa + Sail.__id width0 <=?
                            Operators_mwords.uint Sail.plat_clint_base + Operators_mwords.uint Sail.plat_clint_size)) = false).
  { destruct (Operators_mwords.uint (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s) >=? 4095); [reflexivity|].
    change (if 64 =? 32 then 34 else 64) with 64.
    rewrite !uint_bv_unsigned64. unfold Sail.__id.
    change (if 64 =? 32 then 34 else 64) with 64 in *.
    change (MachineWord.MachineWord.Z_idx 64) with 64%N in *.
    apply andb_false_intro2; apply Z.leb_gt; lia. }
  assert (Hsig_b : ((Operators_mwords.uint Sail.plat_sig_base <=? Operators_mwords.uint pa) &&
                    (Operators_mwords.uint pa + Sail.__id width0 <=?
                     Operators_mwords.uint Sail.plat_sig_base + Operators_mwords.uint Sail.plat_sig_size)) = false).
  { change (if 64 =? 32 then 34 else 64) with 64 in *.
    rewrite !uint_bv_unsigned64. unfold Sail.__id.
    change (MachineWord.MachineWord.Z_idx 64) with 64%N in *.
    apply andb_false_intro2; apply Z.leb_gt; lia. }
  eexists.
  eapply sail_run_bind.
  { econstructor; [reflexivity |]. rewrite Hclint_b. constructor. }
  cbn beta iota.
  eapply sail_run_bind.
  { rewrite Hsig_b. constructor. }
  cbn beta iota.
  eapply sail_run_bind.
  { econstructor; [reflexivity |]. rewrite Hhtif. constructor. }
  cbn beta iota. constructor.
Qed.

Lemma sail_check_pma_load_aligned base size s ram priv (pa : mword 64) w r :
  Z.rem (@bv_unsigned 64%N pa) (width_bytes_Z w) = 0 ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) (width_bytes_Z w) = Some r ->
  ST.PMA_readable (ST.PMA_Region_attributes r) = true ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv (ST.Physaddr pa) (width_bytes_Z w) false)
      (s, ram)
      (Values.Ok {| ST.Phys_Mem_Access_Info_splittable := ST.CannotSplit;
                    ST.Phys_Mem_Access_Info_granule_size_exp := 0 |})
      (s, ram) tr.
Proof.
  intros Hrem Hmatch Hread.
  unfold Sail.check_pma_with_pmp_priority, Sail.pmaCheck.
  eexists.
  eapply sail_run_bind.
  - eapply run_lift_then_catch; [intros; reflexivity | econstructor; [reflexivity | constructor] |].
    rewrite Hmatch. destruct r as [r_base r_size r_attr r_valid].
    cbn beta iota zeta. cbn [ST.PMA_Region_attributes] in Hread.
    rewrite mr_bind_return. cbn [Sail.override_PMA].
    rewrite assert_true_returns, mr_lift_return, mr_bind_return.
    rewrite Hread. cbn [ST.not].
    unfold Sail.mag_pma_check.
    replace (Sail.is_mag_applicable_access (ST.Load ST.Data) (width_bytes_Z w))
      with (ST.returnM true) by (destruct w; vm_compute; reflexivity).
    rewrite bind_return.
    unfold Sail.is_aligned_paddr.
    change (if 64 =? 32 then 34 else 64) with 64 in *.
    rewrite uint_bv_unsigned64, Hrem. cbn [Z.eqb orb].
    rewrite mr_lift_return, mr_bind_return. constructor.
  - cbn beta iota. constructor.
Qed.

Lemma sail_check_pma_store_aligned base size s ram priv (pa : mword 64) w r :
  Z.rem (@bv_unsigned 64%N pa) (width_bytes_Z w) = 0 ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) (width_bytes_Z w) = Some r ->
  ST.PMA_writable (ST.PMA_Region_attributes r) = true ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA priv (ST.Physaddr pa) (width_bytes_Z w) false)
      (s, ram)
      (Values.Ok {| ST.Phys_Mem_Access_Info_splittable := ST.CannotSplit;
                    ST.Phys_Mem_Access_Info_granule_size_exp := 0 |})
      (s, ram) tr.
Proof.
  intros Hrem Hmatch Hwrite.
  unfold Sail.check_pma_with_pmp_priority, Sail.pmaCheck.
  eexists.
  eapply sail_run_bind.
  - eapply run_lift_then_catch; [intros; reflexivity | econstructor; [reflexivity | constructor] |].
    rewrite Hmatch. destruct r as [r_base r_size r_attr r_valid].
    cbn beta iota zeta. cbn [ST.PMA_Region_attributes] in Hwrite.
    rewrite mr_bind_return. cbn [Sail.override_PMA].
    rewrite assert_true_returns, mr_lift_return, mr_bind_return.
    rewrite Hwrite. cbn [ST.not].
    unfold Sail.mag_pma_check.
    replace (Sail.is_mag_applicable_access (ST.Store ST.Data) (width_bytes_Z w))
      with (ST.returnM true) by (destruct w; vm_compute; reflexivity).
    rewrite bind_return.
    unfold Sail.is_aligned_paddr.
    change (if 64 =? 32 then 34 else 64) with 64 in *.
    rewrite uint_bv_unsigned64, Hrem. cbn [Z.eqb orb].
    rewrite mr_lift_return, mr_bind_return. constructor.
  - cbn beta iota. constructor.
Qed.

Local Lemma bv0_unsigned (v : bv 0) : bv_unsigned v = 0.
Proof.
  pose proof (bv_unsigned_in_range 0 v) as Hv.
  change (0 <= bv_unsigned v < 1) in Hv. lia.
Qed.

Local Lemma concat_zero_hi n (z : bv 0) (v : bv n) :
  bv_concat n z v = v.
Proof.
  apply bv_eq. rewrite (concat_unsigned_add 0 n), bv0_unsigned, Z.mul_0_l, Z.add_0_l.
  reflexivity.
Qed.

Local Lemma concat_zero_lo n (v : bv n) (z : bv 0) :
  bv_concat n v z = v.
Proof.
  apply bv_eq. rewrite bv_concat_unsigned by now rewrite N.add_0_r.
  rewrite bv0_unsigned, Z.lor_0_r. apply Z.shiftl_0_r.
Qed.

Local Lemma sail_update_full_width (w : AccessWidth) (initial word : mword (8 * width_bytes_Z w)) :
  @update_subrange_vec_dec (8 * width_bytes_Z w) initial
    (8 * width_bytes_Z w - 1) 0 (autocast (T := mword) word) = word.
Proof.
  destruct w; cbn [width_bytes_Z Z.mul Z.sub];
    rewrite autocast_refl;
    unfold update_subrange_vec_dec; rewrite !autocast_refl;
    unfold to_word_idx; rewrite !MachineWord.cast_idx_refl;
    unfold MachineWord.update_slice, MachineWord.slice;
    first [
      change (bv_concat 8 (bv_extract 8 0 initial) (bv_concat 8 word (bv_extract 0 0 initial)) = word)
    | change (bv_concat 16 (bv_extract 16 0 initial) (bv_concat 16 word (bv_extract 0 0 initial)) = word)
    | change (bv_concat 32 (bv_extract 32 0 initial) (bv_concat 32 word (bv_extract 0 0 initial)) = word)
    | change (bv_concat 64 (bv_extract 64 0 initial) (bv_concat 64 word (bv_extract 0 0 initial)) = word) ];
    now rewrite concat_zero_hi, concat_zero_lo.
Qed.

Local Lemma sail_subrange_full_width (w : AccessWidth) (data : mword (8 * width_bytes_Z w)) :
  autocast (T := mword) (@subrange_vec_dec (8 * width_bytes_Z w) data (8 * 1 * width_bytes_Z w - 1) 0) = data.
Proof.
  destruct w; cbn [width_bytes_Z Z.mul Z.sub];
    rewrite !autocast_refl;
    unfold subrange_vec_dec; rewrite !autocast_refl;
    unfold to_word_idx; rewrite !MachineWord.cast_idx_refl;
    apply extract_all.
Qed.

Lemma sail_to_bytes_le_bv_of_bytes (w : AccessWidth)
    (data : mword (8 * width_bytes_Z w)) :
  bv_unsigned (Defs.bv_of_bytes (Sail.to_bytes_le (width_bytes_Z w) data)) =
  bv_unsigned data.
Proof.
  destruct w.
  - unfold Defs.bv_of_bytes, Sail.to_bytes_le, foreach_Z_up.
    change (width_bytes_Z W1) with 1%Z.
    change (1 - 1)%Z with 0%Z.
    simpl.
    rewrite !autocast_refl.
    repeat rewrite concat_zero_lo.
    apply (proj1 (bv_eq 8 _ data)).
    change (bv_extract 0 8 data = data).
    apply extract_all.
  - unfold Defs.bv_of_bytes, Sail.to_bytes_le, foreach_Z_up.
    change (width_bytes_Z W2) with 2%Z.
    change (2 - 1)%Z with 1%Z.
    simpl.
    rewrite !autocast_refl.
    repeat rewrite concat_zero_lo.
    apply (proj1 (bv_eq 16 _ data)).
    change (bv_concat 16 (bv_extract 8 8 data) (bv_extract 0 8 data) = data).
    rewrite <- (extract_join 8 8 0).
    apply extract_all.
  - unfold Defs.bv_of_bytes, Sail.to_bytes_le, foreach_Z_up.
    change (width_bytes_Z W4) with 4%Z.
    change (4 - 1)%Z with 3%Z.
    simpl.
    rewrite !autocast_refl.
    repeat rewrite concat_zero_lo.
    cbn [Z.add Z.mul N.of_nat Nat.add].
    apply (proj1 (bv_eq 32 _ data)).
    change (bv_concat 32 (bv_extract 24 8 data)
              (bv_concat 24 (bv_extract 16 8 data)
                 (bv_concat 16 (bv_extract 8 8 data) (bv_extract 0 8 data))) = data).
    rewrite <- (extract_join 8 8 0), <- (extract_join 8 16 0), <- (extract_join 8 24 0).
    apply extract_all.
  - unfold Defs.bv_of_bytes, Sail.to_bytes_le, foreach_Z_up.
    change (width_bytes_Z W8) with 8%Z.
    change (8 - 1)%Z with 7%Z.
    simpl.
    rewrite !autocast_refl.
    repeat rewrite concat_zero_lo.
    cbn [Z.add Z.mul N.of_nat Nat.add].
    apply (proj1 (bv_eq 64 _ data)).
    change (bv_concat 64 (bv_extract 56 8 data)
              (bv_concat 56 (bv_extract 48 8 data)
                 (bv_concat 48 (bv_extract 40 8 data)
                    (bv_concat 40 (bv_extract 32 8 data)
                       (bv_concat 32 (bv_extract 24 8 data)
                          (bv_concat 24 (bv_extract 16 8 data)
                             (bv_concat 16 (bv_extract 8 8 data) (bv_extract 0 8 data))))))) = data).
    rewrite <- (extract_join 8 8 0), <- (extract_join 8 16 0), <- (extract_join 8 24 0),
            <- (extract_join 8 32 0), <- (extract_join 8 40 0), <- (extract_join 8 48 0),
            <- (extract_join 8 56 0).
    apply extract_all.
Qed.

Theorem sail_mem_read_bare_machine base size s ram pa w r :
  range_contains base size pa w = true ->
  Z.rem (bv_unsigned pa) (width_bytes_Z w) = 0 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa + width_bytes_Z w ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa + width_bytes_Z w ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) (width_bytes_Z w) = Some r ->
  ST.PMA_readable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA ST.Machine (ST.Physaddr pa) (width_bytes_Z w) false false false)
      (s, ram) (Values.Ok (sail_plain_ram_payload ram pa w)) (s, ram) tr.
Proof.
  intros Hrange Hrem Hclint Hsig Hhtif Hmatch Hread Hpmp.
  assert (Hw_pos : 0 <= width_bytes_Z w <= 8) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
  destruct (sail_check_pma_load_aligned base size s ram ST.Machine pa w r Hrem Hmatch Hread) as [tpma Hpma].
  destruct (sail_pmpCheck_off_runs_width base size s ram pa (width_bytes_Z w) (ST.Load ST.Data) Hpmp)
    as [tpmp Hpmp_run].
  destruct (sail_within_mmio_readable_non_mmio_width base size s ram pa (width_bytes_Z w)
    Hw_pos Hhtif Hclint Hsig) as [tmmio Hmmio].
  pose proof (sail_read_plain_ram_exact base size PlainData pa w s ram Hrange) as Hread_run.
  eexists. unfold Sail.mem_read, Sail.mem_read_priv_meta.
  eapply sail_run_bind with
    (v := Values.Ok (sail_plain_ram_payload ram pa w, tt));
    [| cbn [Sail.MemoryOpResult_drop_meta]; constructor ].
  eapply sail_run_bind; [| constructor ].
  unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite sail_split_misaligned_aligned by exact Hrem.
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite assert_true_returns, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr].
  rewrite Z.mul_0_l, add_addr_zero.
  eapply run_lift_then_catch3; [intros; reflexivity | exact Hpmp_run |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply run_lift_then_catch3; [intros; reflexivity | exact Hmmio |].
  cbn beta iota zeta.
  eapply run_lift_then_catch4; [intros; reflexivity | exact Hread_run |].
  cbn beta iota zeta.
  try rewrite !autocast_refl.
  rewrite !mr_bind_return. cbn beta iota zeta.
  rewrite sail_update_full_width.
  set (zsub := Z.sub 1 1).
  vm_compute in zsub.
  unfold zsub in *.
  set (zbool := Z.eqb 0 0).
  vm_compute in zbool.
  unfold zbool in *.
  cbn beta iota zeta.
  try rewrite !mr_bind_return.
  rewrite mr_bind_returnm.
  try rewrite !autocast_refl.
  cbn beta iota zeta.
  constructor.
Qed.

Local Lemma bus_width_width_bytes_Z (w : AccessWidth) :
  bus_width (Z.to_N (width_bytes_Z w)) = Some w.
Proof. destruct w; vm_compute; reflexivity. Qed.

Local Lemma sail_write_ram_ea_runs base size s ram pa w :
  range_contains base size pa w = true ->
  sail_run (registers_and_ram base size)
    (Sail.write_ram_ea ST.Write_plain (ST.Store ST.Data) (ST.Physaddr pa) (width_bytes_Z w))
    (s, ram) tt (s, ram)
    [SI.IEvent (SI.MemAddressAnnounce
      (SI.MemReq.make (ST.AK_Write (ST.Write_plain, ST.Store ST.Data))
        pa tt (Z.to_N (width_bytes_Z w)) 0%N)) tt].
Proof.
  intro Hrange.
  unfold Sail.write_ram_ea.
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
  econstructor.
  - cbn [registers_and_ram mem_ram_fallback with_registers_and_bus with_plain_ram_writes].
    unfold plain_ram_access, is_plain_write.
    cbn [SI.MemReq.access_kind SI.MemReq.size SI.MemReq.num_tag SI.MemReq.address].
    rewrite ?cast_N_refl, ?autocast_refl.
    rewrite bus_width_width_bytes_Z.
    change (ram_address _) with (Z_to_bv 64 (bv_unsigned pa)).
    rewrite Z_to_bv_bv_unsigned.
    cbn [andb N.eqb].
    rewrite Hrange.
    reflexivity.
  - constructor.
Qed.

Local Lemma sail_write_ram_runs base size s ram pa w (data : mword (8 * width_bytes_Z w)) :
  range_contains base size pa w = true ->
  exists tr,
    sail_run (registers_and_ram base size)
      (Sail.write_ram ST.Write_plain (ST.Store ST.Data) (ST.Physaddr pa) (width_bytes_Z w) data tt)
      (s, ram) true (s, apply_ram_write ram (pa, w, Z_to_bv 64 (bv_unsigned data))) tr.
Proof.
  intro Hrange.
  eexists. unfold Sail.write_ram.
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
  econstructor.
  - destruct w;
      cbn [registers_and_ram mem_ram_fallback with_registers_and_bus with_plain_ram_writes
             plain_ram_write];
      unfold plain_ram_access, is_plain_write, ram_address;
      cbn [SI.MemReq.access_kind SI.MemReq.size SI.MemReq.num_tag SI.MemReq.address];
      rewrite ?cast_N_refl, ?autocast_refl;
      cbn [ConcurrencyInterfaceTypesV2.Mem_request_access_kind
             ConcurrencyInterfaceTypesV2.Mem_request_address
             ConcurrencyInterfaceTypesV2.Mem_request_size
             ConcurrencyInterfaceTypesV2.Mem_request_num_tag];
      rewrite bus_width_width_bytes_Z;
      cbn [ST.Arch.addr_size];
      cbn [ConcurrencyInterfaceTypesV2.Mem_request_access_kind
             ConcurrencyInterfaceTypesV2.Mem_request_address
             ConcurrencyInterfaceTypesV2.Mem_request_size
             ConcurrencyInterfaceTypesV2.Mem_request_num_tag andb N.eqb option_map];
      replace (Z_to_bv 64 (@bv_unsigned ST.Arch.addr_size pa)) with pa
        by (symmetry; apply Z_to_bv_bv_unsigned);
      rewrite Hrange;
      cbn [Z.to_N N.eqb andb option_map Sail.__id];
      rewrite sail_to_bytes_le_bv_of_bytes;
      reflexivity.
  - cbn beta iota zeta. constructor.
Qed.

Theorem sail_mem_write_ea_bare_machine base size s ram pa w r :
  range_contains base size pa w = true ->
  Z.rem (bv_unsigned pa) (width_bytes_Z w) = 0 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa + width_bytes_Z w ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa + width_bytes_Z w ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) (width_bytes_Z w) = Some r ->
  ST.PMA_writable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  exists tr,
    sail_run (registers_and_ram base size)
      (Sail.mem_write_ea (ST.Physaddr pa) (width_bytes_Z w) ST.Machine (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, ram) (Values.Ok tt) (s, ram) tr.
Proof.
  intros Hrange Hrem Hclint Hsig Hhtif Hmatch Hwrite Hpmp.
  assert (Hw_pos : 0 <= width_bytes_Z w <= 8) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
  destruct (sail_check_pma_store_aligned base size s ram ST.Machine pa w r Hrem Hmatch Hwrite) as [tpma Hpma].
  destruct (sail_pmpCheck_off_runs_width base size s ram pa (width_bytes_Z w) (ST.Store ST.Data) Hpmp)
    as [tpmp Hpmp_run].
  destruct (sail_within_mmio_writable_non_mmio_width base size s ram pa (width_bytes_Z w)
    Hw_pos Hhtif Hclint Hsig) as [tmmio Hmmio].
  eexists. unfold Sail.mem_write_ea.
  eapply run_lift_then_catch; [intros; reflexivity | exact (ram_reads_embeds_into_ram _ _ _ _ _ _ _ _ Hpma) |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite sail_split_misaligned_aligned by exact Hrem.
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.write_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite assert_true_returns, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr].
  rewrite Z.mul_0_l, add_addr_zero.
  eapply run_lift_then_catch3; [intros; reflexivity | exact (ram_reads_embeds_into_ram _ _ _ _ _ _ _ _ Hpmp_run) |].
  cbn beta iota zeta. unfold Defs.bind0.
  eapply run_lift_then_catch4; [intros; reflexivity | exact (ram_reads_embeds_into_ram _ _ _ _ _ _ _ _ Hmmio) |].
  cbn beta iota zeta.
  eapply run_lift_then_catch3; [intros; reflexivity | exact (sail_write_ram_ea_runs base size s ram pa w Hrange) |].
  cbn beta iota zeta.
  set (zsub := Z.sub 1 1).
  vm_compute in zsub.
  unfold zsub in *.
  set (zbool := Z.eqb 0 0).
  vm_compute in zbool.
  unfold zbool in *.
  cbn beta iota zeta.
  try rewrite !mr_bind_return.
  rewrite mr_bind_returnm.
  try rewrite !autocast_refl.
  cbn beta iota zeta.
  constructor.
Qed.

Theorem sail_mem_write_value_bare_machine base size s ram pa w data r :
  range_contains base size pa w = true ->
  Z.rem (bv_unsigned pa) (width_bytes_Z w) = 0 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa + width_bytes_Z w ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa + width_bytes_Z w ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) (width_bytes_Z w) = Some r ->
  ST.PMA_writable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  exists tr,
    sail_run (registers_and_ram base size)
      (Sail.mem_write_value (ST.Physaddr pa) (width_bytes_Z w) data ST.Machine (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, ram) (Values.Ok true) (s, apply_ram_write ram (pa, w, Z_to_bv 64 (bv_unsigned data))) tr.
Proof.
  intros Hrange Hrem Hclint Hsig Hhtif Hmatch Hwrite Hpmp.
  assert (Hw_pos : 0 <= width_bytes_Z w <= 8) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
  destruct (sail_check_pma_store_aligned base size s ram ST.Machine pa w r Hrem Hmatch Hwrite) as [tpma Hpma].
  destruct (sail_pmpCheck_off_runs_width base size s ram pa (width_bytes_Z w) (ST.Store ST.Data) Hpmp)
    as [tpmp Hpmp_run].
  destruct (sail_within_mmio_writable_non_mmio_width base size s ram pa (width_bytes_Z w)
    Hw_pos Hhtif Hclint Hsig) as [tmmio Hmmio].
  destruct (sail_write_ram_runs base size s ram pa w data Hrange) as [twr Hwr].
  eexists. unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
  eapply sail_run_bind; [| cbn beta iota zeta; constructor ].
  unfold Sail.checked_mem_write.
  eapply run_lift_then_catch; [intros; reflexivity | exact (ram_reads_embeds_into_ram _ _ _ _ _ _ _ _ Hpma) |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite sail_split_misaligned_aligned by exact Hrem.
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.write_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite assert_true_returns, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr].
  rewrite Z.mul_0_l, add_addr_zero.
  eapply run_lift_then_catch3; [intros; reflexivity | exact (ram_reads_embeds_into_ram _ _ _ _ _ _ _ _ Hpmp_run) |].
  cbn beta iota zeta. rewrite mr_seq_return.
  rewrite Z.add_0_l, sail_subrange_full_width.
  eapply run_lift_then_catch3; [intros; reflexivity | exact (ram_reads_embeds_into_ram _ _ _ _ _ _ _ _ Hmmio) |].
  cbn beta iota zeta.
  eapply run_lift_then_catch4; [intros; reflexivity | exact Hwr |].
  cbn beta iota zeta.
  rewrite !mr_bind_return. cbn beta iota zeta.
  set (zsub := Z.sub 1 1).
  vm_compute in zsub.
  unfold zsub in *.
  set (zbool := Z.eqb 0 0).
  vm_compute in zbool.
  unfold zbool in *.
  cbn beta iota zeta.
  try rewrite !mr_bind_return.
  rewrite mr_bind_returnm.
  try rewrite !autocast_refl.
  cbn beta iota zeta.
  constructor.
Qed.

(* ========================================================================= *)
(* Part 4: Sail.execute_LOAD, Sail.execute_STORE, and Sail.run_hart_active   *)
(* ========================================================================= *)

Local Lemma memory_trigger_before_disabled p payload gva :
  Sail.match_memory_trigger_before p payload gva = ST.returnM None.
Proof.
  unfold Sail.match_memory_trigger_before.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Local Lemma memory_trigger_after_disabled p payload gva :
  Sail.match_memory_trigger_after p payload gva = ST.returnM tt.
Proof.
  unfold Sail.match_memory_trigger_after.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Local Lemma pending_trigger_disabled p :
  Sail.find_highest_priority_pending_trigger p = ST.returnM None.
Proof.
  unfold Sail.find_highest_priority_pending_trigger.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Local Lemma effectivePrivilege_machine_mprv0 access m :
  Sail._get_Mstatus_MPRV m = ('b"0") ->
  Sail.effectivePrivilege access m ST.Machine = ST.returnM ST.Machine.
Proof.
  intro Hmprv. unfold Sail.effectivePrivilege.
  rewrite Hmprv.
  replace (eq_vec ('b"0") ('b"1")) with false by (vm_compute; reflexivity).
  rewrite Bool.andb_false_r. reflexivity.
Qed.

Local Definition sail_r_mstatus : ST.register := ST.R_bitvector_64 ST.mstatus.

Local Lemma is_pmm_applicable_data_machine access :
  (access = ST.Load ST.Data \/ access = ST.Store ST.Data) ->
  Sail.is_pmm_applicable access ST.Machine = ST.returnM true.
Proof.
  intros [-> | ->]; vm_compute; reflexivity.
Qed.

Local Lemma default_access_info_machine_runs base size s ram access :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  Sail._get_Mstatus_MPRV (ST.register_lookup sail_r_mstatus s) = ('b"0") ->
  (access = ST.Load ST.Data \/ access = ST.Store ST.Data) ->
  Sail._get_Seccfg_PMM
    (ST.register_lookup (ST.R_bitvector_64 ST.mseccfg) s) = Z_to_bv 2 0 ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.default_access_info access)
      (s, ram)
      {| ST.AccessInfo_eff_privilege := ST.Machine;
         ST.AccessInfo_pmlen := 0;
         ST.AccessInfo_as_guest := false |}
      (s, ram) tr.
Proof.
  intros Hpriv Hmprv Hacc Hpmm.
  eexists. unfold Sail.default_access_info.
  econstructor; [reflexivity |].
  econstructor; [reflexivity |].
  unfold sail_priv_reg in Hpriv.
  rewrite Hpriv, effectivePrivilege_machine_mprv0 by exact Hmprv.
  rewrite bind_return.
  unfold Sail.get_pmlen.
  rewrite is_pmm_applicable_data_machine by exact Hacc.
  rewrite bind_return. cbn beta iota.
  unfold Sail.get_pmm.
  cbn beta iota.
  econstructor; [reflexivity |].
  cbn beta iota.
  rewrite Hpmm.
  cbn [ST.returnM ST.Defs.returnm Sail.pmm_mode_backwards Sail.pmlen_of_mode].
  cbn beta iota.
  constructor.
Qed.

Local Lemma pm_transform_PA_0 (va : word64) :
  Sail.pm_transform_PA (ST.Virtaddr va) 0 = ST.Virtaddr va.
Proof.
  unfold Sail.pm_transform_PA. f_equal.
  unfold Sail.zero_extend', Operators_mwords.zero_extend, subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx. rewrite !MachineWord.cast_idx_refl.
  change (64 - 0 - 1) with 63.
  change (Z.to_N (63 + 1)) with 64%N.
  unfold Operators_mwords.extz_vec, MachineWord.zero_extend, MachineWord.slice, MachineWord.Z_idx.
  cbn.
  rewrite extract_all.
  apply bv_zero_extend_idemp.
Qed.

Local Lemma transform_effective_address_machine_bare (va : word64) :
  Sail.transform_effective_address (ST.Virtaddr va)
    {| ST.AccessInfo_eff_privilege := ST.Machine;
       ST.AccessInfo_pmlen := 0;
       ST.AccessInfo_as_guest := false |} =
  ST.returnM (ST.Virtaddr va).
Proof.
  unfold Sail.transform_effective_address.
  cbn [ST.AccessInfo_eff_privilege ST.AccessInfo_pmlen].
  rewrite eq_machine_virtual_supervisor, eq_machine_virtual_user.
  cbn [orb].
  rewrite satp_mode_machine.
  cbn beta iota.
  rewrite bind_return.
  cbn beta iota.
  try rewrite eq_machine_machine.
  rewrite eq_bare_bare.
  cbn beta iota.
  rewrite pm_transform_PA_0.
  reflexivity.
Qed.

Local Lemma get_transformed_data_addr_machine_runs base size h s ram rs (imm : mword 12) access (width0 : Z) :
  R_xregs h s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let access_info := {| ST.AccessInfo_eff_privilege := ST.Machine;
                        ST.AccessInfo_pmlen := 0;
                        ST.AccessInfo_as_guest := false |} in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm) access access_info width0)
      (s, ram) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (s, ram) tr.
Proof.
  intros Hx Hpriv access_info va.
  destruct (sail_rX_bits_runs reject_effects s rs) as [tr_rx Hrx].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hrx) as Hrx'.
  eexists. unfold Sail.get_transformed_data_addr, Sail.ext_data_get_addr.
  eapply sail_run_bind.
  { eapply sail_run_bind; [exact Hrx' | constructor]. }
  cbn beta iota.
  eapply sail_run_bind.
  { rewrite transform_effective_address_machine_bare. constructor. }
  cbn beta iota.
  replace (@add_vec 64 (sail_xread s rs) (Sail.sign_extend' 64 imm)) with va.
  2: { unfold va. rewrite <- Hx. reflexivity. }
  constructor.
Qed.

Local Lemma is_vmem_active_machine :
  Sail.is_vmem_active ST.Machine = ST.returnM false.
Proof.
  unfold Sail.is_vmem_active.
  replace (Sail.privLevel_is_virtual ST.Machine) with false by (vm_compute; reflexivity).
  rewrite satp_mode_machine, bind_return.
  replace (Instances.generic_neq ST.Bare ST.Bare) with false by (vm_compute; reflexivity).
  reflexivity.
Qed.

Local Lemma split_on_page_boundary_aligned (va : mword 64) (w : AccessWidth) :
  Z.rem (bv_unsigned va) (width_bytes_Z w) = 0 ->
  (bv_unsigned va + width_bytes_Z w < bv_modulus 64)%Z ->
  Sail.split_on_page_boundary va (width_bytes_Z w) = ST.returnM (width_bytes_Z w, 0).
Proof.
  intros Hrem Hbound.
  unfold Sail.split_on_page_boundary.
  set (page_mask := @update_subrange_vec_dec 64 (Sail.ones 64) (Sail.pagesize_bits - 1) 0
    (Sail.zeros' (12 - 1 - (0 - 1)))).
  assert (Hmask : forall (a : mword 64),
    bv_unsigned (and_vec a page_mask) = (bv_unsigned a / 4096) * 4096).
  { intro a.
    assert (Hpm : page_mask = Z_to_bv 64 (bv_modulus 64 - 4096)).
    { vm_compute. apply bv_eq. reflexivity. }
    rewrite Hpm. unfold and_vec, Operators_mwords.and_vec, MachineWord.and,
      Operators_mwords.word_binop.
    rewrite bv_and_unsigned.
    change (bv_unsigned (Z_to_bv 64 (bv_modulus 64 - 4096))) with (bv_modulus 64 - 4096).
    pose proof (bv_unsigned_in_range 64 a) as Ha.
    apply Z.bits_inj. intro k.
    destruct (Z_lt_ge_dec k 0) as [Hk|Hk]; [now rewrite !Z.testbit_neg_r|].
    rewrite Z.land_spec.
    destruct (Z_lt_ge_dec k 12) as [Hk12|Hk12].
    - replace (Z.testbit (bv_modulus 64 - 4096) k) with false.
      2: { change (bv_modulus 64 - 4096) with ((2^52 - 1) * 2^12).
           rewrite <- Z.shiftl_mul_pow2 by lia.
           rewrite Z.shiftl_spec_low by lia. reflexivity. }
      rewrite andb_false_r. symmetry.
      change 4096 with (2 ^ 12).
      rewrite <- Z.shiftl_mul_pow2 by lia.
      rewrite Z.shiftl_spec_low by lia. reflexivity.
    - destruct (Z_lt_ge_dec k 64) as [Hk64|Hk64].
      + replace (Z.testbit (bv_modulus 64 - 4096) k) with true.
        2: { change (bv_modulus 64 - 4096) with (Z.shiftl (Z.ones 52) 12).
             rewrite Z.shiftl_spec by lia. symmetry. apply Z.ones_spec_low. lia. }
        rewrite andb_true_r. symmetry.
        change 4096 with (2 ^ 12).
        rewrite <- Z.shiftl_mul_pow2 by lia.
        rewrite Z.shiftl_spec by lia.
        try rewrite Z.shiftr_div_pow2 by lia.
        try rewrite Z.div_div by (apply Z.pow_pos_nonneg; lia).
        try rewrite <- Z.pow_add_r by lia.
        replace (12 + (k - 12)) with k by lia.
        try rewrite <- Z.shiftr_div_pow2 by lia.
        try rewrite Z.shiftr_spec by lia.
        try replace (k - 12 + 12) with k by lia.
        reflexivity.
      + assert (Hz1 : Z.testbit (bv_unsigned a) k = false).
        { apply (proj1 (Z.bounded_iff_bits_nonneg' 64 (bv_unsigned a) ltac:(lia)
            ltac:(exact (proj1 Ha)))).
          - split; [exact (proj1 Ha) | exact (proj2 Ha)].
          - lia. }
        assert (Hn2 : 0 <= (bv_unsigned a / 4096) * 4096).
        { pose proof (Z.div_pos (bv_unsigned a) 4096 (proj1 Ha) ltac:(lia)) as Hd.
          nia. }
        assert (Hz2 : Z.testbit ((bv_unsigned a / 4096) * 4096) k = false).
        { apply (proj1 (Z.bounded_iff_bits_nonneg' 64 ((bv_unsigned a / 4096) * 4096)
            ltac:(lia) Hn2)).
          - split.
            + exact Hn2.
            + pose proof (Z.mul_div_le (bv_unsigned a) 4096 ltac:(lia)) as Hle.
              assert (Hb : bv_unsigned a < 2 ^ 64) by exact (proj2 Ha).
              nia.
          - lia. }
        now rewrite Hz1, Hz2. }
  assert (Heq : eq_vec (and_vec va page_mask)
    (and_vec (sub_vec_int (add_vec_int va (width_bytes_Z w)) 1) page_mask) = true).
  { apply eq_vec_true_iff, bv_eq. rewrite !Hmask.
    assert (Hsub : bv_unsigned (sub_vec_int (add_vec_int va (width_bytes_Z w)) 1) =
      bv_unsigned va + width_bytes_Z w - 1).
    { unfold sub_vec_int, add_vec_int, Operators_mwords.sub_vec_int, Operators_mwords.add_vec_int,
        sub_vec, add_vec, Operators_mwords.sub_vec, Operators_mwords.add_vec,
        Operators_mwords.word_binop, MachineWord.sub, MachineWord.add, mword_of_int.
      rewrite bv_sub_unsigned, bv_add_unsigned.
      unfold MachineWord.Z_to_word.
      assert (Hwn : 0 <= width_bytes_Z w).
      { clear Hbound. destruct w; cbv [width_bytes_Z width_bytes]; lia. }
      assert (Hwo : 1 <= width_bytes_Z w).
      { clear Hbound. destruct w; cbv [width_bytes_Z width_bytes]; lia. }
      assert (Hwlt : width_bytes_Z w < bv_modulus 64).
      { eapply Z.le_lt_trans; [|exact Hbound].
        pose proof (bv_unsigned_in_range 64 va) as Hr.
        assert (Ha : 0 <= bv_unsigned va) by exact (proj1 Hr).
        clear Hr Hbound. lia. }
      assert (H1lt : 1 < bv_modulus 64).
      { eapply Z.le_lt_trans; [|exact Hwlt]. exact Hwo. }
      assert (Hw_bv : bv_unsigned (Z_to_bv (MachineWord.Z_idx 64) (width_bytes_Z w)) =
        width_bytes_Z w).
      { apply Z_to_bv_small.
        change (bv_modulus (MachineWord.Z_idx 64)) with (bv_modulus 64).
        split; [exact Hwn | exact Hwlt]. }
      assert (H1_bv : bv_unsigned (Z_to_bv (MachineWord.Z_idx 64) 1) = 1).
      { apply Z_to_bv_small.
        change (bv_modulus (MachineWord.Z_idx 64)) with (bv_modulus 64).
        split; [exact Z.le_0_1 | exact H1lt]. }
      rewrite Hw_bv, H1_bv.
      rewrite (bv_wrap_small (MachineWord.Z_idx 64)
        (bv_unsigned va + width_bytes_Z w)) by
        (change (bv_modulus (MachineWord.Z_idx 64)) with (bv_modulus 64);
         split;
         [ pose proof (bv_unsigned_in_range 64 va) as Hr;
           assert (Ha : 0 <= bv_unsigned va) by exact (proj1 Hr);
           clear Hr Hbound; lia
         | exact Hbound ]).
      rewrite bv_wrap_small by
        (change (bv_modulus (MachineWord.Z_idx 64)) with (bv_modulus 64);
         split;
         [ pose proof (bv_unsigned_in_range 64 va) as Hr;
           assert (Ha : 0 <= bv_unsigned va) by exact (proj1 Hr);
           clear Hr Hbound; lia
         | eapply Z.lt_trans; [|exact Hbound];
           clear Hbound; lia ]).
      reflexivity. }
    rewrite Hsub.
    pose proof (bv_unsigned_in_range 64 va) as Hva.
    assert (Hmod : bv_unsigned va `mod` width_bytes_Z w = 0).
    { pose proof (Z.quot_rem' (bv_unsigned va) (width_bytes_Z w)) as Hqr.
      rewrite Hrem, Z.add_0_r in Hqr.
      rewrite Hqr, Z.mul_comm, Z_mod_mult. reflexivity. }
    pose proof (Z.div_mod (bv_unsigned va) 4096 ltac:(lia)) as H4096.
    pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)) as Hb4096.
    assert (Hrem4096 : (bv_unsigned va `mod` 4096) `mod` width_bytes_Z w = 0).
    { replace (bv_unsigned va `mod` 4096) with (bv_unsigned va - (bv_unsigned va / 4096) * 4096) by lia.
      replace 4096 with ((4096 / width_bytes_Z w) * width_bytes_Z w) by (destruct w; reflexivity).
      rewrite Z.mul_assoc, <- Z.add_opp_r, <- Z.mul_opp_l.
      rewrite Z_mod_plus_full. exact Hmod. }
    assert (Hlt4096 : bv_unsigned va `mod` 4096 + width_bytes_Z w - 1 < 4096).
    { clear Hbound Hva.
      pose proof (Z.div_mod (bv_unsigned va `mod` 4096) (width_bytes_Z w) ltac:(destruct w; cbv [width_bytes_Z width_bytes]; lia)) as Hd.
      rewrite Hrem4096, Z.add_0_r in Hd.
      assert (Hdiv4096 : 4096 = (4096 / width_bytes_Z w) * width_bytes_Z w) by (destruct w; reflexivity).
      assert (Hwpos : 0 < width_bytes_Z w) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
      assert (Hltq : bv_unsigned va `mod` 4096 / width_bytes_Z w < 4096 / width_bytes_Z w).
      { apply Zdiv_lt_upper_bound; [exact Hwpos |].
        rewrite <- Hdiv4096. exact (proj2 Hb4096). }
      nia. }
    assert (Hwone : 1 <= width_bytes_Z w).
    { clear Hbound Hva. destruct w; cbv [width_bytes_Z width_bytes]; lia. }
    replace (bv_unsigned va + width_bytes_Z w - 1)
      with ((bv_unsigned va / 4096) * 4096 + (bv_unsigned va `mod` 4096 + width_bytes_Z w - 1)) by lia.
    rewrite Z.div_add_l by (vm_compute; discriminate).
    rewrite (Z.div_small (bv_unsigned va `mod` 4096 + width_bytes_Z w - 1) 4096)
      by (split;
          [ clear Hbound Hva; lia
          | exact Hlt4096 ]).
    rewrite Z.add_0_r. reflexivity. }
  rewrite Heq. reflexivity.
Qed.

Local Ltac solve_payload_bound Hb :=
  lazymatch type of Hb with
  | 0 <= ?x < ?hi =>
      let n := eval vm_compute in hi in
      change (0 <= x < n) in Hb
  end;
  lazymatch goal with
  | |- 0 <= ?x < ?hi =>
      let n := eval vm_compute in hi in
      change (0 <= x < n); lia
  end.

Local Lemma extend_value_agrees w signed (ram : RamState) (va : paddr) :
  (w = W8 -> signed = true) ->
  Sail.extend_value (negb signed) (sail_plain_ram_payload ram va w) =
  (if signed then le_bytes_to_sext64 w (mem_read_bytes ram va (width_bytes w))
   else le_bytes_to_word64 (mem_read_bytes ram va (width_bytes w))).
Proof.
  intro Hw.
  unfold Sail.extend_value, sail_plain_ram_payload, le_bytes_to_sext64, le_bytes_to_word64.
  pose proof (little_endian_to_bv_bound 8 (mem_read_bytes ram va (width_bytes w))) as Hb.
  change (length (mem_read_bytes ram va (width_bytes w))) with
    (@length byte (mem_read_bytes ram va (width_bytes w))) in Hb.
  rewrite length_mem_read_bytes in Hb.
  destruct w, signed; cbv [negb width_bytes width_bytes_Z] in *.
  all: try (exfalso; specialize (Hw eq_refl); discriminate Hw).
  - apply bv_eq. unfold Sail.sign_extend', Operators_mwords.sign_extend, Operators_mwords.exts_vec, MachineWord.sign_extend.
    rewrite bv_sign_extend_unsigned; reflexivity.
  - apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend, Operators_mwords.extz_vec, MachineWord.zero_extend.
    rewrite bv_zero_extend_unsigned by (vm_compute; discriminate).
    rewrite !Z_to_bv_small by solve_payload_bound Hb. reflexivity.
  - apply bv_eq. unfold Sail.sign_extend', Operators_mwords.sign_extend, Operators_mwords.exts_vec, MachineWord.sign_extend.
    rewrite bv_sign_extend_unsigned; reflexivity.
  - apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend, Operators_mwords.extz_vec, MachineWord.zero_extend.
    rewrite bv_zero_extend_unsigned by (vm_compute; discriminate).
    rewrite !Z_to_bv_small by solve_payload_bound Hb. reflexivity.
  - apply bv_eq. unfold Sail.sign_extend', Operators_mwords.sign_extend, Operators_mwords.exts_vec, MachineWord.sign_extend.
    rewrite bv_sign_extend_unsigned; reflexivity.
  - apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend, Operators_mwords.extz_vec, MachineWord.zero_extend.
    rewrite bv_zero_extend_unsigned by (vm_compute; discriminate).
    rewrite !Z_to_bv_small by solve_payload_bound Hb. reflexivity.
  - unfold Sail.sign_extend', Operators_mwords.sign_extend, Operators_mwords.exts_vec, MachineWord.sign_extend.
    apply bv_sign_extend_idemp.
Qed.

Local Lemma apply_ram_write_agrees ram va w (v : word64) :
  apply_ram_write ram (va, w, Z_to_bv 64 (bv_unsigned (@subrange_vec_dec 64 v (width_bytes_Z w * 8 - 1) 0))) =
  mem_write_bytes ram va (word_to_le_bytes w v).
Proof.
  unfold apply_ram_write. f_equal. unfold word_to_le_bytes.
  assert (Hlow : bv_unsigned (Z_to_bv 64 (bv_unsigned (@subrange_vec_dec 64 v (width_bytes_Z w * 8 - 1) 0))) =
    bv_unsigned v `mod` 2 ^ (width_bytes_Z w * 8)).
  { destruct w; cbv [width_bytes_Z width_bytes Z.mul Z.sub];
      unfold subrange_vec_dec; rewrite !autocast_refl;
      unfold to_word_idx; rewrite !MachineWord.cast_idx_refl.
    all: lazymatch goal with
    | |- bv_unsigned (Z_to_bv 64 (bv_unsigned ?slice)) = ?rhs =>
      let n := type of slice in
      lazymatch n with
      | MachineWord.word ?l =>
        let bits := eval vm_compute in l in
        change (bv_unsigned (Z_to_bv 64 (bv_unsigned (bv_extract 0 bits v))) = rhs)
      end
    end.
    all: rewrite Z_to_bv_small;
      [ rewrite bv_extract_0_unsigned; reflexivity
      | lazymatch goal with
        | |- 0 <= bv_unsigned ?b < _ =>
          let Hb := fresh in
          pose proof (bv_unsigned_in_range _ b) as Hb;
          solve_payload_bound Hb
        end ]. }
  rewrite Hlow.
  (* Re-encoding the assembled bytes keeps exactly the low-width payload. *)
  assert (Hw : 0 <= width_bytes_Z w) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
  pose proof (bv_to_little_endian_to_bv (width_bytes_Z w) 8
    (bv_to_little_endian (width_bytes_Z w) 8 (bv_unsigned v))) as Hbytes.
  rewrite little_endian_to_bv_to_little_endian in Hbytes by exact Hw.
  apply Hbytes. rewrite length_bv_to_little_endian by exact Hw. now rewrite Z2Nat.id.
Qed.

Record sail_bare_machine_mem_ok (s : ST.regstate) (pa : paddr) (w : AccessWidth)
    (is_write : bool) : Prop := {
  mem_ok_priv_machine : ST.register_lookup sail_priv_reg s = ST.Machine;
  mem_ok_mprv0 : Sail._get_Mstatus_MPRV (ST.register_lookup sail_r_mstatus s) = ('b"0");
  mem_ok_pmm_off :
    Sail._get_Seccfg_PMM
      (ST.register_lookup (ST.R_bitvector_64 ST.mseccfg) s) = Z_to_bv 2 0;
  mem_ok_no_htif : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None;
  mem_ok_above_clint :
    bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa + width_bytes_Z w;
  mem_ok_above_sig :
    bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa + width_bytes_Z w;
  mem_ok_pma : exists r,
    Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
      (ST.Physaddr pa) (width_bytes_Z w) = Some r /\
    (if is_write then ST.PMA_writable (ST.PMA_Region_attributes r)
     else ST.PMA_readable (ST.PMA_Region_attributes r)) = true;
  mem_ok_pmp_off : forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0
}.

Theorem sail_execute_load_bare_aligned base size h s ram imm rs rd signed w :
  (w = W8 -> signed = true) ->
  R_xregs h s ->
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  range_contains base size va w = true ->
  (bv_unsigned va + width_bytes_Z w < bv_modulus 64)%Z ->
  Z.rem (bv_unsigned va) (width_bytes_Z w) = 0 ->
  sail_bare_machine_mem_ok s va w false ->
  let bytes := mem_read_bytes ram va (width_bytes w) in
  let v := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) (negb signed) (width_bytes_Z w))
      (s, ram) Sail.RETIRE_SUCCESS (sail_xwrite s rd v, ram) tr.
Proof.
  intros Hw Hx va Hrange Hbound Hrem [Hpriv Hmprv Hpmm Hhtif Hclint Hsig (r & Hmatch & Hread) Hpmp] bytes v.
  assert (Hleb : Z.leb (width_bytes_Z w) Sail.xlen_bytes = true) by (destruct w; reflexivity).
  destruct (default_access_info_machine_runs base size s ram (ST.Load ST.Data)
    Hpriv Hmprv (or_introl eq_refl) Hpmm) as [tai Hai].
  destruct (get_transformed_data_addr_machine_runs base size h s ram rs imm (ST.Load ST.Data)
    (width_bytes_Z w) Hx Hpriv) as [tva Hva].
  fold va in Hva.
  destruct (translateAddr_machine_bare_access_runs base size (ST.Load ST.Data) s ram va eq_refl)
    as [ttr Htr].
  destruct (sail_mem_read_bare_machine base size s ram va w r
    Hrange Hrem Hclint Hsig Hhtif Hmatch Hread Hpmp) as [trd Hrd].
  destruct (sail_wX_bits_runs reject_effects s rd v) as [twx Hwx].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hwx) as Hwx'.
  eexists. unfold Sail.execute_LOAD.
  rewrite Hleb. cbn [ST.Defs.assert_exp']. rewrite bind_return_defs.
  eapply sail_run_bind.
  { unfold Sail.vmem_read. eapply sail_run_bind; [exact Hai |].
    unfold Sail.vmem_read_explicit.
    eapply run_lift_then_catch; [intros; reflexivity | exact Hva |].
    cbn beta iota zeta. rewrite mr_bind_return.
    eapply run_lift_then_catch; [intros; reflexivity | |].
    { unfold Sail.vmem_read_addr.
      replace (Bool.eqb false (Sail.is_load_reserved (ST.Load ST.Data))) with true by (vm_compute; reflexivity).
      rewrite assert_exp_true_returns_defs.
      try rewrite mr_seq_return_defs.
      try rewrite mr_bind_return_defs.
      eapply run_lift_then_catch; [intros; reflexivity | econstructor; [reflexivity | constructor] |].
      try rewrite memory_trigger_before_disabled, mr_lift_return_defs, mr_bind_return_defs.
      cbn beta iota zeta.
      replace (Sail.is_aligned_vaddr (ST.Virtaddr va) (width_bytes_Z w)) with true.
      2: { unfold Sail.is_aligned_vaddr. change (if 64 =? 32 then 34 else 64) with 64.
           rewrite uint_bv_unsigned64, Hrem. reflexivity. }
      cbn [ST.not]. try rewrite mr_seq_return_defs.
      rewrite split_on_page_boundary_aligned by assumption.
      try rewrite mr_lift_return_defs, mr_bind_return_defs.
      cbn beta iota zeta.
      unfold ST.Defs.and_boolM.
      eapply run_lift_then_catch2; [intros; reflexivity |
        try rewrite is_vmem_active_machine; constructor |].
      cbn beta iota zeta. try rewrite mr_bind_returnm_defs.
      cbn beta iota zeta.
      change (andb false (Z.gtb 0 0 && true)) with false.
      try rewrite Z.sub_0_r.
      cbn [ST.Defs.foreach_ZM_up ST.Defs.foreach_ZM_up' Z.sub Z.abs_nat Pos.to_nat Pos.iter_op Nat.add].
      cbn [Z.leb Sail.sys_misaligned_order_decreasing].
      try rewrite Z.gtb_ltb, (proj2 (Z.ltb_lt 0 (width_bytes_Z w))) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
      try rewrite add_addr_zero.
      replace (Instances.generic_neq ST.Bare ST.Bare) with false by (vm_compute; reflexivity).
      cbn beta iota.
      assert (Hst : forall A B E (a : A) (k : A -> Defs.monad E B),
        ST.Defs.bind (Defs.returnm (E := E) a) k = k a) by reflexivity.
      rewrite Hst.
      replace (0 <=? 1) with true by (vm_compute; reflexivity).
      replace (0 =? 1) with false by (vm_compute; reflexivity).
      replace (width_bytes_Z w >? 0) with true by (destruct w; reflexivity).
      cbn beta iota.
      cbn [Sail.bits_of_virtaddr]. rewrite add_addr_zero.
      eapply run_lift_then_catch3; [intros; reflexivity | |].
      { unfold Sail.translate_and_read_value. cbn [ST.AccessInfo_eff_privilege].
        eapply sail_run_bind; [exact Htr |].
        cbn beta iota. eapply sail_run_bind; [exact Hrd |].
        cbn beta iota. constructor. }
      cbn beta iota zeta.
      rewrite mr_seq_return_defs, Z.add_0_l, sail_update_full_width.
      rewrite mr_bind_return.
      change (0 + 1) with 1.
      change (Z.abs_nat (0 - 1)) with 1%nat.
      unfold Defs.foreach_ZM_up' at 1.
      cbn beta iota zeta.
      rewrite Z.sub_diag.
      change (0 >? 0) with false.
      cbn beta iota zeta.
      repeat first [rewrite mr_bind_return_defs | rewrite mr_bind_returnm_defs | rewrite Hst].
      eapply run_lift_then_catch; [intros; reflexivity | econstructor; [reflexivity | constructor] |].
      rewrite memory_trigger_after_disabled, mr_lift_return_defs, mr_seq_return_defs.
      constructor. }
    cbn beta iota zeta. constructor. }
  cbn beta iota zeta.
  rewrite extend_value_agrees by exact Hw. fold bytes v.
  eapply sail_run_bind; [exact Hwx' |].
  constructor.
Qed.

Local Lemma bv_unsigned_cast_Z_mword {m n : Z} (e : m = n) (x : mword m) :
  bv_unsigned (cast_Z x e) = bv_unsigned x.
Proof. subst. rewrite cast_Z_refl. reflexivity. Qed.

Theorem sail_execute_store_bare_aligned base size h s ram imm rs1 rs2 w :
  R_xregs h s ->
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  range_contains base size va w = true ->
  (bv_unsigned va + width_bytes_Z w < bv_modulus 64)%Z ->
  Z.rem (bv_unsigned va) (width_bytes_Z w) = 0 ->
  sail_bare_machine_mem_ok s va w true ->
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  exists tr,
    sail_run (registers_and_ram base size)
      (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1) (width_bytes_Z w))
      (s, ram) Sail.RETIRE_SUCCESS (s, mem_write_bytes ram va bytes) tr.
Proof.
  intros Hx va Hrange Hbound Hrem [Hpriv Hmprv Hpmm Hhtif Hclint Hsig (r & Hmatch & Hwrite) Hpmp] bytes.
  assert (Hleb : Z.leb (width_bytes_Z w) Sail.xlen_bytes = true) by (destruct w; reflexivity).
  destruct (sail_rX_bits_runs reject_effects s rs2) as [trx2 Hrx2].
  pose proof (register_run_embeds_into_ram base size ram _ _ _ _ _ _ Hrx2) as Hrx2'.
  destruct (default_access_info_machine_runs base size s ram (ST.Store ST.Data)
    Hpriv Hmprv (or_intror eq_refl) Hpmm) as [tai Hai].
  destruct (get_transformed_data_addr_machine_runs base size h s ram rs1 imm (ST.Store ST.Data)
    (width_bytes_Z w) Hx Hpriv) as [tva Hva].
  fold va in Hva.
  destruct (translateAddr_machine_bare_access_runs base size (ST.Store ST.Data) s ram va eq_refl)
    as [ttr Htr].
  destruct (sail_mem_write_ea_bare_machine base size s ram va w r
    Hrange Hrem Hclint Hsig Hhtif Hmatch Hwrite Hpmp) as [tea Hea].
  set (wval := @subrange_vec_dec 64 (read_xreg h rs2) (width_bytes_Z w * 8 - 1) 0).
  assert (Heq : width_bytes_Z w * 8 - 1 - 0 + 1 = 8 * width_bytes_Z w) by ring.
  set (wval8 := (autocast (T := mword)
    (@subrange_vec_dec 64 (read_xreg h rs2) (width_bytes_Z w * 8 - 1) 0) :
    mword (8 * width_bytes_Z w))).
  destruct (sail_mem_write_value_bare_machine base size s ram va w wval8 r
    Hrange Hrem Hclint Hsig Hhtif Hmatch Hwrite Hpmp) as [twv Hwv].
  eexists. unfold Sail.execute_STORE.
  rewrite Hleb. cbn [ST.Defs.assert_exp']. rewrite bind_return_defs.
  eapply sail_run_bind; [exact Hrx2' |].
  try rewrite Hx. try rewrite <- Hx.
  eapply sail_run_bind.
  { unfold Sail.vmem_write.
    eapply sail_run_bind; [exact (ram_reads_embeds_into_ram _ _ _ _ _ _ _ _ Hai) |].
    unfold Sail.vmem_write_explicit.
    eapply run_lift_then_catch; [intros; reflexivity | exact (ram_reads_embeds_into_ram _ _ _ _ _ _ _ _ Hva) |].
    cbn beta iota zeta. rewrite mr_bind_return.
    eapply run_lift_then_catch; [intros; reflexivity | |].
    { unfold Sail.vmem_write_addr.
      replace (Bool.eqb false (Sail.is_store_conditional (ST.Store ST.Data))) with true by (vm_compute; reflexivity).
      rewrite assert_exp_true_returns_defs.
      try rewrite mr_seq_return_defs.
      try rewrite mr_bind_return_defs.
      eapply run_lift_then_catch; [intros; reflexivity | econstructor; [reflexivity | constructor] |].
      rewrite memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
      cbn beta iota zeta.
      replace (Sail.is_aligned_vaddr (ST.Virtaddr va) (width_bytes_Z w)) with true.
      2: { unfold Sail.is_aligned_vaddr. change (if 64 =? 32 then 34 else 64) with 64.
           rewrite uint_bv_unsigned64, Hrem. reflexivity. }
      cbn [ST.not]. rewrite mr_seq_return.
      rewrite split_on_page_boundary_aligned by assumption.
      rewrite mr_lift_return, mr_bind_return.
      cbn beta iota zeta.
      unfold ST.Defs.and_boolM.
      eapply run_lift_then_catch2; [intros; reflexivity |
        try rewrite is_vmem_active_machine; constructor |].
      try rewrite mr_bind_returnm_defs.
      cbn beta iota zeta.
      change (andb false (Z.gtb 0 0 && true)) with false.
      try rewrite Z.sub_0_r.
      cbn [ST.Defs.foreach_ZM_up ST.Defs.foreach_ZM_up' Z.sub Z.abs_nat Pos.to_nat Pos.iter_op Nat.add].
      cbn [Z.leb Sail.sys_misaligned_order_decreasing].
      try rewrite Z.gtb_ltb, (proj2 (Z.ltb_lt 0 (width_bytes_Z w))) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
      try rewrite add_addr_zero.
      replace (Instances.generic_neq ST.Bare ST.Bare) with false by (vm_compute; reflexivity).
      cbn beta iota.
      assert (Hst : forall A B E (a : A) (k : A -> Defs.monad E B),
        ST.Defs.bind (Defs.returnm (E := E) a) k = k a) by reflexivity.
      rewrite Hst.
      replace (0 <=? 1) with true by (vm_compute; reflexivity).
      replace (0 =? 1) with false by (vm_compute; reflexivity).
      replace (width_bytes_Z w >? 0) with true by (destruct w; reflexivity).
      cbn beta iota.
      cbn [Sail.bits_of_virtaddr]. try rewrite add_addr_zero.
      eapply run_lift_then_catch3; [intros; reflexivity | |].
      { unfold Sail.translate_and_write_value. cbn [ST.AccessInfo_eff_privilege].
        eapply sail_run_bind; [exact (ram_reads_embeds_into_ram _ _ _ _ _ _ _ _ Htr) |].
        cbn beta iota. rewrite and_boolM_false, bind_return.
        cbn beta iota. eapply sail_run_bind; [exact Hea |].
        cbn beta iota. fold wval8.
        replace (8 * (0 + width_bytes_Z w) - 1) with (8 * 1 * width_bytes_Z w - 1) by lia.
        replace (8 * 0) with 0 by lia.
        rewrite (sail_subrange_full_width w wval8).
        eapply sail_run_bind; [exact Hwv |].
        cbn beta. constructor. }
      cbn beta iota zeta.
      try rewrite mr_seq_return_defs.
      try rewrite Z.add_0_l.
      try rewrite sail_update_full_width.
      try rewrite mr_bind_return.
      change (0 + 1) with 1.
      change (Z.abs_nat (0 - 1)) with 1%nat.
      unfold Defs.foreach_ZM_up' at 1.
      cbn beta iota zeta.
      rewrite Z.sub_diag.
      change (0 >? 0) with false.
      cbn beta iota zeta.
      repeat first [rewrite mr_bind_return_defs | rewrite mr_bind_returnm_defs | rewrite Hst].
      replace (1 + 1 <=? 1) with false by (vm_compute; reflexivity).
      cbn beta iota.
      repeat first [rewrite mr_bind_return_defs | rewrite mr_bind_returnm_defs | rewrite Hst].
      replace (1 <=? 1) with true by (vm_compute; reflexivity).
      replace (1 =? 1) with true by (vm_compute; reflexivity).
      cbn beta iota.
      replace (0 >? 0) with false by reflexivity.
      cbn beta iota.
      repeat first [rewrite mr_bind_return_defs | rewrite mr_bind_returnm_defs | rewrite Hst].
      constructor. }
    cbn beta iota zeta. constructor. }
  cbn beta iota zeta.
  unfold wval8.
  rewrite (autocast_eq (T := mword) wval Heq).
  rewrite bv_unsigned_cast_Z_mword.
  unfold wval.
  rewrite apply_ram_write_agrees. fold bytes. constructor.
Qed.



Local Ltac active_step H :=
  eapply run_lift_then_catch; [intros; reflexivity | exact H | cbn beta iota zeta].

Local Ltac active_reg :=
  eapply run_lift_then_catch; [intros; reflexivity |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Definition active_load_body_state s ram va w (signed : bool) rd :=
  let bytes := mem_read_bytes ram va (width_bytes w) in
  let v := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
  sail_xwrite (put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4)) rd v.

Definition active_load_instruction_info s w signed imm rs rd reentrant : ST.instr_info :=
  let ins := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, negb signed, width_bytes_Z w) in
  {| ST.instr_info_fetch_privilege := ST.register_lookup sail_priv_reg s;
     ST.instr_info_fetch_trigger_reentrance := reentrant;
     ST.instr_info_fetched_instruction := ins;
     ST.instr_info_executed_instruction := Some ins;
     ST.instr_info_instbits := @Sail.zero_extend' 32 32 (encode_load w signed imm rs rd);
     ST.instr_info_compressed := false |}.

Theorem sail_run_hart_active_load base size h s ram step_no w signed imm rs rd reentrant
    t_irq t_reenter t_fetch :
  (w = W8 -> signed = true) ->
  R_xregs h s ->
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  range_contains base size va w = true ->
  (bv_unsigned va + width_bytes_Z w < bv_modulus 64)%Z ->
  Z.rem (bv_unsigned va) (width_bytes_Z w) = 0 ->
  sail_bare_machine_mem_ok s va w false ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_Base (encode_load w signed imm rs rd)) (s, ram) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute (ST.Retire_Success tt, active_load_instruction_info s w signed imm rs rd reentrant))
    (active_load_body_state s ram va w signed rd, ram) tr.
Proof.
  intros Hw Hx va Hrange Hbound Hrem Hmem Hirq Hreenter Hfetch Help.
  assert (Hlanding : exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.is_landing_pad_expected tt) (s, ram) false (s, ram) tr).
  { eexists. unfold Sail.is_landing_pad_expected.
    econstructor; [reflexivity |]. cbn beta. rewrite Help. constructor. }
  destruct Hlanding as [tlp Hlp].
  set (s_pc := put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4)).
  assert (Hx_pc : R_xregs h s_pc).
  { intro r. unfold s_pc. rewrite nextpc_write_preserves_xread. apply Hx. }
  assert (Hmem_pc : sail_bare_machine_mem_ok s_pc va w false).
  { destruct Hmem. constructor; unfold s_pc, put_sail_nextpc;
      rewrite ?register_lookup_set_other by reflexivity; assumption. }
  destruct (sail_execute_load_bare_aligned base size h s_pc ram imm rs rd signed w
    Hw Hx_pc Hrange Hbound Hrem Hmem_pc) as [tex Hexec].
  unfold Sail.run_hart_active.
  eexists.
  active_reg.
  rewrite pending_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_reg. active_step Hirq.
  try rewrite mr_seq_return.
  active_reg. active_reg. unfold Sail.inVirtualPrivilege.
  active_reg.
  rewrite memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_reg. active_step Hreenter. active_step Hfetch.
  cbn [Sail.ext_fetch_hook Sail.sail_instr_announce Sail.fetch_callback].
  active_reg. active_reg. active_reg.
  unfold Sail.inVirtualPrivilege. active_reg.
  rewrite memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  rewrite (sail_decode_load w signed imm rs rd Hw), mr_lift_return, mr_bind_return.
  cbn [Sail.get_config_print_instr]. repeat rewrite mr_seq_return.
  unfold ST.Defs.and_boolM.
  eapply run_lift_then_catch2; [intros; reflexivity | exact Hlp |].
  cbn beta iota zeta. rewrite mr_bind_returnm.
  active_reg.
  eapply run_lift_then_catch2; [intros; reflexivity | |].
  { econstructor; [reflexivity | constructor]. }
  cbn beta iota zeta.
  cbn [Sail.execute].
  active_step Hexec. constructor.
Qed.

Definition active_store_body_state s :=
  put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4).

Definition active_store_instruction_info s w imm rs1 rs2 reentrant : ST.instr_info :=
  let ins := ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w) in
  {| ST.instr_info_fetch_privilege := ST.register_lookup sail_priv_reg s;
     ST.instr_info_fetch_trigger_reentrance := reentrant;
     ST.instr_info_fetched_instruction := ins;
     ST.instr_info_executed_instruction := Some ins;
     ST.instr_info_instbits := @Sail.zero_extend' 32 32 (encode_store w imm rs1 rs2);
     ST.instr_info_compressed := false |}.

Theorem sail_run_hart_active_store base size h s ram step_no w imm rs1 rs2 reentrant
    t_irq t_reenter t_fetch :
  R_xregs h s ->
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  range_contains base size va w = true ->
  (bv_unsigned va + width_bytes_Z w < bv_modulus 64)%Z ->
  Z.rem (bv_unsigned va) (width_bytes_Z w) = 0 ->
  sail_bare_machine_mem_ok s va w true ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_Base (encode_store w imm rs1 rs2)) (s, ram) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  let ram' := mem_write_bytes ram va (word_to_le_bytes w (read_xreg h rs2)) in
  exists tr, sail_run (registers_and_ram base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute (ST.Retire_Success tt, active_store_instruction_info s w imm rs1 rs2 reentrant))
    (active_store_body_state s, ram') tr.
Proof.
  intros Hx va Hrange Hbound Hrem Hmem Hirq Hreenter Hfetch Help ram'.
  assert (Hlanding : exists tr, sail_run (registers_and_ram base size)
    (Sail.is_landing_pad_expected tt) (s, ram) false (s, ram) tr).
  { eexists. unfold Sail.is_landing_pad_expected.
    econstructor; [reflexivity |]. cbn beta. rewrite Help. constructor. }
  destruct Hlanding as [tlp Hlp].
  set (s_pc := active_store_body_state s).
  assert (Hx_pc : R_xregs h s_pc).
  { intro r. unfold s_pc, active_store_body_state. rewrite nextpc_write_preserves_xread. apply Hx. }
  assert (Hmem_pc : sail_bare_machine_mem_ok s_pc va w true).
  { destruct Hmem. constructor; unfold s_pc, active_store_body_state, put_sail_nextpc;
      rewrite ?register_lookup_set_other by reflexivity; assumption. }
  destruct (sail_execute_store_bare_aligned base size h s_pc ram imm rs1 rs2 w
    Hx_pc Hrange Hbound Hrem Hmem_pc) as [tex Hexec].
  unfold Sail.run_hart_active.
  eexists.
  active_reg.
  rewrite pending_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_reg. active_step (ram_reads_embeds_into_ram _ _ _ _ _ _ _ _ Hirq).
  try rewrite mr_seq_return.
  active_reg. active_reg. unfold Sail.inVirtualPrivilege.
  active_reg.
  rewrite memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_reg. active_step (ram_reads_embeds_into_ram _ _ _ _ _ _ _ _ Hreenter).
  active_step (ram_reads_embeds_into_ram _ _ _ _ _ _ _ _ Hfetch).
  cbn [Sail.ext_fetch_hook Sail.sail_instr_announce Sail.fetch_callback].
  active_reg. active_reg. active_reg.
  unfold Sail.inVirtualPrivilege. active_reg.
  rewrite memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  rewrite (sail_decode_store w imm rs1 rs2), mr_lift_return, mr_bind_return.
  cbn [Sail.get_config_print_instr]. repeat rewrite mr_seq_return.
  unfold ST.Defs.and_boolM.
  eapply run_lift_then_catch2; [intros; reflexivity | exact Hlp |].
  cbn beta iota zeta. rewrite mr_bind_returnm.
  active_reg.
  eapply run_lift_then_catch2; [intros; reflexivity | |].
  { econstructor; [reflexivity | constructor]. }
  cbn beta iota zeta.
  cbn [Sail.execute].
  active_step Hexec. constructor.
Qed.

(* ========================================================================= *)
(* Part 5: End-to-End Bare Aligned Load and Store Macro Composition          *)
(* ========================================================================= *)

Local Lemma quiescent_irq_preserves_initial h s :
  R_opimm_initial h s -> R_opimm_initial h (quiescent_irq_state s).
Proof.
  intros [Hp Hx Hc Hinh Hcy Hir Ha Ht Hl].
  constructor.
  - unfold R_pc, sail_pc, quiescent_irq_state in *. now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - intro r. unfold sail_xread, quiescent_irq_state.
    destruct (sail_xreg r) as [xr|] eqn:Hxr.
    2: { apply (proj1 (sail_xreg_none r)) in Hxr.
         unfold read_xreg. rewrite bool_decide_true by exact Hxr. reflexivity. }
    pose proof (sail_xreg_ordinal_range r xr Hxr) as Hrange.
    rewrite SailIrqUpdate.update_mip_state_lookup_other.
    + specialize (Hx r). unfold sail_xread in Hx. rewrite Hxr in Hx. exact Hx.
    + cbn [SailIrqUpdate.r_mip ST.register_beq]. apply Z.eqb_neq.
      lazymatch goal with
      | |- ?ord <> ?dst =>
        let n := eval vm_compute in dst in change (ord <> n); lia
      end.
  - unfold R_counters, quiescent_irq_state in *. now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold R_counter_inhibit, quiescent_irq_state in *. now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
Qed.

Local Lemma quiescent_and_sample_preserve_mem_ok s pa w is_write :
  sail_bare_machine_mem_ok s pa w is_write ->
  sail_bare_machine_mem_ok (sample_retirement_state (quiescent_irq_state s)) pa w is_write.
Proof.
  intros [Hp Hm Hpmm Hh Hc Hs Hpma Hpmp].
  constructor;
    rewrite ?sample_retirement_lookup_other, ?SailIrqUpdate.update_mip_state_lookup_other
      by (vm_compute; reflexivity);
    unfold sample_retirement_state, quiescent_irq_state;
    assumption.
Qed.

Local Lemma active_load_body_lookup q s ram va w signed rd :
  ST.register_beq q sail_nextpc_reg = false ->
  (forall x, sail_xreg rd = Some x -> ST.register_beq q (ST.R_bitvector_64 x) = false) ->
  ST.register_lookup q (active_load_body_state s ram va w signed rd) = ST.register_lookup q s.
Proof.
  intros Hpc Hx. unfold active_load_body_state, put_sail_nextpc.
  rewrite sail_xwrite_lookup_other by exact Hx.
  now apply register_lookup_set_other.
Qed.

Local Ltac solve_mem_frame :=
  first [reflexivity |
    let x := fresh "x" in let Hord := fresh "Hord" in
    intros x Hord; apply sail_xreg_ordinal_range in Hord;
    cbn [sail_mtime_reg sail_mcycle_reg sail_minstret_reg sail_minstret_increment_reg
         sail_mcountinhibit_reg sail_priv_reg ST.register_beq];
    first [reflexivity |
      apply Z.eqb_neq;
      lazymatch goal with
      | |- ?dst <> ?ord =>
        let n := eval vm_compute in dst in change (n <> ord); lia
      end]].

Theorem load_bare_quiescent_macro `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait w signed imm rs rd :
  (w = W8 -> signed = true) ->
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_load w signed imm rs rd in
  ram_word32 ram pc = word ->
  bv_bit pc 0 = false ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccLoad) = false ->
  ram_permission cfg (hart_csr h) (hart_priv h) AccLoad (va, w) ->
  range_contains base size va w = true ->
  (bv_unsigned va + width_bytes_Z w < bv_modulus 64)%Z ->
  Z.rem (bv_unsigned va) (width_bytes_Z w) = 0 ->
  sail_bare_machine_mem_ok s va w false ->
  (exists tf, let s0 := sample_retirement_state (quiescent_irq_state s) in
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s0, ram) (ST.F_Base word) (s0, ram) tf) ->
  let bytes := mem_read_bytes ram va (width_bytes w) in
  let v := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
  exists ic s' tr,
    let h' := retire_to (write_xreg (set_icache (set_tlb h (hart_tlb h)) ic) rd v)
      (bv_add_Z pc 4) in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc ++ [ram_read_txn ram RData (va, w)]) h' ram /\
    sail_macro_step (registers_and_ram_reads base size)
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hw Hrel [Hmip Hmie Hmsip Hsig Htm Hstce] Hempty Hwait Hint pc hi word Hword
    Halign Hbaref Hplo Hphi Hb0 Hb1 va HbareL HpermL HrangeL HboundL HremL HmemL [tf Hfetch] bytes v.
  set (s_irq := quiescent_irq_state s).
  assert (Hx_irq : R_opimm_initial h s_irq) by (now apply quiescent_irq_preserves_initial).
  destruct Hx_irq as [Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help].
  destruct (SailIrqUpdate.update_mip_no_irq reject_effects s Hmip Hmsip Hsig Htm Hstce)
    as [tu Hu].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hu) as Hu'.
  set (s0 := sample_retirement_state s_irq).
  set (p := ST.register_lookup sail_priv_reg s0).
  assert (Hmie0 : ST.register_lookup SailIrqUpdate.r_mie s0 = SailIrqUpdate.sail_zero64).
  { unfold s0, s_irq, quiescent_irq_state.
    now rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity. }
  destruct (SailIrqUpdate.dispatchInterrupt_quiescent_machine_runs base size s0 ram p Hmie0)
    as [ti Hi].
  destruct (SailIrqUpdate.prevent_reentrance_breakpoint_runs_ram base size s0 ram p) as [te He].
  destruct (fetch32_bare_ram cfg h ram base size Halign
    (ram_load_not_compressed ram pc w signed imm rs rd Hword)
    Hbaref Hplo Hphi Hb0 Hb1) as (ic & Hf & Hb).
  assert (Hdecode : decode32 (ram_word32 ram pc) =
      Some (I_Load w signed rd rs (sext64 imm))).
  { rewrite Hword. apply vm_decode_load; exact Hw. }
  change (fetch_instr cfg h (fetch32_txns ram pc)
    (FetchOk 4 (ram_word32 ram pc) (decode32 (ram_word32 ram pc)) (hart_tlb h) ic)) in Hf.
  rewrite Hdecode, Hword in Hf.
  assert (Hperm_chunks : Forall (ram_permission cfg (hart_csr h) (hart_priv h) AccLoad)
    (split_access_chunks va w)).
  { rewrite split_access_chunks_aligned by exact HremL. constructor; [exact HpermL | constructor]. }
  assert (Hrange_chunks : Forall (fun '(addr, width) => range_contains base size addr width = true)
    (split_access_chunks va w)).
  { rewrite split_access_chunks_aligned by exact HremL. constructor; [exact HrangeL | constructor]. }
  assert (Hlegacy : (cfg_sail_scalar_access cfg && negb (is_aligned va w))%bool = false).
  { assert (Haligned : is_aligned va w = true).
    { unfold is_aligned. apply bool_decide_true.
      rewrite <- Z.rem_mod_nonneg; [exact HremL|pose proof (bv_unsigned_in_range 64 va); lia|destruct w; cbv [width_bytes_Z width_bytes]; lia]. }
    rewrite Haligned. now destruct (cfg_sail_scalar_access cfg). }
  pose proof (bare_integer_load_macro cfg irqs mtime base size h ram (fetch32_txns ram pc) 4 word
    (hart_tlb h) ic w signed rd rs (sext64 imm)
    Hempty Hwait Hint Hf Hb HbareL Hlegacy Hperm_chunks Hrange_chunks) as Hvm.
  cbv zeta in Hvm. fold va in Hvm.
  rewrite split_access_chunks_aligned in Hvm by exact HremL.
  cbn [map] in Hvm. fold bytes v in Hvm.
  assert (Hx0 : R_xregs h s0).
  { intro r. unfold s0. rewrite sample_retirement_preserves_xread. apply Hx. }
  assert (Help0 : ST.register_lookup (ST.R_bitvector_1 ST.elp) s0 = ('b"0")).
  { unfold s0. now rewrite sample_retirement_lookup_other by reflexivity. }
  assert (Hmem0 : sail_bare_machine_mem_ok s0 va w false)
    by (now apply quiescent_and_sample_preserve_mem_ok).
  destruct (sail_run_hart_active_load base size h s0 ram step_no w signed imm rs rd false
    ti te tf Hw Hx0 HrangeL HboundL HremL Hmem0 Hi He Hfetch Help0) as [ta Hbody].
  set (s_body := active_load_body_state s0 ram va w signed rd) in *.
  set (h' := retire_to (write_xreg (set_icache (set_tlb h (hart_tlb h)) ic) rd v) (bv_add_Z pc 4)).
  assert (Hbody_pc : sail_nextpc s_body = hart_pc h').
  { unfold s_body, active_load_body_state. rewrite xwrite_preserves_sail_nextpc.
     rewrite sail_nextpc_put_nextpc.
    assert (Hs_pc : sail_pc s0 = sail_pc s_irq)
      by (unfold s0, sail_pc; apply (sample_retirement_lookup_other sail_pc_reg); reflexivity).
    rewrite Hs_pc, <- Hpc.
    change (bv_add (hart_pc h) (Z_to_bv 64 4) = hart_pc h').
     unfold h'. unfold retire_to, write_xreg.
     destruct (decidable.bool_decide (bv_unsigned rd = 0));
       change (bv_add (hart_pc h) (Z_to_bv 64 4) = bv_add_Z (hart_pc h) 4);
       apply bv_eq; rewrite bv_add_unsigned, bv_add_Z_unsigned; reflexivity. }
  assert (Hbody_x : R_xregs h' s_body).
  { set (s_pre := put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 4)).
    assert (Hx_pre : R_xregs h s_pre).
     { intro r. unfold s_pre. rewrite nextpc_write_preserves_xread. apply Hx0. }
     pose proof (R_xregs_write h s_pre rd v Hx_pre) as Hr.
     intro r. change (read_xreg h' r = sail_xread (sail_xwrite s_pre rd v) r).
     rewrite <- (Hr r).
    unfold h', retire_to, read_xreg, write_xreg.
    destruct (decidable.bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt).
  { unfold s_body, s0. now rewrite active_load_body_lookup, sample_retirement_lookup_other
      by solve_mem_frame. }
  assert (Hnone_body : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None).
  { unfold s_body, s0. now rewrite active_load_body_lookup, sample_retirement_lookup_other
      by solve_mem_frame. }
  assert (Hc_body : R_counters (hart_csr h) s_body).
  { unfold R_counters, s_body, s0. destruct Hc as [Hcyc Hinst].
    split; rewrite active_load_body_lookup, sample_retirement_lookup_other by solve_mem_frame;
      assumption. }
  assert (Hcy_body : clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  { unfold s_body, s0, clock_gate.
    rewrite !active_load_body_lookup, !sample_retirement_lookup_other by solve_mem_frame.
    exact (clock_gate_agrees (hart_csr h) s_irq (ST.register_lookup sail_priv_reg s_irq) Hinh Hcy). }
  assert (Hir_body : ST.register_lookup sail_minstret_increment_reg s_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)).
  { unfold s_body, s0. rewrite active_load_body_lookup by solve_mem_frame.
    rewrite sample_retirement_latch. now apply retire_gate_agrees. }
  assert (Hcsr : hart_csr h' = bump_counters true (hart_csr h)).
  { unfold h', retire_to, write_xreg.
    destruct (decidable.bool_decide (bv_unsigned rd = 0)); reflexivity. }
   assert (Hu_strict : sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
     (Sail.update_mip tt) (s, ram) tt (s_irq, ram) tu).
   { apply (sail_run_embed (registers_and_ram_reads base size)
       (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
       (fun x => x)); [|exact Hu'].
    intros U oc [sr0 r0] a sr1 H0. destruct oc; exact H0. }
  assert (Hb_strict : sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    (Sail.run_hart_active step_no) (sample_retirement_state s_irq, ram)
     (ST.Step_Execute (ST.Retire_Success tt, active_load_instruction_info s0 w signed imm rs rd false))
     (s_body, ram) ta).
   { apply (sail_run_embed (registers_and_ram_reads base size)
       (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
       (fun x => x)); [|exact Hbody].
    intros U oc [sr0 r0] a sr1 H0. destruct oc; exact H0. }
  destruct (sail_macro_retired_boundary_from_active
    (with_plain_ram_reads base size reject_effects) step_no exit_wait
    s ram s_irq s_body (active_load_instruction_info s0 w signed imm rs rd false) tu ta
    (hart_csr h) _ _ h'
    Hu_strict Hactive Hb_strict Hactive_body Hnone_body
    Hbody_pc Hbody_x Hc_body Hcy_body Hir_body Hcsr) as (s' & tr & Hsail & HP & HX & HC & HT).
  unfold s_body, s0 in HT.
  rewrite active_load_body_lookup, sample_retirement_lookup_other in HT by solve_mem_frame.
  unfold s_irq, quiescent_irq_state in HT.
  rewrite SailIrqUpdate.update_mip_state_lookup_other in HT by reflexivity.
   assert (Hsail_rr : sail_macro_step (registers_and_ram_reads base size)
     step_no exit_wait (fun _ => true) s ram false s' ram tr).
   { apply (sail_run_embed (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
       (registers_and_ram_reads base size) (fun x => x)); [|exact Hsail].
    intros U oc [sr0 r0] a sr1 H0. destruct oc; exact H0. }
   destruct (registers_and_ram_reads_sound _ _ _ _ _ _ _ _ Hsail_rr) as [Hbus _].
  exists ic, s', tr. exact (conj Hvm (conj Hsail_rr (conj Hbus (conj HP (conj HX (conj HC HT)))))).
Qed.

Theorem store_bare_quiescent_macro `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait w imm rs1 rs2 :
  (base + size < bv_modulus 64)%Z ->
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_store w imm rs1 rs2 in
  ram_word32 ram pc = word ->
  bv_bit pc 0 = false ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccStore) = false ->
  ram_permission cfg (hart_csr h) (hart_priv h) AccStore (va, w) ->
  range_contains base size va w = true ->
  (bv_unsigned va + width_bytes_Z w < bv_modulus 64)%Z ->
  Z.rem (bv_unsigned va) (width_bytes_Z w) = 0 ->
  sail_bare_machine_mem_ok s va w true ->
  (exists tf, let s0 := sample_retirement_state (quiescent_irq_state s) in
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s0, ram) (ST.F_Base word) (s0, ram) tf) ->
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let buffer := sbuf_enqueue_bytes_aux va bytes in
  let ram' := mem_write_bytes ram va bytes in
  exists ic s' tr,
    let h' := set_sbuf (retire_to (set_sbuf (set_icache (set_tlb h (hart_tlb h)) ic) buffer)
      (bv_add_Z pc 4)) [] in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc ++ map drain_txn buffer) h' ram' /\
    sail_macro_step (registers_and_ram base size)
      step_no exit_wait (fun _ => true) s ram false s' ram' tr /\
    bus_txns_step (ram_bus_step base size) (flat_map write_drain_txns (ram_writes base size tr)) ram ram' /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hlimit Hrel [Hmip Hmie Hmsip Hsig Htm Hstce] Hempty Hwait Hint pc hi word Hword
    Halign Hbaref Hplo Hphi Hb0 Hb1 va HbareS HpermS HrangeS HboundS HremS HmemS [tf Hfetch] bytes buffer ram'.
  set (s_irq := quiescent_irq_state s).
  assert (Hx_irq : R_opimm_initial h s_irq) by (now apply quiescent_irq_preserves_initial).
  destruct Hx_irq as [Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help].
  destruct (SailIrqUpdate.update_mip_no_irq reject_effects s Hmip Hmsip Hsig Htm Hstce)
    as [tu Hu].
  pose proof (register_run_embeds_into_ram base size ram _ _ _ _ _ _ Hu) as Hu'.
  set (s0 := sample_retirement_state s_irq).
  set (p := ST.register_lookup sail_priv_reg s0).
  assert (Hmie0 : ST.register_lookup SailIrqUpdate.r_mie s0 = SailIrqUpdate.sail_zero64).
  { unfold s0, s_irq, quiescent_irq_state.
    now rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity. }
  destruct (SailIrqUpdate.dispatchInterrupt_quiescent_machine_runs base size s0 ram p Hmie0)
    as [ti Hi].
  destruct (SailIrqUpdate.prevent_reentrance_breakpoint_runs_ram base size s0 ram p) as [te He].
  destruct (fetch32_bare_ram cfg h ram base size Halign
    (ram_store_not_compressed ram pc w imm rs1 rs2 Hword)
    Hbaref Hplo Hphi Hb0 Hb1) as (ic & Hf & Hb).
  assert (Hdecode : decode32 (ram_word32 ram pc) =
      Some (I_Store w rs1 rs2 (sext64 imm))).
  { rewrite Hword. apply vm_decode_store. }
  change (fetch_instr cfg h (fetch32_txns ram pc)
    (FetchOk 4 (ram_word32 ram pc) (decode32 (ram_word32 ram pc)) (hart_tlb h) ic)) in Hf.
  rewrite Hdecode, Hword in Hf.
  assert (Hperm_chunks : Forall (ram_permission cfg (hart_csr h) (hart_priv h) AccStore)
    (split_access_chunks va w)).
  { rewrite split_access_chunks_aligned by exact HremS. constructor; [exact HpermS | constructor]. }
  assert (Hlegacy : (cfg_sail_scalar_access cfg && negb (is_aligned va w))%bool = false).
  { assert (Haligned : is_aligned va w = true).
    { unfold is_aligned. apply bool_decide_true.
      rewrite <- Z.rem_mod_nonneg; [exact HremS|pose proof (bv_unsigned_in_range 64 va); lia|destruct w; cbv [width_bytes_Z width_bytes]; lia]. }
    rewrite Haligned. now destruct (cfg_sail_scalar_access cfg). }
  pose proof (bare_integer_store_macro cfg irqs mtime base size h ram (fetch32_txns ram pc) 4 word
    (hart_tlb h) ic w rs1 rs2 (sext64 imm)
    Hempty Hwait Hint Hf Hb HbareS Hlegacy Hperm_chunks HrangeS HboundS) as Hvm.
  cbv zeta in Hvm. fold va bytes buffer ram' in Hvm.
  assert (Hx0 : R_xregs h s0).
  { intro r. unfold s0. rewrite sample_retirement_preserves_xread. apply Hx. }
  assert (Help0 : ST.register_lookup (ST.R_bitvector_1 ST.elp) s0 = ('b"0")).
  { unfold s0. now rewrite sample_retirement_lookup_other by reflexivity. }
  assert (Hmem0 : sail_bare_machine_mem_ok s0 va w true)
    by (now apply quiescent_and_sample_preserve_mem_ok).
  destruct (sail_run_hart_active_store base size h s0 ram step_no w imm rs1 rs2 false
    ti te tf Hx0 HrangeS HboundS HremS Hmem0 Hi He Hfetch Help0) as [ta Hbody].
  set (s_body := active_store_body_state s0) in *.
  set (h' := set_sbuf (retire_to (set_sbuf (set_icache (set_tlb h (hart_tlb h)) ic) buffer)
    (bv_add_Z pc 4)) []).
  destruct (sail_macro_success_from_active (mem_ram_fallback base size) step_no exit_wait
    s ram s_irq ram s_body ram'
    (active_store_instruction_info s0 w imm rs1 rs2 false) tu ta
    Hu' Hactive Hbody
    ltac:(unfold s_body, active_store_body_state, put_sail_nextpc, s0;
          now rewrite register_lookup_set_other, sample_retirement_lookup_other by reflexivity)
    ltac:(unfold s_body, active_store_body_state, put_sail_nextpc, s0;
          now rewrite register_lookup_set_other, sample_retirement_lookup_other by reflexivity))
    as [tr Hsail].
  set (s_pc := put_sail_pc s_body (sail_nextpc s_body)).
  set (s' := tick_clock_state (successful_try_step_state s_body)) in *.
  assert (Hc_pc : R_counters (hart_csr h) s_pc).
  { unfold R_counters, s_pc, put_sail_pc, s_body, active_store_body_state, put_sail_nextpc, s0.
    destruct Hc as [Hcyc Hinst].
    split; rewrite !register_lookup_set_other, sample_retirement_lookup_other by reflexivity; assumption. }
  assert (Hcy_pc : clock_gate s_pc (ST.register_lookup sail_priv_reg s_pc) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  { unfold clock_gate, s_pc, put_sail_pc, s_body, active_store_body_state, put_sail_nextpc, s0.
    rewrite !register_lookup_set_other, !sample_retirement_lookup_other by reflexivity.
    exact (clock_gate_agrees (hart_csr h) s_irq (ST.register_lookup sail_priv_reg s_irq) Hinh Hcy). }
  assert (Hir_pc : (true && ST.register_lookup sail_minstret_increment_reg s_pc)%bool =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)).
  { unfold s_pc, put_sail_pc, s_body, active_store_body_state, put_sail_nextpc, s0.
    rewrite !register_lookup_set_other, sample_retirement_latch by reflexivity.
    now apply retire_gate_agrees. }
  assert (Hno_pc : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_pc = None).
  { unfold s_pc, put_sail_pc, s_body, active_store_body_state, put_sail_nextpc, s0.
    now rewrite !register_lookup_set_other, sample_retirement_lookup_other by reflexivity. }
  destruct (SailPostlude.sail_counter_dispatch_suffix_agrees reject_effects true
    (negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0))
    (negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2))
    (hart_csr h) s_pc Hc_pc Hcy_pc Hir_pc Hno_pc) as (tcnt & _ & Hcounter).
  change (SailPostlude.account_dispatch_state true s_pc) with s' in Hcounter.
  destruct (registers_and_ram_writes_sound base size _ _ s ram false s' ram' tr Hlimit Hsail)
    as (_ & _ & Hdrain).
  exists ic, s', tr. repeat split.
  - exact Hvm.
  - exact Hsail.
  - exact Hdrain.
  - unfold R_pc.
    change (hart_pc h' = sail_pc (SailPostlude.account_dispatch_state true s_pc)).
    rewrite SailPostlude.account_dispatch_preserves_pc.
    unfold s_pc. rewrite sail_pc_put_pc.
    unfold s_body, active_store_body_state. rewrite sail_nextpc_put_nextpc.
    assert (Hs_pc : sail_pc s0 = sail_pc s_irq)
      by (unfold s0, sail_pc; apply (sample_retirement_lookup_other sail_pc_reg); reflexivity).
    rewrite Hs_pc, <- Hpc.
    change (bv_add (hart_pc h) (Z_to_bv 64 4) = bv_add_Z (hart_pc h) 4).
    apply bv_eq; rewrite bv_add_unsigned, bv_add_Z_unsigned; reflexivity.
  - intro r.
    change (read_xreg h' r = sail_xread (SailPostlude.account_dispatch_state true s_pc) r).
    rewrite SailPostlude.account_dispatch_preserves_xread.
    unfold s_pc. rewrite pc_write_preserves_xread.
    unfold s_body, active_store_body_state. rewrite nextpc_write_preserves_xread.
    apply Hx0.
  - exact (proj1 Hcounter).
  - exact (proj2 Hcounter).
  - change (ST.register_lookup sail_mtime_reg
        (tick_clock_state (successful_try_step_state s_body)) =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1).
    rewrite successful_try_step_clock_mtime.
    unfold s_body, active_store_body_state, put_sail_nextpc, s0, s_irq, quiescent_irq_state.
    now rewrite register_lookup_set_other, sample_retirement_lookup_other,
      SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
Qed.
