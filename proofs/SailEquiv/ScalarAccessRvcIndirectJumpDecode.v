(** * Both decoders for compressed register-indirect jumps *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun IrqEquivTimerProfile
  Bitfield IrqEquivMtiComposition MemComposition ScalarAccessAtomicEncodingCoverage
  FenceEquiv EcallEbreakEquiv_CDecode.

Import ListNotations.
Open Scope Z_scope.

Definition rvc_indirect_jump_rd (link : bool) : reg_id :=
  if link then rvc_x1 else rvc_x0.

Definition rvc_indirect_jump_encoding (link : bool) (rs : reg_id) : word16 :=
  bv_concat 16 (Z_to_bv 4 (if link then 9 else 8))
    (bv_concat 12 rs (Z_to_bv 7 2)).

Definition rvc_indirect_jump_instruction (link : bool) (rs : reg_id) : ST.instruction :=
  if link then ST.C_JALR (ST.Regidx rs) else ST.C_JR (ST.Regidx rs).

Lemma rvc_indirect_jump_raw_encoding (half : word16) (link : bool) :
  bv_extract 12 4 half = Z_to_bv 4 (if link then 9 else 8) ->
  bv_extract 0 7 half = Z_to_bv 7 2 ->
  rvc_indirect_jump_encoding link (bv_extract 7 5 half) = half.
Proof.
  intros Htop Hlow. unfold rvc_indirect_jump_encoding. rewrite <- Htop, <- Hlow.
  change (bv_concat 16 (bv_extract 12 4 half)
    (bv_concat 12 (bv_extract 7 5 half) (bv_extract 0 7 half)) = half).
  pose proof (ScalarAccessAtomicEncodingCoverage.split_word_prefix 5%N 7%N 16%N half) as Hlo.
  change (bv_concat 12 (bv_extract 7 5 half) (bv_extract 0 7 half) =
    bv_extract 0 12 half) in Hlo.
  rewrite Hlo.
  exact (eq_trans (ScalarAccessAtomicEncodingCoverage.split_word_prefix 4%N 12%N 16%N half)
    (extract_all 16%N half)).
Qed.

Lemma source_rvc_indirect_jump_decode link rs :
  bv_unsigned rs <> 0 ->
  decode16 (rvc_indirect_jump_encoding link rs) =
    Some (I_JALR (rvc_indirect_jump_rd link) rs (Z_to_bv 64 0)).
Proof.
  intro Hrs.
  assert (Hq : bv_extract 0 2 (rvc_indirect_jump_encoding link rs) = Z_to_bv 2 2).
  { unfold rvc_indirect_jump_encoding.
    rewrite (extract_concat_low 4%N 12%N 0%N 2%N) by lia.
    now rewrite (extract_concat_low 5%N 7%N 0%N 2%N) by lia. }
  assert (Hf : bv_extract 13 3 (rvc_indirect_jump_encoding link rs) = Z_to_bv 3 4).
  { unfold rvc_indirect_jump_encoding.
    rewrite <- (MemComposition.bv_extract_extract 1%N 3%N 12%N 4%N 16%N) by lia.
    rewrite (extract_concat_high 4%N 12%N 4%N), extract_all.
    destruct link; reflexivity. }
  assert (Hb : bv_bit (rvc_indirect_jump_encoding link rs) 12 = link).
  { rewrite <- (bv_bit_extract_gen 16 12 1 _ 0) by lia.
    unfold rvc_indirect_jump_encoding.
    rewrite (extract_concat_high 4%N 12%N 1%N) by lia.
    destruct link; reflexivity. }
  assert (Hl : bv_extract 2 5 (rvc_indirect_jump_encoding link rs) = Z_to_bv 5 0).
  { unfold rvc_indirect_jump_encoding.
    rewrite (extract_concat_low 4%N 12%N 2%N 5%N) by lia.
    now rewrite (extract_concat_low 5%N 7%N 2%N 5%N) by lia. }
  assert (Hr : bv_extract 7 5 (rvc_indirect_jump_encoding link rs) = rs).
  { unfold rvc_indirect_jump_encoding.
    rewrite (extract_concat_low 4%N 12%N 7%N 5%N) by lia.
    rewrite (extract_concat_high 5%N 7%N 5%N) by lia.
    apply extract_all. }
  unfold decode16. rewrite Hq, Hf, Hb, Hl, Hr.
  change ((if negb link then
    if bool_decide (bv_unsigned rs = 0) then None
    else Some (I_JALR rvc_x0 rs (Z_to_bv 64 0))
    else if bool_decide (bv_unsigned rs = 0) then Some I_EBreak
    else Some (I_JALR rvc_x1 rs (Z_to_bv 64 0))) =
    Some (I_JALR (rvc_indirect_jump_rd link) rs (Z_to_bv 64 0))).
  rewrite bool_decide_false by exact Hrs. now destruct link.
Qed.

Lemma sail_rvc_indirect_jump_redirect link rs :
  Sail.execute (rvc_indirect_jump_instruction link rs) =
    ST.returnM (ST.ExecuteAs (ST.JALR
      (Z_to_bv 12 0, ST.Regidx rs, ST.Regidx (rvc_indirect_jump_rd link)))).
Proof.
  assert (Himm : Sail.zeros' 12 = Z_to_bv 12 0) by (apply bv_eq; reflexivity).
  assert (Hra : Sail.ra = ST.Regidx rvc_x1).
  { unfold Sail.ra. f_equal; apply bv_eq; reflexivity. }
  assert (Hzero : Sail.zreg = ST.Regidx rvc_x0).
  { unfold Sail.zreg. f_equal; apply bv_eq; reflexivity. }
  destruct link.
  - change (ST.returnM (ST.ExecuteAs (ST.JALR (Sail.zeros' 12, ST.Regidx rs, Sail.ra))) =
      ST.returnM (ST.ExecuteAs (ST.JALR (Z_to_bv 12 0, ST.Regidx rs, ST.Regidx rvc_x1)))).
    now rewrite Himm, Hra.
  - change (ST.returnM (ST.ExecuteAs (ST.JALR (Sail.zeros' 12, ST.Regidx rs, Sail.zreg))) =
      ST.returnM (ST.ExecuteAs (ST.JALR (Z_to_bv 12 0, ST.Regidx rs, ST.Regidx rvc_x0)))).
    now rewrite Himm, Hzero.
Qed.

Local Definition rvc_decode_fixture :=
  ST.register_set sail_r_misa rva20s64_misa ST.init_regstate.

Local Definition rvc_indirect_jump_run link rs :=
  run_sail 32 (with_registers reject_effects)
    (Sail.ext_decode_compressed (rvc_indirect_jump_encoding link rs)) rvc_decode_fixture.

Local Definition misa_read (e : SI.iEvent (fun _ => ST.exception)) : bool :=
  match e with
  | SI.IEvent (SI.RegRead r _) _ => ST.register_beq r sail_r_misa
  | _ => false
  end.

Local Definition rvc_indirect_jump_check link rs : bool :=
  match rvc_indirect_jump_run link rs with
  | inl (ST.C_JR (ST.Regidx out), _, trace) =>
    negb link && bool_decide (out = rs) && forallb misa_read trace
  | inl (ST.C_JALR (ST.Regidx out), _, trace) =>
    link && bool_decide (out = rs) && forallb misa_read trace
  | _ => false
  end.

Local Lemma rvc_indirect_jump_check_all :
  forallb (fun n =>
    let rs := Z_to_bv 5 (Z.of_nat n) in
    rvc_indirect_jump_check false rs && rvc_indirect_jump_check true rs)
    (seq 1 31) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem sail_decode_rvc_indirect_jump_configured s link rs :
  ST.register_lookup sail_r_misa s = rva20s64_misa ->
  bv_unsigned rs <> 0 ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed (rvc_indirect_jump_encoding link rs))
    s (rvc_indirect_jump_instruction link rs) s tr.
Proof.
  intros Hmisa Hrs.
  pose proof (bv_unsigned_in_range 5 rs) as Hrange.
  change (0 <= bv_unsigned rs < 32) in Hrange.
  set (n := Z.to_nat (bv_unsigned rs)).
  assert (Hn : In n (seq 1 31)).
  { apply in_seq. unfold n. lia. }
  pose proof rvc_indirect_jump_check_all as Hall.
  rewrite forallb_forall in Hall. specialize (Hall n Hn).
  assert (Hcanonical : Z_to_bv 5 (Z.of_nat n) = rs).
  { unfold n. rewrite Z2Nat.id by lia. apply bv_eq.
    change (bv_wrap 5 (bv_unsigned rs) = bv_unsigned rs).
    now apply bv_wrap_small. }
  rewrite Hcanonical in Hall. apply Bool.andb_true_iff in Hall as [Hjr Hjalr].
  assert (Hcheck : rvc_indirect_jump_check link rs = true) by now destruct link.
  unfold rvc_indirect_jump_check in Hcheck.
  destruct (rvc_indirect_jump_run link rs) as [[[instr final] trace]|] eqn:Hrun;
    try discriminate.
  assert (Hdecoded : instr = rvc_indirect_jump_instruction link rs /\
      forallb misa_read trace = true).
  { destruct instr; try discriminate;
      match goal with reg : ST.regidx |- _ => destruct reg end;
      destruct link; cbn [negb andb] in Hcheck; try discriminate;
      apply Bool.andb_true_iff in Hcheck as [Hout Htrace];
      apply bool_decide_eq_true in Hout.
    all: split; [now rewrite Hout | exact Htrace]. }
  destruct Hdecoded as [-> Htrace].
  exists trace. eapply replay_register_reads.
  - exact (run_sail_sound _ _ _ _ _ _ _ Hrun).
  - apply Forall_forall. intros [T event answer] Hin.
    rewrite forallb_forall in Htrace.
    specialize (Htrace _ Hin). destruct event; cbn [misa_read read_event_agrees] in *;
      try discriminate.
    apply register_beq_true_eq in Htrace. rewrite Htrace.
    unfold rvc_decode_fixture. now rewrite register_lookup_set_same, Hmisa.
Qed.
