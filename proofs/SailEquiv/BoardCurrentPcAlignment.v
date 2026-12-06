(** * Bit-zero alignment of the current source PC along board schedules *)
From Stdlib Require Import Relations.Relation_Operators ZArith Lia.
From stdpp Require Import base decidable gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart FloatOps Decode Ast Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BoardHartInvariant BoardEpcAlignment
  IrqEquivMtiComposition IrqEquivSelect Bitfield.

Open Scope Z_scope.

Definition hart_pc_bit0_clear (h : HartState) : Prop :=
  bv_bit (hart_pc h) 0 = false.

Lemma legalize_epc_of_bit0_clear (v : word64) :
  bv_bit v 0 = false -> legalize_epc v = v.
Proof.
  intro Hlow.
  change (Z.testbit (bv_unsigned v) 0 = false) in Hlow.
  unfold legalize_epc.
  apply bv_eq, Z.bits_inj_iff'. intros i Hi.
  rewrite bv_and_unsigned, Z.land_spec.
  destruct (Z.eq_dec i 0) as [->|Hnonzero].
  - now rewrite Hlow.
  - destruct (Z_lt_ge_dec i 64) as [Hin|Hout].
    + rewrite bv_not_unsigned, bv_wrap_spec_low by lia.
      rewrite Z.lnot_spec, Z_to_bv_unsigned, bv_wrap_spec_low by lia.
      change (Z.testbit (bv_unsigned v) i && negb (Z.testbit (2 ^ 0) i) =
        Z.testbit (bv_unsigned v) i)%bool.
      rewrite Z.pow2_bits_false by lia. now rewrite andb_true_r.
    + assert (Hzero : Z.testbit (bv_unsigned v) i = false).
      { rewrite <- (bv_wrap_small 64 (bv_unsigned v)) by apply bv_unsigned_in_range.
        apply bv_wrap_spec_high. lia. }
      now rewrite Hzero.
Qed.

Lemma hart_pc_bit0_clear_legalize h :
  hart_pc_bit0_clear h -> legalize_epc (hart_pc h) = hart_pc h.
Proof. exact (legalize_epc_of_bit0_clear (hart_pc h)). Qed.

Definition hart_pc_epc_alignment (h : HartState) : Prop :=
  hart_pc_bit0_clear h /\ BoardEpcAlignment.hart_epc_bit0_clear h.

Lemma hart_pc_bit0_clear_set_reservation h rsrv :
  hart_pc_bit0_clear h ->
  hart_pc_bit0_clear (set_reservation h rsrv).
Proof. exact (fun H => H). Qed.

(** Every successfully fetched instruction starts at an even PC, and its
    fall-through length is either the 16-bit or 32-bit instruction length. *)
Lemma fetch_ok_pc_bit0_clear translate cfg h txns len raw instr tlb ic :
  fetch_instr_using translate cfg h txns (FetchOk len raw instr tlb ic) ->
  bv_bit (hart_pc h) 0 = false.
Proof. inversion 1; assumption. Qed.

Lemma fetch_ok_length_even translate cfg h txns len raw instr tlb ic :
  fetch_instr_using translate cfg h txns (FetchOk len raw instr tlb ic) ->
  len = 2 \/ len = 4.
Proof. inversion 1; subst; [now left|now right]. Qed.

Local Lemma bv_bit_concat_low (W n m : N) (hi : bv n) (lo : bv m) :
  W = (n + m)%N ->
  (0 < m)%N ->
  bv_bit (bv_concat W hi lo) 0%N = bv_bit lo 0%N.
Proof.
  intros -> Hm.
  pose proof (bv_bit_extract_gen (n + m) 0 1
    (bv_concat (n + m) hi lo) 0 ltac:(lia)) as Hextract.
  change (bv_bit (bv_extract 0 1 (bv_concat (n + m) hi lo)) 0 =
    bv_bit (bv_concat (n + m) hi lo) 0) in Hextract.
  rewrite <- Hextract.
  rewrite (extract_concat_low n m 0 1 hi lo) by lia.
  exact (bv_bit_extract_gen m 0 1 lo 0 ltac:(lia)).
Qed.

Local Lemma bv_bit_sext64_low {n : N} (x : bv n) :
  (1 < n)%N ->
  bv_bit (sext64 x) 0%N = bv_bit x 0%N.
Proof.
  intro Hn. unfold sext64, bv_bit. rewrite bv_sign_extend_unsigned.
  rewrite bv_wrap_spec_low by lia.
  unfold bv_signed. rewrite bv_swrap_spec by lia.
  rewrite (bool_decide_true (0 < Z.of_N n - 1)) by lia.
  reflexivity.
Qed.

Lemma imm_B_bit0_clear w : bv_bit (imm_B w) 0%N = false.
Proof.
  unfold imm_B. rewrite bv_bit_sext64_low by lia.
  (* The final concatenated field is the explicit low zero bit. *)
  repeat rewrite bv_bit_concat_low by lia. reflexivity.
Qed.

Lemma imm_J_bit0_clear w : bv_bit (imm_J w) 0%N = false.
Proof.
  unfold imm_J. rewrite bv_bit_sext64_low by lia.
  repeat rewrite bv_bit_concat_low by lia. reflexivity.
Qed.

Definition rvc_jump_imm (h : word16) : bv 12 :=
  bv_concat 12 (bv_extract 12 1 h)
    (bv_concat 11 (bv_extract 8 1 h)
      (bv_concat 10 (bv_extract 9 2 h)
        (bv_concat 8 (bv_extract 6 1 h)
          (bv_concat 7 (bv_extract 7 1 h)
            (bv_concat 6 (bv_extract 2 1 h)
              (bv_concat 5 (bv_extract 11 1 h)
                (bv_concat 4 (bv_extract 3 3 h) (Z_to_bv 1 0)))))))).

Definition rvc_branch_imm (h : word16) : bv 9 :=
  bv_concat 9 (bv_extract 12 1 h)
    (bv_concat 8 (bv_extract 5 2 h)
      (bv_concat 6 (bv_extract 2 1 h)
        (bv_concat 5 (bv_extract 10 2 h)
          (bv_concat 3 (bv_extract 3 2 h) (Z_to_bv 1 0))))).

Lemma rvc_jump_imm_bit0_clear h : bv_bit (sext64 (rvc_jump_imm h)) 0%N = false.
Proof.
  rewrite bv_bit_sext64_low by lia. unfold rvc_jump_imm.
  repeat rewrite bv_bit_concat_low by lia. reflexivity.
Qed.

Lemma rvc_branch_imm_bit0_clear h : bv_bit (sext64 (rvc_branch_imm h)) 0%N = false.
Proof.
  rewrite bv_bit_sext64_low by lia. unfold rvc_branch_imm.
  repeat rewrite bv_bit_concat_low by lia. reflexivity.
Qed.

Local Definition decoded_pc_offset_even (insn : option Instr) : Prop :=
  match insn with
  | Some (I_JAL _ offset) | Some (I_Branch _ _ _ offset) => bv_bit offset 0 = false
  | _ => True
  end.

Local Ltac bounded_Z_cases_in H x lo hi :=
  let lo' := eval compute in lo in
  let hi' := eval compute in hi in
  lazymatch eval compute in (Z.eqb lo' hi') with
  | true =>
      let Heq := fresh "Hcase" in
      first [solve [exfalso; lia] |
        assert (Heq : x = lo') by lia; rewrite Heq in H; clear Heq]
  | false =>
      let mid := eval compute in ((lo' + hi') / 2)%Z in
      destruct (Z_le_gt_dec x mid);
      [bounded_Z_cases_in H x lo' mid | bounded_Z_cases_in H x (mid + 1)%Z hi']
  end.

(** The OP-FP arm cannot produce either of the PC-relative control-flow
    constructors.  Eliminate its two selectors explicitly: doing this once
    keeps the JAL and branch inversion proofs from recursively exploring the
    floating-point decoder tree. *)
Local Lemma decode32_opfp_not_jal w rd offset :
  bv_unsigned (bv_extract 0 7 w) = 0x53 ->
  decode32 w <> Some (I_JAL rd offset).
Proof.
  intro Hop. unfold decode32. cbn beta zeta. rewrite Hop. cbn beta iota zeta.
  destruct (decode_fp_width (bv_unsigned (bv_extract 25 2 w))) as [fw|] eqn:Hfw;
    cbn beta iota zeta; [|discriminate].
  set (f5 := bv_unsigned (bv_extract 27 5 w)).
  set (f3 := bv_unsigned (bv_extract 12 3 w)).
  set (rs2v := bv_unsigned (bv_extract 20 5 w)).
  assert (Hf5 : 0 <= f5 < 32).
  { unfold f5. pose proof (bv_unsigned_in_range 5 (bv_extract 27 5 w)) as Hr.
    change (0 <= bv_unsigned (bv_extract 27 5 w) < 32) in Hr. exact Hr. }
  assert (Hf3 : 0 <= f3 < 8).
  { unfold f3. pose proof (bv_unsigned_in_range 3 (bv_extract 12 3 w)) as Hr.
    change (0 <= bv_unsigned (bv_extract 12 3 w) < 8) in Hr. exact Hr. }
  assert (Hrs2 : 0 <= rs2v < 32).
  { unfold rs2v. pose proof (bv_unsigned_in_range 5 (bv_extract 20 5 w)) as Hr.
    change (0 <= bv_unsigned (bv_extract 20 5 w) < 32) in Hr. exact Hr. }
  intro Hbad. bounded_Z_cases_in Hbad f5 0 31.
  all: try solve [exfalso; lia].
  all: try solve [cbn beta iota zeta in Hbad; discriminate Hbad].
  all: try bounded_Z_cases_in Hbad f3 0 7.
  all: try solve [exfalso; lia].
  all: try solve [cbn beta iota zeta in Hbad; discriminate Hbad].
  all: try bounded_Z_cases_in Hbad rs2v 0 31.
  all: try solve [exfalso; lia].
  all: try unfold decode_fp_int_fmt in Hbad.
  all: try solve [cbn beta iota zeta in Hbad; discriminate Hbad].
  all: destruct fw; cbn beta iota zeta in Hbad.
  all: repeat match type of Hbad with
    | context [if ?test then _ else _] => destruct test; cbn beta iota zeta in Hbad
    | context [match ?opt with Some _ => _ | None => _ end] =>
        destruct opt; cbn beta iota zeta in Hbad
    end.
  all: discriminate Hbad.
Qed.

Local Lemma decode32_opfp_not_branch w op rs1 rs2 offset :
  bv_unsigned (bv_extract 0 7 w) = 0x53 ->
  decode32 w <> Some (I_Branch op rs1 rs2 offset).
Proof.
  intro Hop. unfold decode32. cbn beta zeta. rewrite Hop. cbn beta iota zeta.
  destruct (decode_fp_width (bv_unsigned (bv_extract 25 2 w))) as [fw|] eqn:Hfw;
    cbn beta iota zeta; [|discriminate].
  set (f5 := bv_unsigned (bv_extract 27 5 w)).
  set (f3 := bv_unsigned (bv_extract 12 3 w)).
  set (rs2v := bv_unsigned (bv_extract 20 5 w)).
  assert (Hf5 : 0 <= f5 < 32).
  { unfold f5. pose proof (bv_unsigned_in_range 5 (bv_extract 27 5 w)) as Hr.
    change (0 <= bv_unsigned (bv_extract 27 5 w) < 32) in Hr. exact Hr. }
  assert (Hf3 : 0 <= f3 < 8).
  { unfold f3. pose proof (bv_unsigned_in_range 3 (bv_extract 12 3 w)) as Hr.
    change (0 <= bv_unsigned (bv_extract 12 3 w) < 8) in Hr. exact Hr. }
  assert (Hrs2 : 0 <= rs2v < 32).
  { unfold rs2v. pose proof (bv_unsigned_in_range 5 (bv_extract 20 5 w)) as Hr.
    change (0 <= bv_unsigned (bv_extract 20 5 w) < 32) in Hr. exact Hr. }
  intro Hbad. bounded_Z_cases_in Hbad f5 0 31.
  all: try solve [exfalso; lia].
  all: try solve [cbn beta iota zeta in Hbad; discriminate Hbad].
  all: try bounded_Z_cases_in Hbad f3 0 7.
  all: try solve [exfalso; lia].
  all: try solve [cbn beta iota zeta in Hbad; discriminate Hbad].
  all: try bounded_Z_cases_in Hbad rs2v 0 31.
  all: try solve [exfalso; lia].
  all: try unfold decode_fp_int_fmt in Hbad.
  all: try solve [cbn beta iota zeta in Hbad; discriminate Hbad].
  all: destruct fw; cbn beta iota zeta in Hbad.
  all: repeat match type of Hbad with
    | context [if ?test then _ else _] => destruct test; cbn beta iota zeta in Hbad
    | context [match ?opt with Some _ => _ | None => _ end] =>
        destruct opt; cbn beta iota zeta in Hbad
    end.
  all: discriminate Hbad.
Qed.

Local Lemma decode32_jal_offset_even w rd offset :
  decode32 w = Some (I_JAL rd offset) -> bv_bit offset 0 = false.
Proof.
  intro Hdecode. pose proof Hdecode as Hfull.
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
  set (opcode := bv_unsigned (bv_extract 0 7 w)) in Hdecode.
  set (funct3 := bv_unsigned (bv_extract 12 3 w)) in Hdecode.
  assert (Hopcode : 0 <= opcode < 128).
  { unfold opcode.
    pose proof (bv_unsigned_in_range 7 (bv_extract 0 7 w)) as Hrange.
    change (0 <= bv_unsigned (bv_extract 0 7 w) < 128) in Hrange.
    exact Hrange. }
  assert (Hfunct3 : 0 <= funct3 < 8).
  { unfold funct3.
    pose proof (bv_unsigned_in_range 3 (bv_extract 12 3 w)) as Hrange.
    change (0 <= bv_unsigned (bv_extract 12 3 w) < 8) in Hrange.
    exact Hrange. }
  destruct (Z.eq_dec opcode 0x53) as [Hopfp|Hnot_opfp].
  { exfalso. exact (decode32_opfp_not_jal w rd offset Hopfp Hfull). }
  clear Hfull.
  bounded_Z_cases_in Hdecode opcode 0 127.
  all: try bounded_Z_cases_in Hdecode funct3 0 7.
  all: cbn beta iota zeta in Hdecode; try discriminate Hdecode.
  all: try solve [
    repeat match type of Hdecode with
    | context [if ?test then _ else _] => destruct test; cbn beta iota zeta in Hdecode
    | context [match ?selector with _ => _ end] =>
        destruct selector; cbn beta iota zeta in Hdecode
    end; discriminate Hdecode].
  all: inversion Hdecode; subst; apply imm_J_bit0_clear.
Qed.

Local Lemma decode32_branch_offset_even w op rs1 rs2 offset :
  decode32 w = Some (I_Branch op rs1 rs2 offset) -> bv_bit offset 0 = false.
Proof.
  intro Hdecode. pose proof Hdecode as Hfull.
  unfold decode32 in Hdecode. cbn beta zeta in Hdecode.
  set (opcode := bv_unsigned (bv_extract 0 7 w)) in Hdecode.
  set (funct3 := bv_unsigned (bv_extract 12 3 w)) in Hdecode.
  assert (Hopcode : 0 <= opcode < 128).
  { unfold opcode.
    pose proof (bv_unsigned_in_range 7 (bv_extract 0 7 w)) as Hrange.
    change (0 <= bv_unsigned (bv_extract 0 7 w) < 128) in Hrange.
    exact Hrange. }
  assert (Hfunct3 : 0 <= funct3 < 8).
  { unfold funct3.
    pose proof (bv_unsigned_in_range 3 (bv_extract 12 3 w)) as Hrange.
    change (0 <= bv_unsigned (bv_extract 12 3 w) < 8) in Hrange.
    exact Hrange. }
  destruct (Z.eq_dec opcode 0x53) as [Hopfp|Hnot_opfp].
  { exfalso. exact (decode32_opfp_not_branch w op rs1 rs2 offset Hopfp Hfull). }
  clear Hfull.
  bounded_Z_cases_in Hdecode opcode 0 127.
  all: try bounded_Z_cases_in Hdecode funct3 0 7.
  all: cbn beta iota zeta in Hdecode; try discriminate Hdecode.
  all: try solve [
    repeat match type of Hdecode with
    | context [if ?test then _ else _] => destruct test; cbn beta iota zeta in Hdecode
    | context [match ?selector with _ => _ end] =>
        destruct selector; cbn beta iota zeta in Hdecode
    end; discriminate Hdecode].
  all: inversion Hdecode; subst; apply imm_B_bit0_clear.
Qed.

Local Lemma decode32_pc_offset_even w : decoded_pc_offset_even (decode32 w).
Proof.
  unfold decoded_pc_offset_even.
  destruct (decode32 w) as [insn|] eqn:Hdecode; [destruct insn|];
    cbn [decoded_pc_offset_even]; try exact I.
  - exact (decode32_jal_offset_even w rd _ Hdecode).
  - exact (decode32_branch_offset_even w op rs1 rs2 _ Hdecode).
Qed.

Local Ltac split_decode16_fields w Hdecode :=
  unfold decode16 in Hdecode;
  cbn beta zeta in Hdecode;
  let quadrant := fresh "quadrant" in
  let funct3 := fresh "funct3" in
  let Hquadrant := fresh "Hquadrant" in
  let Hfunct3 := fresh "Hfunct3" in
  set (quadrant := bv_unsigned (bv_extract 0 2 w)) in Hdecode;
  set (funct3 := bv_unsigned (bv_extract 13 3 w)) in Hdecode;
  assert (Hquadrant : 0 <= quadrant < 4) by
    (exact (bv_unsigned_in_range 2 (bv_extract 0 2 w)));
  assert (Hfunct3 : 0 <= funct3 < 8) by
    (exact (bv_unsigned_in_range 3 (bv_extract 13 3 w)));
  bounded_Z_cases_in Hdecode quadrant 0 3;
  try bounded_Z_cases_in Hdecode funct3 0 7;
  cbn beta iota zeta in Hdecode.

(** The only residual numeric decoder in a non-control-flow arm is the
    compressed ALU selector.  Its two fields each have two bits. *)
Local Ltac reject_decode16_data w Hdecode :=
  first
    [ discriminate Hdecode
    | solve [
        repeat match type of Hdecode with
        | context [if ?guard then _ else _] =>
            destruct guard; cbn beta iota zeta in Hdecode
        end;
        discriminate Hdecode ]
    | lazymatch type of Hdecode with
      | context [bv_unsigned (bv_extract 10 2 w)] =>
          let subop := fresh "subop" in
          let Hsubop := fresh "Hsubop" in
          set (subop := bv_unsigned (bv_extract 10 2 w)) in Hdecode;
          assert (Hsubop : 0 <= subop < 4) by
            (exact (bv_unsigned_in_range 2 (bv_extract 10 2 w)));
          bounded_Z_cases_in Hdecode subop 0 3;
          cbn beta iota zeta in Hdecode;
          try discriminate Hdecode;
          destruct (bv_bit w 12); cbn beta iota zeta in Hdecode;
          let funct2 := fresh "funct2" in
          let Hfunct2 := fresh "Hfunct2" in
          set (funct2 := bv_unsigned (bv_extract 5 2 w)) in Hdecode;
          assert (Hfunct2 : 0 <= funct2 < 4) by
            (exact (bv_unsigned_in_range 2 (bv_extract 5 2 w)));
          bounded_Z_cases_in Hdecode funct2 0 3;
          cbn beta iota zeta in Hdecode;
          discriminate Hdecode
      end ].

Local Lemma decode16_jal_offset_even w rd offset :
  decode16 w = Some (I_JAL rd offset) -> bv_bit offset 0 = false.
Proof.
  intro Hdecode. split_decode16_fields w Hdecode.
  all: try solve [reject_decode16_data w Hdecode].
  all: inversion Hdecode; subst; apply rvc_jump_imm_bit0_clear.
Qed.

Local Lemma decode16_branch_offset_even w op rs1 rs2 offset :
  decode16 w = Some (I_Branch op rs1 rs2 offset) -> bv_bit offset 0 = false.
Proof.
  intro Hdecode. split_decode16_fields w Hdecode.
  all: try solve [reject_decode16_data w Hdecode].
  all: inversion Hdecode; subst; apply rvc_branch_imm_bit0_clear.
Qed.

Local Lemma decode16_pc_offset_even w : decoded_pc_offset_even (decode16 w).
Proof.
  unfold decoded_pc_offset_even.
  destruct (decode16 w) as [insn|] eqn:Hdecode; [destruct insn|];
    cbn [decoded_pc_offset_even]; try exact I.
  - exact (decode16_jal_offset_even w rd _ Hdecode).
  - exact (decode16_branch_offset_even w op rs1 rs2 _ Hdecode).
Qed.

Lemma fetch_ok_pc_offset_even translate cfg h txns len raw instr tlb ic :
  fetch_instr_using translate cfg h txns (FetchOk len raw instr tlb ic) ->
  decoded_pc_offset_even instr.
Proof.
  inversion 1; subst.
  - apply decode16_pc_offset_even.
  - apply decode32_pc_offset_even.
Qed.

Local Lemma pc_bit0_add (a b : word64) :
  bv_bit a 0 = false -> bv_bit b 0 = false -> bv_bit (bv_add a b) 0 = false.
Proof.
  unfold bv_bit. intros Ha Hb.
  rewrite bv_add_unsigned, bv_wrap_spec_low by lia.
  rewrite Z.bit0_odd in Ha, Hb.
  now rewrite Z.bit0_odd, Z.odd_add, Ha, Hb.
Qed.

Local Lemma pc_bit0_add_const (a : word64) k :
  bv_bit a 0 = false -> Z.odd k = false -> bv_bit (bv_add_Z a k) 0 = false.
Proof.
  unfold bv_bit. intros Ha Hk.
  rewrite bv_add_Z_unsigned, bv_wrap_spec_low by lia.
  rewrite Z.bit0_odd in Ha.
  now rewrite Z.bit0_odd, Z.odd_add, Ha, Hk.
Qed.

Local Lemma jump_mask_pc_bit0 value : bv_bit (bv_and value (bv_not (Z_to_bv 64 1))) 0 = false.
Proof.
  rewrite bv_bit_and_64, bv_bit_not_64 by lia.
  change ((bv_bit value 0 && false)%bool = false). now rewrite andb_false_r.
Qed.

Local Lemma trap_vector_pc_bit0 tvec is_irq code :
  bv_bit (trap_vector_pc tvec is_irq code) 0 = false.
Proof.
  unfold trap_vector_pc. cbn zeta.
  assert (Hbase : bv_bit (bv_and tvec (bv_not (Z_to_bv 64 3))) 0 = false).
  { rewrite bv_bit_and_64, bv_bit_not_64 by lia.
    change ((bv_bit tvec 0 && false)%bool = false). now rewrite andb_false_r. }
  destruct (_ && _); [|exact Hbase].
  apply pc_bit0_add_const; [exact Hbase|]. now rewrite Z.odd_mul.
Qed.

Local Lemma trap_pc_bit0 h is_irq code tval :
  hart_pc_bit0_clear (apply_trap h is_irq code tval).
Proof.
  unfold hart_pc_bit0_clear, apply_trap, take_trap. cbn beta zeta.
  destruct (_ && _); apply trap_vector_pc_bit0.
Qed.

Local Lemma waiting_pc_bit0 irqs mtime h :
  hart_pc_bit0_clear h -> hart_pc_bit0_clear (step_waiting_wfi irqs mtime h).
Proof.
  intro Hpc. unfold step_waiting_wfi.
  destruct (bool_decide _), (irq_exit_wfi irqs), (wfi_tw_fault h);
    first [exact Hpc | apply trap_pc_bit0
      | unfold hart_pc_bit0_clear, retire_waiting_wfi, retire_to; cbn [set_wait set_csr set_pc hart_pc];
        apply pc_bit0_add_const; [exact Hpc|reflexivity]].
Qed.

Local Ltac solve_pc_fallthrough :=
  match goal with
  | Hfetch : fetch_instr_using _ _ ?h0 _ (FetchOk ?len _ _ _ _) |- _ =>
      let Hlen := fresh "Hlen" in
      pose proof (fetch_ok_length_even _ _ _ _ _ _ _ _ _ Hfetch) as Hlen;
      apply pc_bit0_add_const;
      [eapply fetch_ok_pc_bit0_clear; exact Hfetch | destruct Hlen as [-> | ->]; reflexivity]
  end.

Theorem hart_step_using_preserves_pc_bit0 `{FloatOps}
    translate E (emit : HartOutcome -> HartEvent -> E) cfg irqs mtime h event h' :
  hart_step_using translate E emit cfg irqs mtime h event h' ->
  hart_pc_epc_alignment h -> hart_pc_bit0_clear h'.
Proof.
  intro Hstep. destruct Hstep; intros [Hpc Hepc]; try exact Hpc;
    try solve [apply trap_pc_bit0];
    try solve [now apply waiting_pc_bit0].
  all: unfold hart_pc_bit0_clear in *.
  all: try solve [unfold exec_mret, exec_sret; cbn beta zeta;
    cbn [hart_pc]; first [exact (proj1 Hepc) | exact (proj2 Hepc)]].
  all: try unfold h1; try unfold h2; try unfold next_pc.
  all: cbn [retire_to retire_csr_to set_pc set_csr set_tlb set_icache
    set_sbuf set_reservation set_wait write_freg hart_pc].
  all: try solve [solve_pc_fallthrough].
  all: try solve [
    match goal with
    | Htarget : (exists _, _ = I_JAL _ _ /\ _) \/ (exists _ _, _ = I_JALR _ _ _ /\ _) |- _ =>
        destruct Htarget as [[delta [-> ->]] | [base [delta [-> ->]]]];
        [apply pc_bit0_add; [exact Hpc|] | apply jump_mask_pc_bit0]
    end;
    match goal with Hfetch : fetch_instr_using _ _ _ _ (FetchOk _ _ (Some (I_JAL _ _)) _ _) |- _ =>
      exact (fetch_ok_pc_offset_even _ _ _ _ _ _ _ _ _ Hfetch)
    end].
  all: try solve [
    match goal with
    | |- bv_bit (if ?taken then bv_add _ _ else bv_add_Z _ _) 0 = false =>
        destruct taken; [apply pc_bit0_add; [exact Hpc|] | solve_pc_fallthrough]
    end;
    match goal with Hfetch : fetch_instr_using _ _ _ _ (FetchOk _ _ (Some (I_Branch _ _ _ _)) _ _) |- _ =>
      exact (fetch_ok_pc_offset_even _ _ _ _ _ _ _ _ _ Hfetch)
    end].
  unfold enter_wfi. destruct (cfg_wfi_is_nop cfg).
  - change (bv_bit (bv_add_Z (hart_pc h) len) 0 = false).
    solve_pc_fallthrough.
  - exact Hpc.
Qed.

Theorem reachable_board_current_pc_bit0_clear `{FloatOps}
    board pc dtb ram disk sectors sys :
  bv_bit pc 0 = false ->
  clos_refl_trans SysState
    (fun before after => exists ev, sys_step board before ev after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  BoardHartInvariant.board_harts_satisfy hart_pc_epc_alignment (sys_harts sys) /\
  BoardHartInvariant.board_harts_satisfy hart_pc_bit0_clear (sys_harts sys).
Proof.
  intros Hreset Hreachable.
  assert (Hbundle : BoardHartInvariant.board_harts_satisfy hart_pc_epc_alignment
      (sys_harts sys)).
  { eapply BoardHartInvariant.reachable_board_harts_satisfy with (board := board).
    - intros h rsrv [Hpc Hepc]. split; [exact Hpc|exact Hepc].
    - intros hid before h ev h' Hstep Halign. split.
      + unfold board_hart_step in Hstep.
        destruct (vb_sail_profile board).
        * eapply (hart_step_using_preserves_pc_bit0
            translate_addr_direct HartEvent (fun _ ev => ev)); [exact Hstep | exact Halign].
        * eapply (hart_step_using_preserves_pc_bit0
            translate_addr HartEvent (fun _ ev => ev)); [exact Hstep | exact Halign].
      + exact (BoardEpcAlignment.board_hart_step_preserves_epc_bit0
          board hid before h ev h' Hstep (proj2 Halign)).
    - intro hid. split; [exact Hreset|apply BoardEpcAlignment.reset_hart_epc_bit0_clear].
    - exact Hreachable. }
  split; [exact Hbundle|]. intros hid h Hlookup.
  exact (proj1 (Hbundle hid h Hlookup)).
Qed.

(** Current PC legalization follows at every boundary from an aligned reset. *)
Theorem reachable_board_current_pc_legal `{FloatOps}
    board pc dtb ram disk sectors sys hid h :
  bv_bit pc 0 = false ->
  clos_refl_trans SysState
    (fun before after => exists ev, sys_step board before ev after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_harts sys !! hid = Some h ->
  legalize_epc (hart_pc h) = hart_pc h.
Proof.
  intros Hreset Hreach Hlookup.
  apply hart_pc_bit0_clear_legalize.
  destruct (reachable_board_current_pc_bit0_clear board pc dtb ram disk sectors sys
    Hreset Hreach) as [_ Hpc].
  exact (Hpc hid h Hlookup).
Qed.
