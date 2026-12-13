(** * An integer LOAD source decode supplies the common compressed load shape *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import IrqEquivMtiComposition ScalarAccessRvcOrdinaryLoadDecode.

Open Scope Z_scope.

Local Lemma rvc_source_load_quadrant_funct3 half w signed rd rs imm :
  decode16 half = Some (I_Load w signed rd rs imm) ->
  (bv_unsigned (bv_extract 0 2 half) = 0 \/
   (bv_unsigned (bv_extract 0 2 half) = 2 /\ bv_unsigned (bv_extract 7 5 half) <> 0)) /\
  (bv_unsigned (bv_extract 13 3 half) = 2 \/ bv_unsigned (bv_extract 13 3 half) = 3).
Proof.
  intro Hdecoded.
  pose proof (bv_unsigned_in_range 2 (bv_extract 0 2 half)) as Hq_range.
  pose proof (bv_unsigned_in_range 3 (bv_extract 13 3 half)) as Hf_range.
  change (0 <= bv_unsigned (bv_extract 0 2 half) < 4) in Hq_range.
  change (0 <= bv_unsigned (bv_extract 13 3 half) < 8) in Hf_range.
  set (q := bv_unsigned (bv_extract 0 2 half)).
  set (f := bv_unsigned (bv_extract 13 3 half)).
  assert (Hq : q = 0 \/ q = 1 \/ q = 2 \/ q = 3) by (fold q in Hq_range; lia).
  assert (Hf : f = 0 \/ f = 1 \/ f = 2 \/ f = 3 \/ f = 4 \/ f = 5 \/ f = 6 \/ f = 7)
    by (fold f in Hf_range; lia).
  unfold decode16 in Hdecoded. cbn beta zeta in Hdecoded. fold q f in Hdecoded.
  destruct Hq as [Hq | [Hq | [Hq | Hq]]]; rewrite Hq in Hdecoded; try discriminate Hdecoded.
  all: destruct Hf as [Hf | [Hf | [Hf | [Hf | [Hf | [Hf | [Hf | Hf]]]]]]];
    rewrite Hf in Hdecoded; cbn beta iota zeta in Hdecoded.
  all: try solve [
    repeat match type of Hdecoded with
    | context [if ?b then _ else _] => destruct b in Hdecoded
    end; discriminate Hdecoded].
  - exact (conj (or_introl Hq) (or_introl Hf)).
  - exact (conj (or_introl Hq) (or_intror Hf)).
  - pose proof (bv_unsigned_in_range 2 (bv_extract 10 2 half)) as Hd_range.
    change (0 <= bv_unsigned (bv_extract 10 2 half) < 4) in Hd_range.
    set (op := bv_unsigned (bv_extract 10 2 half)) in *.
    assert (Hop : op = 0 \/ op = 1 \/ op = 2 \/ op = 3) by lia.
    destruct Hop as [Hop | [Hop | [Hop | Hop]]]; rewrite Hop in Hdecoded;
      try discriminate Hdecoded.
    pose proof (bv_unsigned_in_range 2 (bv_extract 5 2 half)) as Hminor_range.
    change (0 <= bv_unsigned (bv_extract 5 2 half) < 4) in Hminor_range.
    set (minor := bv_unsigned (bv_extract 5 2 half)) in *.
    assert (Hminor : minor = 0 \/ minor = 1 \/ minor = 2 \/ minor = 3) by lia.
    destruct (bv_bit half 12), Hminor as [Hm | [Hm | [Hm | Hm]]];
      rewrite Hm in Hdecoded; discriminate Hdecoded.
  - destruct (bool_decide (bv_unsigned (bv_extract 7 5 half) = 0)) eqn:Hrd
      in Hdecoded; [discriminate Hdecoded |].
    apply bool_decide_eq_false_1 in Hrd.
    exact (conj (or_intror (conj Hq Hrd)) (or_introl Hf)).
  - destruct (bool_decide (bv_unsigned (bv_extract 7 5 half) = 0)) eqn:Hrd
      in Hdecoded; [discriminate Hdecoded |].
    apply bool_decide_eq_false_1 in Hrd.
    exact (conj (or_intror (conj Hq Hrd)) (or_intror Hf)).
Qed.

Theorem rvc_ordinary_load_bits_from_source_decode half w signed rd rs imm :
  decode16 half = Some (I_Load w signed rd rs imm) ->
  rvc_ordinary_load_bits half.
Proof.
  intro Hdecode.
  destruct (rvc_source_load_quadrant_funct3 half w signed rd rs imm Hdecode)
    as ([Hq | (Hq & Hrd)] & [Hf | Hf]).
  all: match type of Hq with
    | _ = ?q =>
        assert (Hoq : bv_extract 0 2 half = Z_to_bv 2 q)
          by (apply bv_eq; rewrite Hq; reflexivity)
    end.
  all: match type of Hf with
    | _ = ?f =>
        assert (Hof : bv_extract 13 3 half = Z_to_bv 3 f)
          by (apply bv_eq; rewrite Hf; reflexivity)
    end.
  all: pose proof (bv_bit_extract_gen 16 0 2 half 1 ltac:(lia)) as Hstack;
    change (bv_bit (bv_extract 0 2 half) 1 = bv_bit half 1) in Hstack;
    pose proof (bv_bit_extract_gen 16 13 3 half 0 ltac:(lia)) as Hwide;
    change (bv_bit (bv_extract 13 3 half) 0 = bv_bit half 13) in Hwide;
    unfold rvc_ordinary_load_bits; rewrite <- Hstack, <- Hwide.
  all: rewrite Hoq, Hof; split; [reflexivity |]; split; [reflexivity |].
  all: intro HasStack; first [discriminate HasStack | exact Hrd].
Qed.
