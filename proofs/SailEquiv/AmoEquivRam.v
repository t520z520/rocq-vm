From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From Riscv Require sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast IntArith.
From RocqVMProofs.SailEquiv Require Import AmoEquiv_Op SailBridge RamChunks.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Module SI := ST.Interface.

Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Sail AMO access profile                                            *)
(* ------------------------------------------------------------------ *)

(* Reverse of [AmoEquiv_Op.vm_amoop], for constructing the Sail-side AMO
   from the VM's [AmoOp] carried by [BusAMO]. *)
Definition sail_amoop_of_vm (op : AmoOp) : ST.amoop :=
  match op with
  | AmoSwap => ST.AMOSWAP
  | AmoAdd  => ST.AMOADD
  | AmoXor  => ST.AMOXOR
  | AmoAnd  => ST.AMOAND
  | AmoOr   => ST.AMOOR
  | AmoMin  => ST.AMOMIN
  | AmoMax  => ST.AMOMAX
  | AmoMinu => ST.AMOMINU
  | AmoMaxu => ST.AMOMAXU
  end.

Lemma vm_amoop_of_sail_amoop op :
  AmoEquiv_Op.vm_amoop (sail_amoop_of_vm op) = Some op.
Proof. destruct op; reflexivity. Qed.

(* This is the exact access value used by [Sail.execute_AMO]:
     Atomic (op, aq, rl, Data, Data). *)
Definition sail_amo_access (op : ST.amoop) (aq rl : bool) :
    ST.MemoryAccessType ST.mem_payload :=
  ST.Atomic (op, aq, rl, ST.Data, ST.Data).

(* In the generated body the read call passes
     aq, (aq && rl), true
   to [mem_read], while the write call passes
     (aq && rl), rl, true
   to [mem_write_value].  The following are the resulting read/write kinds.

   Note that the final [true] is the generated read [res] / write [con]
   flag, not an "atomic" boolean.  Atomicity is carried by the
   [Atomic (...)] [MemoryAccessType] value above. *)
Definition sail_amo_read_kind_value (aq rl : bool) : ST.read_kind :=
  if aq then
    if rl then ST.Read_RISCV_reserved_strong_acquire
    else ST.Read_RISCV_reserved_acquire
  else ST.Read_RISCV_reserved.

Definition sail_amo_write_kind_value (aq rl : bool) : ST.write_kind :=
  if andb aq rl then ST.Write_RISCV_conditional_strong_release
  else if rl then ST.Write_RISCV_conditional_release
  else ST.Write_RISCV_conditional.

Lemma sail_amo_read_kind_exact aq rl :
  Sail.read_kind_of_flags aq (andb aq rl) true =
  ST.returnM (sail_amo_read_kind_value aq rl).
Proof. destruct aq, rl; reflexivity. Qed.

Lemma sail_amo_write_kind_exact aq rl :
  Sail.write_kind_of_flags (andb aq rl) rl true =
  ST.returnM (sail_amo_write_kind_value aq rl).
Proof. destruct aq, rl; reflexivity. Qed.

Definition sail_amo_read_request (op : ST.amoop) (aq rl : bool)
    (pa : paddr) (w : AccessWidth) : SI.MemReq.t :=
  SI.MemReq.make
    (ST.AK_Read (sail_amo_read_kind_value aq rl, sail_amo_access op aq rl))
    pa tt (Z.to_N (width_bytes_Z w)) 0%N.

Definition sail_amo_write_request (op : ST.amoop) (aq rl : bool)
    (pa : paddr) (w : AccessWidth) : SI.MemReq.t :=
  SI.MemReq.make
    (ST.AK_Write (sail_amo_write_kind_value aq rl, sail_amo_access op aq rl))
    pa tt (Z.to_N (width_bytes_Z w)) 0%N.

Lemma sail_amo_read_request_atomic op aq rl pa w :
  SI.MemReq.access_kind (sail_amo_read_request op aq rl pa w) =
    ST.AK_Read
      (sail_amo_read_kind_value aq rl,
       ST.Atomic (op, aq, rl, ST.Data, ST.Data)).
Proof. reflexivity. Qed.

Lemma sail_amo_write_request_atomic op aq rl pa w :
  SI.MemReq.access_kind (sail_amo_write_request op aq rl pa w) =
    ST.AK_Write
      (sail_amo_write_kind_value aq rl,
       ST.Atomic (op, aq, rl, ST.Data, ST.Data)).
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Pure uninterrupted read/compute/write fragment                     *)
(* ------------------------------------------------------------------ *)

(* One atomic AMO occupies one Sail instruction but is represented here as a
   pure fragment: read the width-many bytes, apply the generated Sail AMO
   operator, then write the resulting width-many bytes.  No other step may be
   interleaved.  This is a value projection, not a claim about the eventual
   event trace or reservation semantics. *)

Definition sail_amo_old_word (ram : RamState) (pa : paddr)
    (w : AccessWidth) : word64 :=
  le_bytes_to_word64 (mem_read_bytes ram pa (width_bytes w)).

Definition sail_amo_new_word (op : AmoOp) (ram : RamState) (pa : paddr)
    (w : AccessWidth) (rs2 : word64) : word64 :=
  match w with
  | W4 =>
      @Sail.zero_extend' 32 64
        (@AmoEquiv_Op.sail_amo_stored (sail_amoop_of_vm op) 32
           (bv_extract 0 32 (sail_amo_old_word ram pa W4))
           (bv_extract 0 32 rs2))
  | W8 =>
      @AmoEquiv_Op.sail_amo_stored (sail_amoop_of_vm op) 64
        (sail_amo_old_word ram pa W8) rs2
  | _ => Z_to_bv 64 0
  end.

Definition sail_amo_fragment (op : AmoOp) (ram : RamState) (pa : paddr)
    (w : AccessWidth) (rs2 : word64) : word64 * RamState :=
  let old_v := sail_amo_old_word ram pa w in
  let new_v := sail_amo_new_word op ram pa w rs2 in
  (old_v, mem_write_bytes ram pa (word_to_le_bytes w new_v)).

Lemma sail_amo_new_word_aw4 op ram pa rs2 :
  sail_amo_new_word op ram pa W4 rs2 =
    eval_amo AW4 op (sail_amo_old_word ram pa W4) rs2.
Proof.
  unfold sail_amo_new_word, sail_amo_old_word.
  apply AmoEquiv_Op.sail_amo_stored_aw4, vm_amoop_of_sail_amoop.
Qed.

Lemma sail_amo_new_word_aw8 op ram pa rs2 :
  sail_amo_new_word op ram pa W8 rs2 =
    eval_amo AW8 op (sail_amo_old_word ram pa W8) rs2.
Proof.
  unfold sail_amo_new_word, sail_amo_old_word.
  apply AmoEquiv_Op.sail_amo_stored_aw8, vm_amoop_of_sail_amoop.
Qed.

Lemma sail_amo_fragment_aw4 op ram pa rs2 :
  sail_amo_fragment op ram pa W4 rs2 =
    (le_bytes_to_word64 (mem_read_bytes ram pa 4),
     mem_write_bytes ram pa
       (word_to_le_bytes W4
          (eval_amo AW4 op
             (le_bytes_to_word64 (mem_read_bytes ram pa 4)) rs2))).
Proof.
  unfold sail_amo_fragment, sail_amo_old_word.
  rewrite sail_amo_new_word_aw4. reflexivity.
Qed.

Lemma sail_amo_fragment_aw8 op ram pa rs2 :
  sail_amo_fragment op ram pa W8 rs2 =
    (le_bytes_to_word64 (mem_read_bytes ram pa 8),
     mem_write_bytes ram pa
       (word_to_le_bytes W8
          (eval_amo AW8 op
             (le_bytes_to_word64 (mem_read_bytes ram pa 8)) rs2))).
Proof.
  unfold sail_amo_fragment, sail_amo_old_word.
  rewrite sail_amo_new_word_aw8. reflexivity.
Qed.

(* The write side has exactly the architectural width.  These follow from
   [RAM.length_word_to_le_bytes] and record the old/new width split. *)
Lemma sail_amo_write_length_aw4 op ram pa rs2 :
  length (word_to_le_bytes W4
    (eval_amo AW4 op (sail_amo_old_word ram pa W4) rs2)) = 4%nat.
Proof. apply length_word_to_le_bytes. Qed.

Lemma sail_amo_write_length_aw8 op ram pa rs2 :
  length (word_to_le_bytes W8
    (eval_amo AW8 op (sail_amo_old_word ram pa W8) rs2)) = 8%nat.
Proof. apply length_word_to_le_bytes. Qed.

(* For W4 the VM bus response is a 64-bit zero-extended old word, while the
   Sail read value is the 32-bit payload.  This records the exact relation. *)
Lemma sail_amo_old_word_low32 ram pa :
  bv_extract 0 32 (sail_amo_old_word ram pa W4) =
    Z_to_bv 32 (little_endian_to_bv 8 (mem_read_bytes ram pa 4)).
Proof.
  unfold sail_amo_old_word, le_bytes_to_word64.
  apply bv_eq.
  rewrite bv_extract_0_unsigned.
  pose proof (little_endian_to_bv_bound 8 (mem_read_bytes ram pa 4)) as Hb.
  change (@length (bv 8) (mem_read_bytes ram pa 4)) with
    (@length byte (mem_read_bytes ram pa 4)) in Hb.
  rewrite length_mem_read_bytes in Hb.
  change (0 <= little_endian_to_bv 8 (mem_read_bytes ram pa 4) < 2 ^ (4 * 8)) in Hb.
  rewrite Z_to_bv_small by
    (change (0 <= little_endian_to_bv 8 (mem_read_bytes ram pa 4) <
      18446744073709551616); lia).
  rewrite bv_wrap_small by
    (change (0 <= little_endian_to_bv 8 (mem_read_bytes ram pa 4) <
      4294967296); lia).
  rewrite Z_to_bv_small by
    (change (0 <= little_endian_to_bv 8 (mem_read_bytes ram pa 4) <
      4294967296); lia).
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Sequential RAM correspondence                                      *)
(* ------------------------------------------------------------------ *)

(* Both supported widths: the VM's single [BusAMO] step is exactly the
   uninterrupted Sail-style read/compute/write fragment. *)
Lemma ram_amo_matches_sail_fragment_aw4 base size pa op d ram :
  range_contains base size pa W4 = true ->
  ram_bus_step base size (BusAMO pa W4 op d) ram
    (BusOk (fst (sail_amo_fragment op ram pa W4 d)))
    (snd (sail_amo_fragment op ram pa W4 d)).
Proof.
  intro Hr. unfold sail_amo_fragment.
  rewrite sail_amo_new_word_aw4.
  change (BusOk (le_bytes_to_word64 (mem_read_bytes ram pa 4)),
          mem_write_bytes ram pa
            (word_to_le_bytes W4
               (eval_amo AW4 op
                  (le_bytes_to_word64 (mem_read_bytes ram pa 4)) d)))
    with (let old_bs := mem_read_bytes ram pa (width_bytes W4) in
          let old_v := le_bytes_to_word64 old_bs in
          let new_v := eval_amo AW4 op old_v d in
          let new_bs := word_to_le_bytes W4 new_v in
          (BusOk old_v, mem_write_bytes ram pa new_bs)).
  eapply Ram_AMO; [exact Hr | left; split; reflexivity].
Qed.

Lemma ram_amo_matches_sail_fragment_aw8 base size pa op d ram :
  range_contains base size pa W8 = true ->
  ram_bus_step base size (BusAMO pa W8 op d) ram
    (BusOk (fst (sail_amo_fragment op ram pa W8 d)))
    (snd (sail_amo_fragment op ram pa W8 d)).
Proof.
  intro Hr. unfold sail_amo_fragment.
  rewrite sail_amo_new_word_aw8.
  change (BusOk (le_bytes_to_word64 (mem_read_bytes ram pa 8)),
          mem_write_bytes ram pa
            (word_to_le_bytes W8
               (eval_amo AW8 op
                  (le_bytes_to_word64 (mem_read_bytes ram pa 8)) d)))
    with (let old_bs := mem_read_bytes ram pa (width_bytes W8) in
          let old_v := le_bytes_to_word64 old_bs in
          let new_v := eval_amo AW8 op old_v d in
          let new_bs := word_to_le_bytes W8 new_v in
          (BusOk old_v, mem_write_bytes ram pa new_bs)).
  eapply Ram_AMO; [exact Hr | right; split; reflexivity].
Qed.

Lemma ram_amo_success_explicit_aw4 base size pa op d ram :
  range_contains base size pa W4 = true ->
  ram_bus_step base size (BusAMO pa W4 op d) ram
    (BusOk (le_bytes_to_word64 (mem_read_bytes ram pa 4)))
    (mem_write_bytes ram pa
      (word_to_le_bytes W4
        (eval_amo AW4 op
           (le_bytes_to_word64 (mem_read_bytes ram pa 4)) d))).
Proof.
  intro Hr.
  eapply Ram_AMO; [exact Hr | left; split; reflexivity].
Qed.

Lemma ram_amo_success_explicit_aw8 base size pa op d ram :
  range_contains base size pa W8 = true ->
  ram_bus_step base size (BusAMO pa W8 op d) ram
    (BusOk (le_bytes_to_word64 (mem_read_bytes ram pa 8)))
    (mem_write_bytes ram pa
      (word_to_le_bytes W8
        (eval_amo AW8 op
           (le_bytes_to_word64 (mem_read_bytes ram pa 8)) d))).
Proof.
  intro Hr.
  eapply Ram_AMO; [exact Hr | right; split; reflexivity].
Qed.

(* Any successful BusAMO step is the same old-return/new-write value. *)
Lemma ram_amo_success_unique_aw4 base size pa op d ram old ram' :
  ram_bus_step base size (BusAMO pa W4 op d) ram (BusOk old) ram' ->
  old = le_bytes_to_word64 (mem_read_bytes ram pa 4) /\
  ram' = mem_write_bytes ram pa
    (word_to_le_bytes W4
       (eval_amo AW4 op
          (le_bytes_to_word64 (mem_read_bytes ram pa 4)) d)).
Proof.
  intro H. inversion H; subst; try discriminate.
  destruct H8 as [[_ Haw] | [Hbad _]]; [| discriminate Hbad].
  subst aw. cbn [width_bytes] in *.
  subst old_bs old_v new_v new_bs.
  split; reflexivity.
Qed.

Lemma ram_amo_success_unique_aw8 base size pa op d ram old ram' :
  ram_bus_step base size (BusAMO pa W8 op d) ram (BusOk old) ram' ->
  old = le_bytes_to_word64 (mem_read_bytes ram pa 8) /\
  ram' = mem_write_bytes ram pa
    (word_to_le_bytes W8
       (eval_amo AW8 op
          (le_bytes_to_word64 (mem_read_bytes ram pa 8)) d)).
Proof.
  intro H. inversion H; subst; try discriminate.
  destruct H8 as [[Hbad _] | [_ Haw]]; [discriminate Hbad |].
  subst aw. cbn [width_bytes] in *.
  subst old_bs old_v new_v new_bs.
  split; reflexivity.
Qed.

(* [RAM.v] failure semantics: for a BusAMO request, [Ram_OutOfRange] fires
   exactly when the range check fails or the width is neither W4 nor W8, and
   it leaves RAM unchanged.  In particular an in-range W4/W8 request has no
   BusFault successor. *)
Lemma ram_amo_fault_exact base size pa w op d ram ram' :
  ram_bus_step base size (BusAMO pa w op d) ram BusFault ram' <->
  (range_contains base size pa w = false \/
   (w <> W4 /\ w <> W8)) /\ ram' = ram.
Proof.
  split.
  - intro H. inversion H; subst; try discriminate. auto.
  - intros [Hcond ->]. eapply Ram_OutOfRange. cbn. exact Hcond.
Qed.

(* Exact step relation for W4: an in-range request has exactly the successful
   Sail-fragment successor and no fault. *)
Theorem ram_amo_exact_aw4 base size pa op d ram :
  range_contains base size pa W4 = true ->
  forall resp ram',
    ram_bus_step base size (BusAMO pa W4 op d) ram resp ram' <->
    resp = BusOk (le_bytes_to_word64 (mem_read_bytes ram pa 4)) /\
    ram' = mem_write_bytes ram pa
      (word_to_le_bytes W4
         (eval_amo AW4 op
            (le_bytes_to_word64 (mem_read_bytes ram pa 4)) d)).
Proof.
  intros Hr resp ram'. split.
  - destruct resp.
    + intro H. apply ram_amo_success_unique_aw4 in H as [-> ->].
      split; reflexivity.
    + intro H. exfalso.
      apply ram_amo_fault_exact in H. destruct H as [Hcond _].
      destruct Hcond as [Hfalse | [Hbad _]]; [congruence |].
      apply Hbad; reflexivity.
  - intros [-> ->]. apply ram_amo_success_explicit_aw4, Hr.
Qed.

Theorem ram_amo_exact_aw8 base size pa op d ram :
  range_contains base size pa W8 = true ->
  forall resp ram',
    ram_bus_step base size (BusAMO pa W8 op d) ram resp ram' <->
    resp = BusOk (le_bytes_to_word64 (mem_read_bytes ram pa 8)) /\
    ram' = mem_write_bytes ram pa
      (word_to_le_bytes W8
         (eval_amo AW8 op
            (le_bytes_to_word64 (mem_read_bytes ram pa 8)) d)).
Proof.
  intros Hr resp ram'. split.
  - destruct resp.
    + intro H. apply ram_amo_success_unique_aw8 in H as [-> ->].
      split; reflexivity.
    + intro H. exfalso.
      apply ram_amo_fault_exact in H. destruct H as [Hcond _].
      destruct Hcond as [Hfalse | [_ Hbad]]; [congruence |].
      apply Hbad; reflexivity.
  - intros [-> ->]. apply ram_amo_success_explicit_aw8, Hr.
Qed.

(* Width note for the VM side: [BusAMO] carries only the [AccessWidth].
   The [AtomicWidth] used by [Ram_AMO] is existential in the relation and is
   forced by the constructor premise to AW4 for W4 and AW8 for W8.  Thus the
   two width cases above are exhaustive for the RAM step. *)
