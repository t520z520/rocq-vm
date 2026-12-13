(** * Soundness of the runner's fast RAM operations *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast IntArith.
From RocqVM.Exec Require Import Runner FastMem.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule.

Import ListNotations.
Open Scope Z_scope.

Local Lemma runner_next_byte_unsigned (pa : paddr) :
  bv_unsigned pa + 1 < bv_modulus 64 ->
  bv_unsigned (bv_add_Z pa 1) = bv_unsigned pa + 1.
Proof.
  intro H. rewrite bv_add_Z_unsigned, bv_wrap_small; [reflexivity|].
  pose proof (bv_unsigned_in_range 64 pa). lia.
Qed.

Lemma runner_read_bytes_agree exec mem (pa : paddr) n :
  runner_memory_agrees exec mem ->
  bv_unsigned pa + Z.of_nat n <= bv_modulus 64 ->
  fmem_read_bytes exec (bv_unsigned pa) n = mem_read_bytes mem pa n.
Proof.
  intros Hrel. revert pa. induction n as [|n IH]; intros pa Hbound; [reflexivity|].
  simpl. rewrite Hrel. f_equal.
  destruct n as [|n]; [reflexivity|].
  rewrite Nat2Z.inj_succ in Hbound.
  rewrite <- runner_next_byte_unsigned by (rewrite Nat2Z.inj_succ in Hbound; lia).
  apply IH. rewrite runner_next_byte_unsigned, Nat2Z.inj_succ by lia. lia.
Qed.

Local Lemma runner_write_byte_agrees exec mem (pa : paddr) b :
  runner_memory_agrees exec mem ->
  runner_memory_agrees (fmem_write_byte exec (bv_unsigned pa) b) (<[pa := b]> mem).
Proof.
  intros Hrel q. unfold fmem_write_byte, fmem_read_byte.
  destruct (decide (q = pa)) as [->|Hdistinct].
  - rewrite (lookup_insert_eq exec (bv_unsigned pa) b), (lookup_insert_eq mem pa b).
    reflexivity.
  - assert (Hnat : bv_unsigned pa <> bv_unsigned q).
    { intro Heq. apply Hdistinct. apply bv_eq. congruence. }
    transitivity (fmem_read_byte exec (bv_unsigned q)).
    + unfold fmem_read_byte.
      f_equal. apply lookup_insert_ne. exact Hnat.
    + rewrite (Hrel q).
      f_equal. symmetry. apply lookup_insert_ne. congruence.
Qed.

Lemma runner_write_bytes_agree exec mem (pa : paddr) bytes :
  runner_memory_agrees exec mem ->
  bv_unsigned pa + Z.of_nat (length bytes) <= bv_modulus 64 ->
  runner_memory_agrees (fmem_write_bytes exec (bv_unsigned pa) bytes)
    (mem_write_bytes mem pa bytes).
Proof.
  revert exec mem pa. induction bytes as [|b bytes IH]; intros exec mem pa Hrel Hbound; [exact Hrel|].
  change (bv_unsigned pa + Z.of_nat (S (length bytes)) <= bv_modulus 64) in Hbound.
  rewrite Nat2Z.inj_succ in Hbound.
  simpl. destruct bytes as [|b' bytes]; [now apply runner_write_byte_agrees|].
  change (bv_unsigned pa + Z.succ (Z.of_nat (S (length bytes))) <= bv_modulus 64) in Hbound.
  rewrite Nat2Z.inj_succ in Hbound.
  assert (Hnext : bv_unsigned (bv_add_Z pa 1) = bv_unsigned pa + 1)
    by (apply runner_next_byte_unsigned; lia).
  rewrite <- Hnext. apply IH.
  - now apply runner_write_byte_agrees.
  - rewrite Hnext. change (bv_unsigned pa + 1 + Z.of_nat (S (length bytes)) <= bv_modulus 64).
    rewrite Nat2Z.inj_succ. lia.
Qed.

Theorem exec_ram_step_sound base size req exec mem response exec' :
  base + size <= bv_modulus 64 ->
  runner_memory_agrees exec mem ->
  exec_ram_step base size req exec = (response, exec') ->
  exists mem', ram_bus_step base size req mem response mem' /\ runner_memory_agrees exec' mem'.
Proof.
  intros Hboard Hrel Hexec.
  destruct req as [pa w kind|pa w data|pa w op data]; cbn [exec_ram_step] in Hexec;
    destruct (range_contains base size pa w) eqn:Hrange;
    try solve [inversion Hexec; subst; exists mem; split; [apply Ram_OutOfRange; simpl; auto|exact Hrel]];
    assert (Hbound : bv_unsigned pa + Z.of_nat (width_bytes w) <= bv_modulus 64)
      by (unfold range_contains in Hrange; apply bool_decide_eq_true_1 in Hrange;
        unfold width_bytes_Z in Hrange; lia).
  - rewrite (runner_read_bytes_agree _ _ _ _ Hrel Hbound) in Hexec.
    inversion Hexec; subst. exists mem. split; [now apply Ram_Load|exact Hrel].
  - inversion Hexec; subst.
    exists (mem_write_bytes mem pa (word_to_le_bytes w data)).
    split; [now apply Ram_Store|].
    apply runner_write_bytes_agree; [exact Hrel|now rewrite length_word_to_le_bytes].
  - destruct w;
      try solve [inversion Hexec; subst; exists mem; split; [apply Ram_OutOfRange; simpl; auto; right; split; discriminate|exact Hrel]].
    + change (bv_unsigned pa + Z.of_nat 4 <= bv_modulus 64) in Hbound.
      rewrite (runner_read_bytes_agree _ _ _ 4 Hrel Hbound) in Hexec.
      set (old := le_bytes_to_word64 (mem_read_bytes mem pa 4)) in Hexec.
      set (bytes := word_to_le_bytes W4 (IntArith.eval_amo AW4 op old data)) in Hexec.
      change ((BusOk old, fmem_write_bytes exec (bv_unsigned pa) bytes) = (response, exec')) in Hexec.
      injection Hexec as <- <-. exists (mem_write_bytes mem pa bytes).
      split.
      * eapply Ram_AMO with (aw := AW4); [exact Hrange | now left].
      * apply (runner_write_bytes_agree exec mem pa bytes Hrel).
        unfold bytes. now rewrite length_word_to_le_bytes.
    + change (bv_unsigned pa + Z.of_nat 8 <= bv_modulus 64) in Hbound.
      rewrite (runner_read_bytes_agree _ _ _ 8 Hrel Hbound) in Hexec.
      set (old := le_bytes_to_word64 (mem_read_bytes mem pa 8)) in Hexec.
      set (bytes := word_to_le_bytes W8 (IntArith.eval_amo AW8 op old data)) in Hexec.
      change ((BusOk old, fmem_write_bytes exec (bv_unsigned pa) bytes) = (response, exec')) in Hexec.
      injection Hexec as <- <-. exists (mem_write_bytes mem pa bytes).
      split.
      * eapply Ram_AMO with (aw := AW8); [exact Hrange | now right].
      * apply (runner_write_bytes_agree exec mem pa bytes Hrel).
        unfold bytes. now rewrite length_word_to_le_bytes.
Qed.
