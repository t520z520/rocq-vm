(** * Pointwise writes of the configured RV64 pmpcfg0 and pmpcfg2 registers *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import BitOps Types.
From RocqVM.ISA Require Import PMP CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  SailIrqUpdate CsrEquiv_PlainRw Sv39EquivTlbFill ScalarAccessPmpcfgByte.

Open Scope Z_scope.

Definition scalar_sail_pmpcfg_reg : ST.register :=
  ST.R_vector_64_bitvector_8 ST.pmpcfg_n.

Definition scalar_pmpcfg_register_base (second : bool) : Z := if second then 8 else 0.

Definition scalar_pmpcfg_register_input_byte (v : word64) (i : Z) : mword 8 :=
  autocast (T := mword) (@subrange_vec_dec 64 v (8 * i + 7) (8 * i)).

Lemma scalar_pmpcfg_register_input_byte_extract v i :
  0 <= i < 8 ->
  scalar_pmpcfg_register_input_byte v i = bv_extract (Z.to_N (8 * i)) 8 v.
Proof.
  intro Hr.
  assert (Hi : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) by lia.
  destruct Hi as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
    first [reflexivity |
      unfold scalar_pmpcfg_register_input_byte, subrange_vec_dec;
      rewrite !autocast_refl; unfold to_word_idx, MachineWord.slice;
      rewrite MachineWord.cast_idx_refl; reflexivity].
Qed.

Definition scalar_pmpcfg_register_write_entry s base i v :=
  let slots := ST.register_lookup scalar_sail_pmpcfg_reg s in
  let next := legalize_pmpcfg_byte (vec_access_dec slots (base + i))
    (scalar_pmpcfg_register_input_byte v i) in
  ST.register_set scalar_sail_pmpcfg_reg (vec_update_dec slots (base + i) next) s.

Fixpoint scalar_pmpcfg_register_write_entries s base i v (count : nat) :=
  match count with
  | O => s
  | S remaining =>
    scalar_pmpcfg_register_write_entries (scalar_pmpcfg_register_write_entry s base i v)
      base (i + 1) v remaining
  end.

Definition scalar_pmpcfg_register_write_state second s v :=
  scalar_pmpcfg_register_write_entries s (scalar_pmpcfg_register_base second) 0 v 8.

Local Definition scalar_sail_pmpcfg_register_write_body base (v : word64) i (_ : unit) : ST.M unit :=
  if (base + i <? Sail.sys_pmp_usable_count) then
    ST.Defs.bind (ST.Defs.read_reg scalar_sail_pmpcfg_reg) (fun slots =>
      ST.Defs.bind (ST.Defs.read_reg scalar_sail_pmpcfg_reg) (fun old =>
        ST.Defs.bind (Sail.pmpWriteCfg (vec_access_dec old (base + i))
          (scalar_pmpcfg_register_input_byte v i)) (fun entry =>
            ST.Defs.write_reg scalar_sail_pmpcfg_reg (vec_update_dec slots (base + i) entry))))
  else ST.returnM tt.

Local Lemma scalar_sail_pmpcfg_register_write_body_exact fallback s base v i :
  base + i < 16 ->
  exists tr, sail_run (with_registers fallback)
    (scalar_sail_pmpcfg_register_write_body base v i tt) s tt
    (scalar_pmpcfg_register_write_entry s base i v) tr.
Proof.
  intro Hr.
  unfold scalar_sail_pmpcfg_register_write_body.
  assert (Hactive : (base + i <? Sail.sys_pmp_usable_count) = true).
  { apply Z.ltb_lt. exact Hr. }
  rewrite Hactive.
  unfold scalar_pmpcfg_register_write_entry.
  eexists. econstructor; [reflexivity|]. cbn beta.
  econstructor; [reflexivity|]. cbn beta.
  rewrite sail_pmpcfg_write_byte_exact, bind_returnM_m.
  econstructor; [reflexivity|constructor].
Qed.

Local Lemma scalar_sail_pmpcfg_register_write_loop_exact fallback base v count :
  0 <= base <= 8 ->
  forall s i, 0 <= i -> i + Z.of_nat count = 8 ->
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.foreach_ZM_up' i 7 1 count tt (scalar_sail_pmpcfg_register_write_body base v))
    s tt (scalar_pmpcfg_register_write_entries s base i v count) tr.
Proof.
  intro Hbase. induction count as [|count IH]; intros s i Hlo Hend.
  - assert (Hi : i = 8) by lia. subst i.
    exists nil. constructor.
  - rewrite Nat2Z.inj_succ in Hend.
    assert (Hi : i <= 7) by lia.
    rewrite (ST.Defs.unroll_foreach_ZM_up' ST.exception unit i 7 1 count tt
      (scalar_sail_pmpcfg_register_write_body base v) Hi).
    cbn [ST.Defs.bind0 scalar_pmpcfg_register_write_entries].
    eapply SailIrqUpdate.bind_exists.
    + apply scalar_sail_pmpcfg_register_write_body_exact. lia.
    + cbn beta. apply IH; lia.
Qed.

Theorem sail_pmpcfg_register_write_exact fallback (second : bool) s (v : word64) :
  exists tr, sail_run (with_registers fallback) (Sail.pmpWriteCfgReg (if second then 2 else 0) v)
    s tt (scalar_pmpcfg_register_write_state second s v) tr.
Proof.
  pose proof (scalar_sail_pmpcfg_register_write_loop_exact fallback (scalar_pmpcfg_register_base second)
    v 8 ltac:(destruct second; cbn [scalar_pmpcfg_register_base]; lia) s 0 ltac:(lia) eq_refl) as Hloop.
  destruct second; exact Hloop.
Qed.

Definition scalar_pmpcfg_register_at s j : bv 8 :=
  vec_access_dec (ST.register_lookup scalar_sail_pmpcfg_reg s) j.

Local Lemma scalar_pmpcfg_register_write_entry_at s base i v j :
  0 <= base + i < 64 -> 0 <= j < 64 ->
  scalar_pmpcfg_register_at (scalar_pmpcfg_register_write_entry s base i v) j =
  if Z.eq_dec j (base + i) then
    legalize_pmpcfg_byte (scalar_pmpcfg_register_at s (base + i))
      (scalar_pmpcfg_register_input_byte v i)
  else scalar_pmpcfg_register_at s j.
Proof.
  intros Hi Hj.
  unfold scalar_pmpcfg_register_at, scalar_pmpcfg_register_write_entry.
  rewrite register_lookup_set_same, sv39_vec_access_dec_update by lia.
  reflexivity.
Qed.

Local Lemma scalar_pmpcfg_register_write_entries_at base v count :
  0 <= base <= 8 ->
  forall s i j, 0 <= i -> i + Z.of_nat count <= 8 -> 0 <= j < 64 ->
  scalar_pmpcfg_register_at (scalar_pmpcfg_register_write_entries s base i v count) j =
  if decide (base + i <= j < base + i + Z.of_nat count) then
    legalize_pmpcfg_byte (scalar_pmpcfg_register_at s j)
      (scalar_pmpcfg_register_input_byte v (j - base))
  else scalar_pmpcfg_register_at s j.
Proof.
  intro Hbase. induction count as [|count IH]; intros s i j Hi Hcount Hj.
  - cbn [scalar_pmpcfg_register_write_entries].
    rewrite decide_False by lia. reflexivity.
  - rewrite Nat2Z.inj_succ in Hcount |- *.
    cbn [scalar_pmpcfg_register_write_entries].
    rewrite IH by lia. rewrite scalar_pmpcfg_register_write_entry_at by lia.
    destruct (Z.eq_dec j (base + i)) as [Heq | Hneq].
    + subst j.
      rewrite decide_False by lia. rewrite decide_True by lia.
      replace (base + i - base) with i by lia. reflexivity.
    + destruct (decide (base + i <= j < base + i + Z.succ (Z.of_nat count))) as [Hin | Hout].
      all: repeat first [rewrite decide_True by lia | rewrite decide_False by lia].
      all: reflexivity.
Qed.

Theorem scalar_pmpcfg_register_write_state_at second s v j :
  0 <= j < 64 ->
  let base := scalar_pmpcfg_register_base second in
  scalar_pmpcfg_register_at (scalar_pmpcfg_register_write_state second s v) j =
  if decide (base <= j < base + 8) then
    legalize_pmpcfg_byte (scalar_pmpcfg_register_at s j)
      (bv_extract (Z.to_N (8 * (j - base))) 8 v)
  else scalar_pmpcfg_register_at s j.
Proof.
  intros Hj base.
  unfold scalar_pmpcfg_register_write_state. fold base.
  rewrite scalar_pmpcfg_register_write_entries_at by (try lia; destruct second; cbn [base scalar_pmpcfg_register_base]; lia).
  replace (base + 0) with base by lia.
  destruct (decide (base <= j < base + 8)) as [Hin | Hout].
  - repeat rewrite decide_True by lia.
    now rewrite scalar_pmpcfg_register_input_byte_extract by lia.
  - repeat rewrite decide_False by lia. reflexivity.
Qed.
