From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun.

Import ListNotations.
Open Scope Z_scope.

(* x0 is not a storage location in Sail. The other entries are typed names,
   not offsets into the generated register buckets. *)
Definition sail_xregs : list (option ST.register_bitvector_64) :=
  [None; Some ST.x1; Some ST.x2; Some ST.x3; Some ST.x4; Some ST.x5;
   Some ST.x6; Some ST.x7; Some ST.x8; Some ST.x9; Some ST.x10; Some ST.x11;
   Some ST.x12; Some ST.x13; Some ST.x14; Some ST.x15; Some ST.x16; Some ST.x17;
   Some ST.x18; Some ST.x19; Some ST.x20; Some ST.x21; Some ST.x22; Some ST.x23;
   Some ST.x24; Some ST.x25; Some ST.x26; Some ST.x27; Some ST.x28; Some ST.x29;
   Some ST.x30; Some ST.x31].

Definition sail_xreg (r : reg_id) : option ST.register_bitvector_64 :=
  nth (Z.to_nat (bv_unsigned r)) sail_xregs None.

Definition sail_xread (s : ST.regstate) (r : reg_id) : word64 :=
  match sail_xreg r with
  | None => Z_to_bv 64 0
  | Some x => ST.register_lookup (ST.R_bitvector_64 x) s
  end.

Definition sail_xwrite (s : ST.regstate) (r : reg_id) (v : word64) : ST.regstate :=
  match sail_xreg r with
  | None => s
  | Some x => ST.register_set (ST.R_bitvector_64 x) v s
  end.

Definition R_xregs (h : HartState) (s : ST.regstate) : Prop :=
  forall r, read_xreg h r = sail_xread s r.

Local Ltac split_z_interval z lo count :=
  lazymatch count with
  | O => lia
  | S ?n =>
    destruct (Z.eq_dec z lo) as [-> | ?];
    [| let next := eval compute in (lo + 1) in split_z_interval z next n]
  end.

Local Ltac xreg_cases r :=
  generalize (bv_unsigned_in_range 5 r);
  generalize (bv_unsigned r); intros z Hz;
  change (0 <= z < 32) in Hz;
  let count := eval compute in 32%nat in split_z_interval z 0 count.

Lemma sail_uint_unsigned n (r : mword n) : @uint n r = bv_unsigned r.
Proof.
  change (Z.of_N (Z.to_N (bv_unsigned r)) = bv_unsigned r).
  rewrite Z2N.id; [reflexivity|].
  apply (bv_unsigned_in_range _ r).
Qed.

Lemma sail_rX_bits_shape (r : reg_id) :
  Sail.rX_bits (ST.Regidx r) =
    match sail_xreg r with
    | None => ST.returnM Sail.zero_reg
    | Some x => SI.Next (SI.RegRead (ST.R_bitvector_64 x) None) (@ST.returnM word64)
    end.
Proof.
  unfold Sail.rX_bits, sail_xreg. rewrite (sail_uint_unsigned 5 r).
  change (Sail.rX (ST.Regno (bv_unsigned r))) with
    (@Sail.rX (ST.Regno (@bv_unsigned 5 r))).
  xreg_cases r; reflexivity.
Qed.

Lemma sail_wX_bits_shape (r : reg_id) (v : word64) :
  Sail.wX_bits (ST.Regidx r) v =
    match sail_xreg r with
    | None => ST.returnM tt
    | Some x => SI.Next (SI.RegWrite (ST.R_bitvector_64 x) None v) (fun _ => ST.returnM tt)
    end.
Proof.
  unfold Sail.wX_bits, sail_xreg. rewrite (sail_uint_unsigned 5 r).
  change (Sail.wX (ST.Regno (bv_unsigned r)) v) with
    (@Sail.wX (ST.Regno (@bv_unsigned 5 r)) v).
  xreg_cases r; reflexivity.
Qed.

Lemma sail_xreg_none r : sail_xreg r = None <-> bv_unsigned r = 0.
Proof.
  unfold sail_xreg. xreg_cases r; split; intro H; try reflexivity; discriminate H.
Qed.

Lemma sail_xreg_ordinal r x :
  sail_xreg r = Some x -> ST.num_of_register_bitvector_64 x = bv_unsigned r + 19.
Proof.
  unfold sail_xreg. xreg_cases r; intro H; inversion H; reflexivity.
Qed.

Lemma sail_xreg_ordinal_range r x :
  sail_xreg r = Some x -> 20 <= ST.num_of_register_bitvector_64 x <= 50.
Proof.
  intro Hx. pose proof (bv_unsigned_in_range 5 r) as Hr.
  change (0 <= bv_unsigned r < 32) in Hr.
  assert (bv_unsigned r <> 0) as Hnz.
  { intro Hz. apply sail_xreg_none in Hz. congruence. }
  apply sail_xreg_ordinal in Hx. lia.
Qed.

Lemma sail_xwrite_lookup_other s r v q :
  (forall x, sail_xreg r = Some x ->
    ST.register_beq q (ST.R_bitvector_64 x) = false) ->
  ST.register_lookup q (sail_xwrite s r v) = ST.register_lookup q s.
Proof.
  intro H. unfold sail_xwrite.
  destruct (sail_xreg r) eqn:Hx; [|reflexivity].
  now apply register_lookup_set_other, H.
Qed.

Lemma sail_xread_write_same s r v :
  sail_xread (sail_xwrite s r v) r =
  if bool_decide (bv_unsigned r = 0) then Z_to_bv 64 0 else v.
Proof.
  unfold sail_xread, sail_xwrite.
  destruct (sail_xreg r) as [x|] eqn:Hr.
  - rewrite bool_decide_false.
    + exact (register_lookup_set_same (ST.R_bitvector_64 x) v s).
    + intro Hz. apply sail_xreg_none in Hz. congruence.
  - apply sail_xreg_none in Hr. now rewrite Hr, bool_decide_true.
Qed.

Lemma sail_xread_write_other s r q v :
  q <> r -> sail_xread (sail_xwrite s r v) q = sail_xread s q.
Proof.
  intro Hne. unfold sail_xread, sail_xwrite.
  destruct (sail_xreg r) as [x|] eqn:Hr, (sail_xreg q) as [y|] eqn:Hq;
    try reflexivity.
  apply (register_lookup_set_other (ST.R_bitvector_64 x) (ST.R_bitvector_64 y) v s).
  change (ST.register_bitvector_64_beq y x = false).
  unfold ST.register_bitvector_64_beq. apply Z.eqb_neq.
  apply sail_xreg_ordinal in Hr, Hq. rewrite Hr, Hq. intro H.
  apply Hne, bv_eq. lia.
Qed.

Lemma R_xregs_write h s r v :
  R_xregs h s -> R_xregs (write_xreg h r v) (sail_xwrite s r v).
Proof.
  intros HR q. destruct (decide (q = r)) as [->|Hne].
  - rewrite sail_xread_write_same.
    unfold read_xreg, write_xreg.
    destruct (bool_decide (bv_unsigned r = 0)); cbn; [reflexivity|].
    now rewrite bool_decide_true.
  - rewrite sail_xread_write_other by exact Hne. rewrite <- HR.
    unfold write_xreg.
    destruct (bool_decide (bv_unsigned r = 0)); [reflexivity|].
    unfold read_xreg. cbn.
    destruct (bool_decide (bv_unsigned q = 0)); [reflexivity|].
    now rewrite bool_decide_false by exact Hne.
Qed.

Lemma sail_rX_bits_runs fallback s r :
  exists tr, sail_run (with_registers fallback) (Sail.rX_bits (ST.Regidx r))
    s (sail_xread s r) s tr.
Proof.
  rewrite sail_rX_bits_shape. unfold sail_xread.
  destruct (sail_xreg r); eexists.
  - econstructor; [reflexivity | constructor].
  - replace (Z_to_bv 64 0) with Sail.zero_reg by (apply bv_eq; reflexivity).
    constructor.
Qed.

Lemma sail_wX_bits_runs fallback s r v :
  exists tr, sail_run (with_registers fallback) (Sail.wX_bits (ST.Regidx r) v)
    s tt (sail_xwrite s r v) tr.
Proof.
  rewrite sail_wX_bits_shape. unfold sail_xwrite.
  destruct (sail_xreg r); eexists.
  - econstructor; [reflexivity | constructor].
  - constructor.
Qed.

Definition sail_xunary (rs rd : reg_id) (f : word64 -> word64) : ST.M ST.ExecutionResult :=
  ST.Defs.bind (Sail.rX_bits (ST.Regidx rs)) (fun x =>
    ST.Defs.bind (Sail.wX_bits (ST.Regidx rd) (f x)) (fun _ => ST.returnM Sail.RETIRE_SUCCESS)).

Definition sail_xbinary (rs1 rs2 rd : reg_id) (f : word64 -> word64 -> word64) :
    ST.M ST.ExecutionResult :=
  ST.Defs.bind (Sail.rX_bits (ST.Regidx rs1)) (fun x =>
    ST.Defs.bind (Sail.rX_bits (ST.Regidx rs2)) (fun y =>
      ST.Defs.bind (Sail.wX_bits (ST.Regidx rd) (f x y)) (fun _ => ST.returnM Sail.RETIRE_SUCCESS))).

Lemma sail_xunary_agrees fallback h s rs rd f :
  R_xregs h s ->
  let v := f (read_xreg h rs) in
  exists tr, sail_run (with_registers fallback) (sail_xunary rs rd f)
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v'. unfold v'. rewrite HR.
  set (v := f (sail_xread s rs)).
  destruct (sail_rX_bits_runs fallback s rs) as [tr1 Hr].
  destruct (sail_wX_bits_runs fallback s rd v) as [tr2 Hw].
  exists (tr1 ++ (tr2 ++ []))%list.
  split; [|now apply R_xregs_write].
  unfold sail_xunary. eapply sail_run_bind; [exact Hr |].
  eapply sail_run_bind; [exact Hw | constructor].
Qed.

Lemma sail_xbinary_agrees fallback h s rs1 rs2 rd f :
  R_xregs h s ->
  let v := f (read_xreg h rs1) (read_xreg h rs2) in
  exists tr, sail_run (with_registers fallback) (sail_xbinary rs1 rs2 rd f)
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd v) tr /\
    R_xregs (write_xreg h rd v) (sail_xwrite s rd v).
Proof.
  intros HR v'. unfold v'. rewrite !HR.
  set (v := f (sail_xread s rs1) (sail_xread s rs2)).
  destruct (sail_rX_bits_runs fallback s rs1) as [tr1 Hr1].
  destruct (sail_rX_bits_runs fallback s rs2) as [tr2 Hr2].
  destruct (sail_wX_bits_runs fallback s rd v) as [tr3 Hw].
  exists (tr1 ++ (tr2 ++ (tr3 ++ [])))%list.
  split; [|now apply R_xregs_write].
  unfold sail_xbinary.
  eapply sail_run_bind; [exact Hr1 |].
  eapply sail_run_bind; [exact Hr2 |].
  eapply sail_run_bind; [exact Hw | constructor].
Qed.
