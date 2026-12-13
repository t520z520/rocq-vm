(** * Shared FENCE.I decoding across the immediate and register field families *)
From Stdlib Require Import List Bool ZArith Lia.
From stdpp Require Import decidable bitvector.definitions list.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge.

Open Scope Z_scope.

Definition scalar_fencei_fields_word (imm : bv 12) (rs rd : bv 5) : word32 :=
  Z_to_bv 32 (0x100f + 2^20 * bv_unsigned imm + 2^15 * bv_unsigned rs + 2^7 * bv_unsigned rd).

Definition scalar_fencei_fields_instruction (imm : bv 12) (rs rd : bv 5) : ST.instruction :=
  ST.FENCEI (imm, ST.Regidx rs, ST.Regidx rd).

Local Instance instruction_eq : EqDecision ST.instruction := ST.Decidable_eq_instruction.

Local Definition fields_decode imm rs rd : bool :=
  match decode32 (scalar_fencei_fields_word imm rs rd),
        Sail.ext_decode (scalar_fencei_fields_word imm rs rd) with
  | Some I_FenceI, ST.Interface.Ret instruction =>
      bool_decide (instruction = scalar_fencei_fields_instruction imm rs rd)
  | _, _ => false
  end.

Local Lemma fields_decode_sound imm rs rd :
  fields_decode imm rs rd = true ->
  decode32 (scalar_fencei_fields_word imm rs rd) = Some I_FenceI /\
  Sail.ext_decode (scalar_fencei_fields_word imm rs rd) =
    ST.returnM (scalar_fencei_fields_instruction imm rs rd).
Proof.
  unfold fields_decode.
  destruct (decode32 (scalar_fencei_fields_word imm rs rd)) as [source|]; [|discriminate].
  destruct source; try discriminate.
  destruct (Sail.ext_decode (scalar_fencei_fields_word imm rs rd)) as [inst|T oc k];
    [|discriminate].
  intros Hdecode. apply bool_decide_eq_true in Hdecode. now subst inst.
Qed.

Local Lemma forallb_unsigned n (f : bv n -> bool) :
  forallb (fun z => f (Z_to_bv n z)) (seqZ 0 (2 ^ Z.of_N n)) = true ->
  forall x, f x = true.
Proof.
  rewrite forallb_forall. intros Hall x.
  assert (Hin : forall z, 0 <= z < 2 ^ Z.of_N n -> In z (seqZ 0 (2 ^ Z.of_N n))).
  { apply (proj1 (Forall_seqZ (fun z => In z (seqZ 0 (2 ^ Z.of_N n))) 0 _)).
    apply Forall_forall. auto. }
  specialize (Hall (bv_unsigned x) (Hin _ (bv_unsigned_in_range n x))).
  now rewrite Z_to_bv_bv_unsigned in Hall.
Qed.

Local Definition small_immediates_ok :=
  forallb (fun z => fields_decode (Z_to_bv 12 z) (Z_to_bv 5 0) (Z_to_bv 5 0))
    (seqZ 0 64).

Local Definition all_registers_ok :=
  forallb (fun x => forallb
    (fun y => fields_decode (Z_to_bv 12 0) (Z_to_bv 5 x) (Z_to_bv 5 y))
    (seqZ 0 32)) (seqZ 0 32).

Local Lemma small_immediates_decode : small_immediates_ok = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma all_registers_decode : all_registers_ok = true.
Proof. vm_compute. reflexivity. Qed.

Theorem scalar_fencei_fields_decode imm rs rd :
  (rs = Z_to_bv 5 0 /\ rd = Z_to_bv 5 0 /\ bv_unsigned imm < 64) \/ imm = Z_to_bv 12 0 ->
  decode32 (scalar_fencei_fields_word imm rs rd) = Some I_FenceI /\
  Sail.ext_decode (scalar_fencei_fields_word imm rs rd) =
    ST.returnM (scalar_fencei_fields_instruction imm rs rd).
Proof.
  intros Hfields. apply fields_decode_sound.
  destruct Hfields as [[Hrs [Hrd Himm]] | Hzero].
  - subst rs rd. pose proof small_immediates_decode as Hcheck.
    unfold small_immediates_ok in Hcheck. rewrite forallb_forall in Hcheck.
    assert (Hin : forall z, 0 <= z < 64 -> In z (seqZ 0 64)).
    { apply (proj1 (Forall_seqZ (fun z => In z (seqZ 0 64)) 0 64)).
      apply Forall_forall. auto. }
    pose proof (proj1 (bv_unsigned_in_range 12 imm)) as Hnonneg.
    specialize (Hcheck (bv_unsigned imm) (Hin _ (conj Hnonneg Himm))).
    now rewrite Z_to_bv_bv_unsigned in Hcheck.
  - subst imm. apply (forallb_unsigned 5 (fun y => fields_decode (Z_to_bv 12 0) rs y)).
    exact (forallb_unsigned 5
      (fun x => forallb (fun z => fields_decode (Z_to_bv 12 0) x (Z_to_bv 5 z))
        (seqZ 0 32)) all_registers_decode rs).
Qed.
