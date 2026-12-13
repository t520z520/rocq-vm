(** Shared decoder certificate for ordinary FENCE encodings with arbitrary
    register fields, mode bits, and predecessor/successor masks. *)
From Stdlib Require Import List Bool ZArith Lia.
From stdpp Require Import decidable bitvector.definitions list.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge.

Open Scope Z_scope.

Definition scalar_fence_modes_fields_word
    (mode pred succ : bv 4) (rs rd : bv 5) : word32 :=
  Z_to_bv 32 (0x0f + 2^28 * bv_unsigned mode + 2^24 * bv_unsigned pred +
    2^20 * bv_unsigned succ + 2^15 * bv_unsigned rs + 2^7 * bv_unsigned rd).

Definition scalar_fence_modes_fields_source
    (mode pred succ : bv 4) (_rs _rd : bv 5) : Instr :=
  I_Fence mode pred succ.

Definition scalar_fence_modes_fields_sail
    (mode pred succ : bv 4) (rs rd : bv 5) : ST.instruction :=
  if bool_decide
      (mode = Z_to_bv 4 8 /\ pred = Z_to_bv 4 3 /\ succ = Z_to_bv 4 3 /\
       rs = Z_to_bv 5 0 /\ rd = Z_to_bv 5 0)
  then ST.FENCE_TSO tt
  else ST.FENCE (mode, pred, succ, ST.Regidx rs, ST.Regidx rd).

Local Instance instruction_eq : EqDecision ST.instruction := ST.Decidable_eq_instruction.

Local Definition fields_decode (mode pred succ : bv 4) (rs rd : bv 5) : bool :=
  match decode32 (scalar_fence_modes_fields_word mode pred succ rs rd),
        Sail.ext_decode (scalar_fence_modes_fields_word mode pred succ rs rd) with
  | Some (I_Fence fm source_pred source_succ), ST.Interface.Ret instruction =>
      bool_decide (fm = mode /\ source_pred = pred /\ source_succ = succ) &&
      bool_decide (instruction = scalar_fence_modes_fields_sail mode pred succ rs rd)
  | _, _ => false
  end.

Local Lemma fields_decode_sound mode pred succ rs rd :
  fields_decode mode pred succ rs rd = true ->
  decode32 (scalar_fence_modes_fields_word mode pred succ rs rd) =
    Some (scalar_fence_modes_fields_source mode pred succ rs rd) /\
  Sail.ext_decode (scalar_fence_modes_fields_word mode pred succ rs rd) =
    ST.returnM (scalar_fence_modes_fields_sail mode pred succ rs rd).
Proof.
  unfold fields_decode, scalar_fence_modes_fields_source.
  destruct (decode32 (scalar_fence_modes_fields_word mode pred succ rs rd))
    as [source|]; [|discriminate].
  destruct source; try discriminate.
  destruct (Sail.ext_decode (scalar_fence_modes_fields_word mode pred succ rs rd))
    as [inst|T oc k]; [|discriminate].
  rewrite andb_true_iff. intros [Hsource Hsail].
  apply bool_decide_eq_true in Hsource. apply bool_decide_eq_true in Hsail.
  destruct Hsource as (-> & -> & ->). now subst inst.
Qed.

Local Definition all_fields_ok :=
  forallb (fun m => forallb (fun p => forallb (fun q =>
    forallb (fun x => forallb (fun y =>
      fields_decode (Z_to_bv 4 m) (Z_to_bv 4 p) (Z_to_bv 4 q)
        (Z_to_bv 5 x) (Z_to_bv 5 y)) (seqZ 0 32)) (seqZ 0 32))
    (seqZ 0 16)) (seqZ 0 16)) (seqZ 0 16).

Local Lemma all_fields_decode : all_fields_ok = true.
Proof. vm_compute. reflexivity. Qed.

Theorem scalar_fence_modes_fields_decode mode pred succ rs rd :
  decode32 (scalar_fence_modes_fields_word mode pred succ rs rd) =
    Some (scalar_fence_modes_fields_source mode pred succ rs rd) /\
  Sail.ext_decode (scalar_fence_modes_fields_word mode pred succ rs rd) =
    ST.returnM (scalar_fence_modes_fields_sail mode pred succ rs rd).
Proof.
  apply fields_decode_sound.
  pose proof all_fields_decode as Hcheck.
  unfold all_fields_ok in Hcheck.
  rewrite !forallb_forall in Hcheck.
  assert (Hin : forall n z, 0 <= z < 2 ^ Z.of_N n -> In z (seqZ 0 (2 ^ Z.of_N n))).
  { intros n z Hz. apply (proj1 (Forall_seqZ
      (fun z => In z (seqZ 0 (2 ^ Z.of_N n))) 0 _)).
    apply Forall_forall. intros k Hk. exact Hk. }
  pose proof (bv_unsigned_in_range 4 mode) as Hmode.
  pose proof (bv_unsigned_in_range 4 pred) as Hpred.
  pose proof (bv_unsigned_in_range 4 succ) as Hsucc.
  pose proof (bv_unsigned_in_range 5 rs) as Hrs.
  pose proof (bv_unsigned_in_range 5 rd) as Hrd.
  change (0 <= bv_unsigned mode < 16) in Hmode.
  change (0 <= bv_unsigned pred < 16) in Hpred.
  change (0 <= bv_unsigned succ < 16) in Hsucc.
  change (0 <= bv_unsigned rs < 32) in Hrs.
  change (0 <= bv_unsigned rd < 32) in Hrd.
  specialize (Hcheck (bv_unsigned mode) (Hin 4 _ Hmode)).
  specialize (Hcheck (bv_unsigned pred) (Hin 4 _ Hpred)).
  specialize (Hcheck (bv_unsigned succ) (Hin 4 _ Hsucc)).
  specialize (Hcheck (bv_unsigned rs) (Hin 5 _ Hrs)).
  specialize (Hcheck (bv_unsigned rd) (Hin 5 _ Hrd)).
  now rewrite !Z_to_bv_bv_unsigned in Hcheck.
Qed.
