(** * Shared decoder certificate for all FENCE modes and masks with zero register fields *)
From Stdlib Require Import List Bool ZArith Lia.
From stdpp Require Import decidable bitvector.definitions list.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge.

Open Scope Z_scope.

Definition scalar_fence_modes_word (mode pred succ : bv 4) : word32 :=
  Z_to_bv 32 (0x0f + 2^28 * bv_unsigned mode + 2^24 * bv_unsigned pred + 2^20 * bv_unsigned succ).

Definition scalar_fence_modes_source (mode pred succ : bv 4) : Instr :=
  I_Fence mode pred succ.

Definition scalar_fence_modes_sail (mode pred succ : bv 4) : ST.instruction :=
  if bool_decide (mode = Z_to_bv 4 8 /\ pred = Z_to_bv 4 3 /\ succ = Z_to_bv 4 3)
  then ST.FENCE_TSO tt
  else ST.FENCE (mode, pred, succ, Sail.zreg, Sail.zreg).

Local Instance instruction_eq : EqDecision ST.instruction := ST.Decidable_eq_instruction.

Local Definition modes_decode mode pred succ :=
  match decode32 (scalar_fence_modes_word mode pred succ),
        Sail.ext_decode (scalar_fence_modes_word mode pred succ) with
  | Some (I_Fence fm source_pred source_succ), ST.Interface.Ret instruction =>
      bool_decide (fm = mode /\ source_pred = pred /\ source_succ = succ) &&
      bool_decide (instruction = scalar_fence_modes_sail mode pred succ)
  | _, _ => false
  end.

Local Lemma modes_decode_sound mode pred succ :
  modes_decode mode pred succ = true ->
  decode32 (scalar_fence_modes_word mode pred succ) = Some (scalar_fence_modes_source mode pred succ) /\
  Sail.ext_decode (scalar_fence_modes_word mode pred succ) = ST.returnM (scalar_fence_modes_sail mode pred succ).
Proof.
  unfold modes_decode, scalar_fence_modes_source.
  destruct (decode32 (scalar_fence_modes_word mode pred succ)) as [source|]; [|discriminate].
  destruct source; try discriminate.
  destruct (Sail.ext_decode (scalar_fence_modes_word mode pred succ)) as [inst|T oc k];
    [|discriminate].
  rewrite andb_true_iff. intros [Hsource Hsail].
  apply bool_decide_eq_true in Hsource. apply bool_decide_eq_true in Hsail.
  destruct Hsource as (-> & -> & ->). now subst inst.
Qed.

Local Definition all_modes_ok :=
  forallb (fun m => forallb (fun p =>
    forallb (fun q => modes_decode (Z_to_bv 4 m) (Z_to_bv 4 p) (Z_to_bv 4 q))
      (seqZ 0 16)) (seqZ 0 16)) (seqZ 0 16).

Local Lemma all_modes_decode : all_modes_ok = true.
Proof. vm_compute. reflexivity. Qed.

Theorem scalar_fence_modes_decode mode pred succ :
  decode32 (scalar_fence_modes_word mode pred succ) = Some (scalar_fence_modes_source mode pred succ) /\
  Sail.ext_decode (scalar_fence_modes_word mode pred succ) = ST.returnM (scalar_fence_modes_sail mode pred succ).
Proof.
  apply modes_decode_sound.
  pose proof (bv_unsigned_in_range 4 mode) as Hmode.
  change (0 <= bv_unsigned mode < 16) in Hmode.
  pose proof (bv_unsigned_in_range 4 pred) as Hpred.
  pose proof (bv_unsigned_in_range 4 succ) as Hsucc.
  change (0 <= bv_unsigned pred < 16) in Hpred.
  change (0 <= bv_unsigned succ < 16) in Hsucc.
  pose proof all_modes_decode as Hcheck.
  unfold all_modes_ok in Hcheck.
  rewrite forallb_forall in Hcheck.
  assert (Hin : forall z, 0 <= z < 16 -> In z (seqZ 0 16)).
  { apply (proj1 (Forall_seqZ (fun z => In z (seqZ 0 16)) 0 16)).
    apply Forall_forall. auto. }
  specialize (Hcheck (bv_unsigned mode) (Hin _ Hmode)).
  rewrite forallb_forall in Hcheck.
  specialize (Hcheck (bv_unsigned pred) (Hin _ Hpred)).
  rewrite forallb_forall in Hcheck.
  specialize (Hcheck (bv_unsigned succ) (Hin _ Hsucc)).
  now rewrite !Z_to_bv_bv_unsigned in Hcheck.
Qed.
