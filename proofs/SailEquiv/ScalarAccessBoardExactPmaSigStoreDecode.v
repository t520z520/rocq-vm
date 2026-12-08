(** * Native signature-generator store classes and device effects *)
From Stdlib Require Import Bool ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSigStoreRouteFocused.

Open Scope Z_scope.

Inductive scalar_sig_store_target :=
| ScalarSigVersion
| ScalarSigPlatform
| ScalarSigRejected.

Definition scalar_sig_native_store_target (pa : paddr) (w : AccessWidth) : scalar_sig_store_target :=
  match w with
  | W4 =>
      if range_contains sail_sig_base sail_sig_size pa W4 && is_aligned pa W4 then
        match bv_unsigned pa - sail_sig_base with
        | 0 => ScalarSigVersion
        | 4 => ScalarSigPlatform
        | _ => ScalarSigRejected
        end
      else ScalarSigRejected
  | _ => ScalarSigRejected
  end.

Lemma scalar_sig_native_store_decoded pa w data st :
  sail_sig_transaction (BusStore pa w data) st =
  match scalar_sig_native_store_target pa w with
  | ScalarSigVersion => (BusOk (Z_to_bv 64 0), st)
  | ScalarSigPlatform =>
      match sail_sig_platform_write st data with
      | Some st' => (BusOk (Z_to_bv 64 0), st')
      | None => (BusFault, st)
      end
  | ScalarSigRejected => (BusFault, st)
  end.
Proof.
  destruct w; try reflexivity.
  cbn [sail_sig_transaction scalar_sig_native_store_target].
  destruct (range_contains sail_sig_base sail_sig_size pa W4 && is_aligned pa W4); [|reflexivity].
  destruct (bv_unsigned pa - sail_sig_base) as [|[p|p|]|p]; try reflexivity.
  destruct p as [p|p|]; try reflexivity.
  destruct p; reflexivity.
Qed.

Lemma scalar_sig_native_store_version pa w :
  scalar_sig_native_store_target pa w = ScalarSigVersion <->
  pa = scalar_board_sig_version_write_pa_focused /\ w = W4.
Proof.
  split.
  - destruct w; try discriminate.
    unfold scalar_sig_native_store_target.
    destruct (range_contains sail_sig_base sail_sig_size pa W4 && is_aligned pa W4); [|discriminate].
    destruct (bv_unsigned pa - sail_sig_base) as [|p|p] eqn:Hoffset.
    2: { destruct p; try destruct p; try destruct p; discriminate. }
    2: discriminate.
    intros _. split; [|reflexivity].
    apply bv_eq. unfold scalar_board_sig_version_write_pa_focused.
    change (bv_unsigned pa = sail_sig_base).
    clear - Hoffset. lia.
  - intros [-> ->]. reflexivity.
Qed.

Lemma scalar_sig_native_store_platform pa w :
  scalar_sig_native_store_target pa w = ScalarSigPlatform <->
  pa = scalar_board_sig_platform_write_pa_focused /\ w = W4.
Proof.
  split.
  - destruct w; try discriminate.
    unfold scalar_sig_native_store_target.
    destruct (range_contains sail_sig_base sail_sig_size pa W4 && is_aligned pa W4); [|discriminate].
    destruct (bv_unsigned pa - sail_sig_base) as [|p|p] eqn:Hoffset; [discriminate| |discriminate].
    destruct p as [p|p|]; try discriminate.
    destruct p as [p|p|]; try discriminate.
    destruct p; try discriminate.
    intros _. split; [|reflexivity].
    apply bv_eq. unfold scalar_board_sig_platform_write_pa_focused.
    change (bv_unsigned pa = sail_sig_base + 4).
    clear - Hoffset. lia.
  - intros [-> ->]. reflexivity.
Qed.
