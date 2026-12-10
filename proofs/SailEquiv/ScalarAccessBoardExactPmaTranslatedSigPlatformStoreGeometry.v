(** * The focused SIG platform write PA forces W8 misalignment and stays in the aperture *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessTranslatedAlignment.

Open Scope Z_scope.

Local Definition pa := scalar_board_sig_platform_write_pa_focused.

Theorem scalar_exact_board_translated_sig_platform_write_w8_geometry
    cfg cs tlb priv va walk tlb' :
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  range_contains sail_sig_base sail_sig_size pa W8 = true /\
  is_aligned va W8 = false.
Proof.
  intro Htranslate.
  assert (Hrange : range_contains sail_sig_base sail_sig_size pa W8 = true).
  { unfold range_contains, pa, scalar_board_sig_platform_write_pa_focused.
    unfold sail_sig_base, sail_sig_size.
    rewrite Z_to_bv_unsigned.
    apply bool_decide_eq_true. vm_compute; lia. }
  assert (Hphysical : is_aligned pa W8 = false).
  { unfold is_aligned, pa, scalar_board_sig_platform_write_pa_focused.
    apply bool_decide_eq_false. vm_compute; discriminate. }
  split; [exact Hrange|].
  destruct (is_aligned va W8) eqn:Hvirtual; [|reflexivity].
  pose proof (translate_addr_direct_success_preserves_alignment cfg cs tlb priv
    AccStore va walk pa tlb' W8 Htranslate Hvirtual) as Hpreserved.
  rewrite Hphysical in Hpreserved. discriminate.
Qed.
