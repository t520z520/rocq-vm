(** * Successful translation preserves the singleton-page range test *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart Sv39.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPagedFetchDirect.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_translated_single_page_range_iff cfg cs priv access tlb va walk pa tlb' w :
  translate_addr_direct cfg cs tlb priv access va walk (TransOk pa tlb') ->
  (bv_unsigned pa mod 4096 + width_bytes_Z w <= 4096 <->
   scalar_virtual_ranges true va w = [(va, width_bytes w)]).
Proof.
  intro Htranslate.
  assert (Hoffset : bv_unsigned pa mod 4096 = bv_unsigned va mod 4096).
  { inversion Htranslate; subst; try reflexivity.
    all: apply (scalar_pte_compose_paddr_low_mod _ _ _ 12%N); lia. }
  assert (Hfit_cut :
    (bv_unsigned pa mod 4096 + width_bytes_Z w <= 4096) <->
    (4096 - bv_unsigned va mod 4096 <? width_bytes_Z w) = false).
  { rewrite <- Hoffset, Z.ltb_ge. lia. }
  assert (Hcut_single :
    (4096 - bv_unsigned va mod 4096 <? width_bytes_Z w) = false <->
    scalar_virtual_ranges true va w = [(va, width_bytes w)]).
  { unfold scalar_virtual_ranges, width_bytes_Z.
    destruct (4096 - bv_unsigned va mod 4096 <? Z.of_nat (width_bytes w)) eqn:Hcut.
    - simpl. split; intro H; discriminate.
    - simpl. split; intros; reflexivity. }
  exact (iff_trans Hfit_cut Hcut_single).
Qed.
