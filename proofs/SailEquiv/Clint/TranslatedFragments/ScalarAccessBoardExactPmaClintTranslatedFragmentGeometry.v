(** * A translated page fragment cannot straddle a CLINT aperture boundary *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPagedFetchDirect
  ScalarAccessBoardExactPmaClintApertureEdges.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_direct_translation_page_offset cfg cs priv access tlb va walk pa tlb' :
  translate_addr_direct cfg cs tlb priv access va walk (TransOk pa tlb') ->
  bv_unsigned pa mod 4096 = bv_unsigned va mod 4096.
Proof.
  intro Htranslate. inversion Htranslate; subst; try reflexivity.
  all: apply (scalar_pte_compose_paddr_low_mod _ _ _ 12%N); lia.
Qed.

Lemma scalar_paged_first_range_in_page va w len rest :
  scalar_virtual_ranges true va w = (va, len) :: rest ->
  bv_unsigned va mod 4096 + Z.of_nat len <= 4096.
Proof.
  unfold scalar_virtual_ranges.
  set (off := bv_unsigned va mod 4096).
  assert (Hoff : 0 <= off < 4096) by (unfold off; apply Z.mod_pos_bound; lia).
  cbn [andb].
  destruct (4096 - off <? Z.of_nat (width_bytes w)) eqn:Hspill.
  - intros Hplan. inversion Hplan; subst. rewrite Z2Nat.id by lia. lia.
  - apply Z.ltb_ge in Hspill.
    intros Hplan. inversion Hplan; subst. lia.
Qed.

Theorem scalar_clint_translated_first_range_inside_aperture cfg cs priv access tlb va w len rest
    walk pa tlb' :
  scalar_virtual_ranges true va w = (va, len) :: rest ->
  translate_addr_direct cfg cs tlb priv access va walk (TransOk pa tlb') ->
  ~ scalar_clint_aperture_edge_crossing pa (Z.of_nat len).
Proof.
  intros Hplan Htranslate.
  pose proof (scalar_paged_first_range_in_page va w len rest Hplan) as Hfits.
  rewrite <- (scalar_direct_translation_page_offset cfg cs priv access tlb va walk pa tlb' Htranslate)
    in Hfits.
  pose proof (Z.div_mod (bv_unsigned pa) 4096 ltac:(lia)) as Hdecomp.
  pose proof (Z.mod_pos_bound (bv_unsigned pa) 4096 ltac:(lia)) as Hoffset.
  unfold scalar_clint_aperture_edge_crossing.
  intros [Hedge | Hedge].
  - assert (Hpage : bv_unsigned pa / 4096 < 8192) by lia. lia.
  - assert (Hpage : bv_unsigned pa / 4096 < 8384) by lia. lia.
Qed.
