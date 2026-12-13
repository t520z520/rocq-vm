(** * First accepted CLINT word in a two-page scalar access *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardClintWordWindowRoute
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_clint_translated_accepted_first_word cfg cs priv access tlb va w len second
    walk pa tlb' :
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv access va walk (TransOk pa tlb') ->
  scalar_uniform_width pa len = W4 ->
  scalar_clint_window pa (width_bytes_Z W4) ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  w = W8 /\ len = 4%nat /\ bv_unsigned pa = 0x0200BFFC.
Proof.
  intros Hplan Htranslate Hwidth Hwindow Haccept.
  pose proof
    (scalar_direct_translation_page_offset cfg cs priv access tlb va walk pa tlb' Htranslate)
    as Hoffset.
  pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)) as Hbound.
  unfold scalar_virtual_ranges in Hplan. cbn [andb] in Hplan.
  destruct (4096 - bv_unsigned va mod 4096 <? Z.of_nat (width_bytes w))
    eqn:Hspill; [|discriminate].
  apply Z.ltb_lt in Hspill.
  assert (Hlen : Z.to_nat (4096 - bv_unsigned va mod 4096) = len) by congruence.
  assert (Hroom : Z.of_nat len = 4096 - bv_unsigned va mod 4096).
  { rewrite <- Hlen. apply Z2Nat.id. lia. }
  unfold scalar_uniform_width in Hwidth.
  destruct ((bv_unsigned pa mod 8 =? 0) && (Z.of_nat len mod 8 =? 0))%bool;
    [discriminate|].
  destruct ((bv_unsigned pa mod 4 =? 0) && (Z.of_nat len mod 4 =? 0))%bool eqn:Hword.
  2: { destruct ((bv_unsigned pa mod 2 =? 0) && (Z.of_nat len mod 2 =? 0))%bool;
      discriminate. }
  apply Bool.andb_true_iff in Hword as [_ Hmultiple].
  apply Z.eqb_eq in Hmultiple.
  pose proof (Z.div_mod (Z.of_nat len) 4 ltac:(lia)) as Hdiv.
  assert (Hw : w = W8).
  { destruct w; cbn [width_bytes] in Hspill; try lia; reflexivity. }
  subst w. cbn [width_bytes] in Hspill.
  assert (Hz : Z.of_nat len = 4) by lia.
  split; [reflexivity|]. split; [lia|].
  assert (Hpage : bv_unsigned pa mod 4096 = 4092) by lia.
  pose proof (scalar_clint_window_native_register_rejection pa W4 Hwindow) as Hdecoder.
  change (scalar_clint_native_register_rejected pa W4 <->
    ~ scalar_clint_word_register_offset (bv_unsigned pa - 0x02000000)) in Hdecoder.
  assert (Hregister : scalar_clint_word_register_offset (bv_unsigned pa - 0x02000000)).
  { assert (Hdec : Decision (scalar_clint_word_register_offset (bv_unsigned pa - 0x02000000)))
      by (unfold scalar_clint_word_register_offset; apply _).
    destruct Hdec as [Hregister | Hreject]; [exact Hregister|].
    exfalso. apply Haccept, Hdecoder, Hreject. }
  unfold scalar_clint_word_register_offset in Hregister.
  destruct Hregister as [Hreg|[Hreg|[Hreg|[Hreg|Hreg]]]]; [| | | |lia];
    replace (bv_unsigned pa) with (0x02000000 +
      (bv_unsigned pa - 0x02000000)) in Hpage by lia;
    rewrite Hreg in Hpage; vm_compute in Hpage; discriminate.
Qed.
