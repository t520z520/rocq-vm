(** * High-fragment classification for a paged floating-point store with a low CLINT word *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus
  ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstWord
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaTranslatedHighStoreRangePmaCases
  ScalarAccessSourceTranslationTotal.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Inductive scalar_exact_board_high_store_word_fault (cs : CsrState) (eff : PrivilegeMode) :
    TransResult -> Prop :=
| ScalarHighStoreWordTranslationFault exc :
    scalar_exact_board_high_store_word_fault cs eff (TransFault exc)
| ScalarHighStoreWordPmaFault pa tlb :
    pma_check_range cfg pa 4 AccStore false false = None ->
    scalar_exact_board_high_store_word_fault cs eff (TransOk pa tlb)
| ScalarHighStoreWordSigFault pa tlb :
    range_contains sail_sig_base sail_sig_size pa W4 = true ->
    pmp_check (csr_pmp cs) eff pa W4 AccStore = false ->
    scalar_exact_board_high_store_word_fault cs eff (TransOk pa tlb)
| ScalarHighStoreWordClintFault pa tlb :
    scalar_clint_window pa 4 ->
    (pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
      scalar_clint_native_register_rejected pa W4) ->
    scalar_exact_board_high_store_word_fault cs eff (TransOk pa tlb)
| ScalarHighStoreWordRamFault pa tlb fault :
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 4 = true ->
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa 4 pma_ram_attrs) = Some fault ->
    scalar_exact_board_high_store_word_fault cs eff (TransOk pa tlb).

Inductive scalar_exact_board_high_store_word_route (cs : CsrState) (eff : PrivilegeMode) :
    TransResult -> Prop :=
| ScalarHighStoreWordFault result :
    scalar_exact_board_high_store_word_fault cs eff result ->
    scalar_exact_board_high_store_word_route cs eff result
| ScalarHighStoreWordSigSuccess pa tlb :
    range_contains sail_sig_base sail_sig_size pa W4 = true ->
    pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
    scalar_exact_board_high_store_word_route cs eff (TransOk pa tlb)
| ScalarHighStoreWordClintSuccess pa tlb :
    scalar_clint_window pa 4 ->
    ~ scalar_clint_native_register_rejected pa W4 ->
    pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
    scalar_exact_board_high_store_word_route cs eff (TransOk pa tlb)
| ScalarHighStoreWordRamSuccess pa tlb :
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 4 = true ->
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa 4 pma_ram_attrs) = None ->
    pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
    scalar_exact_board_high_store_word_route cs eff (TransOk pa tlb).

Theorem scalar_exact_board_translated_high_store_word_classify
    cs priv tlb va second walk result :
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore (fst second) walk result ->
  scalar_exact_board_high_store_word_route cs (effective_priv cs priv AccStore) result.
Proof.
  intros Hplan Hwalk.
  destruct result as [pa tlb' | exc]; [|constructor; constructor].
  pose proof (scalar_exact_board_translated_high_store_range_pma_cases
    cs priv tlb va W8 4%nat second walk pa tlb' Hplan Hwalk) as Hpma.
  assert (Hlength : snd second = 4%nat).
  { now destruct (scalar_paged_w8_first_four_split va second Hplan) as [_ ->]. }
  rewrite Hlength in Hpma.
  change (Z.of_nat 4) with 4 in Hpma.
  destruct Hpma as [Hnone | [(_ & Hsig) | [(_ & Hclint) | (_ & Hram)]]].
  - apply ScalarHighStoreWordFault. now apply ScalarHighStoreWordPmaFault.
  - assert (Hrange : range_contains sail_sig_base sail_sig_size pa W4 = true).
    { rewrite Hsig. vm_compute. reflexivity. }
    destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa W4 AccStore) eqn:Hallow.
    + now apply ScalarHighStoreWordSigSuccess.
    + apply ScalarHighStoreWordFault. now apply ScalarHighStoreWordSigFault.
  - destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa W4 AccStore) eqn:Hallow.
    + assert (Hdecision : Decision (scalar_clint_native_register_rejected pa W4))
        by (unfold scalar_clint_native_register_rejected; apply _).
      destruct Hdecision as [Hreject | Haccept].
      * apply ScalarHighStoreWordFault. apply ScalarHighStoreWordClintFault; [exact Hclint | intros; exact Hreject].
      * now apply ScalarHighStoreWordClintSuccess.
    + apply ScalarHighStoreWordFault. apply ScalarHighStoreWordClintFault; [exact Hclint | intro Hallowed; congruence].
  - assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 4 = true).
    { apply bool_decide_true. exact Hram. }
    destruct (scalar_first_denied
      (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa 4 pma_ram_attrs))
      as [fault |] eqn:Hdenied.
    + apply ScalarHighStoreWordFault. now apply ScalarHighStoreWordRamFault with fault.
    + apply ScalarHighStoreWordRamSuccess; [exact Hrange | exact Hdenied |].
      assert (Hwidth : scalar_uniform_width pa 4 = W4).
      { pose proof (scalar_paged_second_range_page_aligned va W8 4%nat second Hplan) as Hpage.
        pose proof (scalar_direct_translation_page_offset cfg cs priv AccStore tlb
          (fst second) walk pa tlb' Hwalk) as Hoffset.
        assert (Hpa : bv_unsigned pa mod 4 = 0).
        { rewrite (Znumtheory.Zmod_div_mod 4 4096)
            by (try lia; exists 1024; reflexivity).
          now rewrite Hoffset, Hpage. }
        unfold scalar_uniform_width.
        change (Z.of_nat 4 mod 8 =? 0) with false.
        now rewrite Bool.andb_false_r, Hpa. }
      unfold scalar_physical_checks in Hdenied.
      rewrite Hwidth in Hdenied.
      change (scalar_aligned_odd_range pa 4)
        with ((bv_unsigned pa mod 4 =? 0) && false)%bool in Hdenied.
      rewrite Bool.andb_false_r in Hdenied.
      change (scalar_first_denied
        [(bv_add_Z pa 0, W4,
          pmp_check (csr_pmp cs) (effective_priv cs priv AccStore)
            (bv_add_Z pa 0) W4 AccStore)] = None) in Hdenied.
      rewrite bv_add_Z_0 in Hdenied.
      destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa W4 AccStore);
        [reflexivity | discriminate].
Qed.

Corollary scalar_exact_board_translated_high_store_word_route_total
    cs priv tlb va second ram :
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  exists walk result,
    translate_addr_direct cfg cs tlb priv AccStore (fst second) walk result /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram /\
    scalar_exact_board_high_store_word_route cs (effective_priv cs priv AccStore) result.
Proof.
  intro Hplan.
  destruct (scalar_sail_board_direct_translation_total 0x80000000 0 cs tlb priv
    AccStore (fst second) ram ltac:(split; [reflexivity | apply Z.le_refl]))
    as (walk & result & Hwalk & Hram & _).
  exists walk, result.
  split; [exact Hwalk | split; [exact Hram |]].
  exact (scalar_exact_board_translated_high_store_word_classify
    cs priv tlb va second walk result Hplan Hwalk).
Qed.

Corollary scalar_exact_board_accepted_low_clint_store_high_word_route_total
    cs priv tlb va len second walk_low pa_low tlb_mid ram :
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) ->
  scalar_uniform_width pa_low len = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  len = 4%nat /\ bv_unsigned pa_low = 0x0200BFFC /\
  exists walk_high result,
    translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high result /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      walk_high ram ram /\
    scalar_exact_board_high_store_word_route cs (effective_priv cs priv AccStore) result.
Proof.
  intros Hplan Hlow Hwidth Hwindow Haccept.
  destruct (scalar_clint_translated_accepted_first_word cfg cs priv AccStore
    tlb va W8 len second walk_low pa_low tlb_mid Hplan Hlow Hwidth Hwindow Haccept)
    as (_ & Hlength & Hphysical).
  subst len.
  split; [reflexivity | split; [exact Hphysical |]].
  exact (scalar_exact_board_translated_high_store_word_route_total
    cs priv tlb_mid va second ram Hplan).
Qed.
