(** * Exact-board routing of the low word in a split W8 STORE *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaTranslatedFirstStorePmaCases
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaTranslatedFirstWordGeometry
  ScalarAccessSourceTranslationTotal.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Inductive scalar_exact_board_first_store_word_route (cs : CsrState) (eff : PrivilegeMode) :
    TransResult -> Prop :=
| ScalarFirstStoreWordTranslationFault exc :
    scalar_exact_board_first_store_word_route cs eff (TransFault exc)
| ScalarFirstStoreWordPmaFault pa tlb :
    pma_check_range cfg pa 4 AccStore false false = None ->
    scalar_exact_board_first_store_word_route cs eff (TransOk pa tlb)
| ScalarFirstStoreWordClintRejected pa tlb :
    scalar_clint_window pa 4 ->
    (pmp_check (csr_pmp cs) eff pa W4 AccStore = false \/
      (pmp_check (csr_pmp cs) eff pa W4 AccStore = true /\
       scalar_clint_native_register_rejected pa W4)) ->
    scalar_exact_board_first_store_word_route cs eff (TransOk pa tlb)
| ScalarFirstStoreWordClintAccepted pa tlb :
    scalar_clint_window pa 4 ->
    pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
    ~ scalar_clint_native_register_rejected pa W4 ->
    scalar_exact_board_first_store_word_route cs eff (TransOk pa tlb)
| ScalarFirstStoreWordRamPmpFault pa tlb fault :
    0x80000000 <= bv_unsigned pa -> bv_unsigned pa + 4 <= 0x100000000 ->
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa 4 pma_ram_attrs) = Some fault ->
    scalar_exact_board_first_store_word_route cs eff (TransOk pa tlb)
| ScalarFirstStoreWordRamAccepted pa tlb :
    0x80000000 <= bv_unsigned pa -> bv_unsigned pa + 4 <= 0x100000000 ->
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa 4 pma_ram_attrs) = None ->
    scalar_exact_board_first_store_word_route cs eff (TransOk pa tlb).

Lemma scalar_exact_board_first_store_word_pa_aligned cs priv tlb va second walk pa tlb' :
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bv_unsigned pa mod 4 = 0.
Proof.
  intros Hplan Hwalk.
  pose proof (scalar_exact_board_translated_first_word_page_offset
    cfg cs priv AccStore tlb va W8 second walk pa tlb' Hplan Hwalk) as Hoffset.
  rewrite (Znumtheory.Zmod_div_mod 4 4096)
    by (try lia; exists 1024; reflexivity).
  rewrite Hoffset. vm_compute. reflexivity.
Qed.

Lemma scalar_exact_board_first_store_word_checks cs eff pa attrs :
  bv_unsigned pa mod 4 = 0 ->
  scalar_physical_checks cs eff AccStore pa 4 attrs =
    [(pa, W4, pmp_check (csr_pmp cs) eff pa W4 AccStore)].
Proof.
  intro Hpa.
  assert (Hwidth : scalar_uniform_width pa 4 = W4).
  { unfold scalar_uniform_width.
    assert (Hlen8 : (Z.of_nat 4 mod 8 =? 0) = false) by (vm_compute; reflexivity).
    assert (Hlen4 : (Z.of_nat 4 mod 4 =? 0) = true) by (vm_compute; reflexivity).
    assert (Hpa4 : (bv_unsigned pa mod 4 =? 0) = true) by (apply Z.eqb_eq; exact Hpa).
    rewrite Hlen8, Hpa4, Hlen4. rewrite andb_false_r. reflexivity. }
  assert (Hnative : scalar_aligned_odd_range pa 4 = false).
  { unfold scalar_aligned_odd_range. apply Bool.andb_false_r. }
  unfold scalar_physical_checks. rewrite Hnative, Hwidth. cbn.
  now rewrite bv_add_Z_0.
Qed.

Theorem scalar_exact_board_translated_first_store_word_classify
    cs priv tlb va second walk result :
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk result ->
  scalar_exact_board_first_store_word_route cs (effective_priv cs priv AccStore) result.
Proof.
  intros Hplan Hwalk.
  destruct result as [pa tlb' | exc]; [|constructor].
  pose proof (scalar_exact_board_translated_first_store_pma_cases
    cs priv tlb va W8 4%nat second walk pa tlb' Hplan Hwalk) as Hpma.
  destruct Hpma as [Hnone | [ [Hclintpma Hclint] | [HramPma Hram] ]].
  - apply ScalarFirstStoreWordPmaFault. exact Hnone.
  - assert (Hpa4 := scalar_exact_board_first_store_word_pa_aligned
      cs priv tlb va second walk pa tlb' Hplan Hwalk).
    assert (Hchecks := scalar_exact_board_first_store_word_checks cs
      (effective_priv cs priv AccStore) pa pma_mmio_attrs Hpa4).
    destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccStore)
      pa W4 AccStore) eqn:Hpmp.
    + assert (Hdecision : Decision (scalar_clint_native_register_rejected pa W4))
        by (unfold scalar_clint_native_register_rejected; apply _).
      destruct Hdecision as [Hreject | Haccept].
      * apply ScalarFirstStoreWordClintRejected; [exact Hclint | now right].
      * now apply ScalarFirstStoreWordClintAccepted.
    + apply ScalarFirstStoreWordClintRejected; [exact Hclint | now left].
  - assert (Hpa4 := scalar_exact_board_first_store_word_pa_aligned
      cs priv tlb va second walk pa tlb' Hplan Hwalk).
    assert (Hrange : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x100000000).
    { change (Z.of_nat 4) with 4 in Hram. lia. }
    assert (Hchecks := scalar_exact_board_first_store_word_checks cs
      (effective_priv cs priv AccStore) pa pma_ram_attrs Hpa4).
    destruct (scalar_first_denied
      (scalar_physical_checks cs (effective_priv cs priv AccStore)
        AccStore pa 4 pma_ram_attrs)) as [fault|] eqn:Hdenied.
    + apply ScalarFirstStoreWordRamPmpFault with (fault := fault); [lia | lia | exact Hdenied].
    + apply ScalarFirstStoreWordRamAccepted; [lia | lia | exact Hdenied].
Qed.

Corollary scalar_exact_board_translated_first_store_word_route_total
    cs priv tlb va second ram :
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  exists walk result,
    translate_addr_direct cfg cs tlb priv AccStore va walk result /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram /\
    scalar_exact_board_first_store_word_route cs (effective_priv cs priv AccStore) result.
Proof.
  intro Hplan.
  destruct (scalar_sail_board_direct_translation_total 0x80000000 0 cs tlb priv
    AccStore va ram ltac:(split; [reflexivity | apply Z.le_refl]))
    as (walk & result & Hwalk & Hram & _).
  exists walk, result. split; [exact Hwalk | split; [exact Hram |]].
  exact (scalar_exact_board_translated_first_store_word_classify
    cs priv tlb va second walk result Hplan Hwalk).
Qed.
