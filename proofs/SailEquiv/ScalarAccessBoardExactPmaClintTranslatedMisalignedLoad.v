(** * Paged singleton-misaligned accesses intersecting the CLINT aperture *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import RamChunks BoardMmioTrace
  ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaClintSplitWindowSource
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessBoardExactPmaClintApertureEdges
  ScalarAccessBoardExactPmaClintApertureMisalignedLoad
  ScalarAccessBoardExactPmaClintWindowWidthCases
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitLoad
  ScalarAccessBoardExactPmaClintTranslatedW8SplitLoad.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_misaligned_load_fault
    va pa w cs priv tlb tlb' walk sys sys' :
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  is_aligned va w = false ->
  translation_active cs (effective_priv cs priv AccLoad) = true ->
  scalar_virtual_ranges true va w = [(va, width_bytes w)] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys' ->
  exists fault suffix,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w (walk ++ suffix)
      (LoadFault ExcLoadAccessFault (scalar_fault_address va pa fault) tlb') /\
    bus_txns_step bus suffix sys' sys' /\
    bus_txns_step bus (walk ++ suffix) sys sys' /\
    scalar_clint_aperture_misaligned_load_trace pa w cs priv sys' fault suffix.
Proof.
  intros Hstart Hend Hva Hactive Hplan Htranslate Hwalk.
  pose proof (scalar_exact_board_translated_alignment_eq cs priv AccLoad tlb va walk pa tlb' w Htranslate)
    as Hpa. rewrite Hva in Hpa.
  assert (Haddr : scalar_fault_address va pa pa = va).
  { unfold scalar_fault_address. rewrite Z.sub_diag.
    apply bv_eq. rewrite bv_add_Z_unsigned, Z.add_0_r.
    apply bv_wrap_small, bv_unsigned_in_range. }
  destruct (scalar_clint_aperture_intersecting_data_pma pa w AccLoad Hstart Hend (or_introl eq_refl))
    as [[Hwindow _] | [Hedge _]].
  - destruct (scalar_clint_window_misaligned_split_cases pa w Hwindow Hpa)
      as [[chunk Hchunk] | (-> & Hrange & Hsplit)].
    + destruct (scalar_exact_board_clint_translated_narrow_split_load_fault va pa w chunk cs priv
        tlb tlb' walk sys sys' Hchunk Hva Hactive Hplan Htranslate Hwalk) as (Hload & Htail & Hall).
      set (suffix := if pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa chunk AccLoad
        then [scalar_clint_window_load_fault_txn pa chunk] else []).
      exists pa, suffix. rewrite Haddr. split; [exact Hload|].
      split; [exact Htail|]. split; [exact Hall|].
      exact (ScalarClintApertureLoadNarrow pa w cs priv sys' chunk suffix Hchunk eq_refl).
    + destruct (scalar_exact_board_clint_translated_w8_split_load_fault va pa cs priv
        tlb tlb' walk sys sys' Hrange Hsplit Hva Hactive Hplan Htranslate Hwalk)
        as (fault & suffix & Hload & Htail & Hall & Htrace).
      exists fault, suffix. split; [exact Hload|].
      split; [exact Htail|]. split; [exact Hall|].
      exact (ScalarClintApertureLoadWordSplit pa W8 cs priv sys' fault suffix
        eq_refl Hrange Hsplit Htrace).
  - exfalso. exact (scalar_clint_translated_first_range_inside_aperture cfg cs priv AccLoad tlb
      va w (width_bytes w) [] walk pa tlb' Hplan Htranslate Hedge).
Qed.

Lemma scalar_exact_board_clint_misaligned_load_suffix_projects pa w cs priv sys fault suffix :
  scalar_clint_aperture_misaligned_load_trace pa w cs priv sys fault suffix ->
  board_mmio_trace board suffix = suffix.
Proof.
  intros Htrace.
  destruct Htrace as [_ | chunk txns Hchunk -> | fault txns allowed Heqw Hwindow Hwidth Hcases].
  - reflexivity.
  - destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa chunk AccLoad);
      [|reflexivity].
    unfold scalar_clint_window_load_fault_txn.
    apply scalar_exact_board_clint_singleton_load_projection.
    exact (scalar_clint_window_split_first_range pa w chunk Hchunk).
  - destruct Hcases as [(_ & _ & ->) | [(_ & _ & _ & ->) |
      (timer & _ & _ & _ & [(_ & ->) | (_ & ->)])]].
    + reflexivity.
    + unfold scalar_clint_window_load_fault_txn.
      apply scalar_exact_board_clint_singleton_load_projection.
      unfold scalar_clint_window in *. cbv [width_bytes_Z width_bytes]. lia.
    + destruct timer; reflexivity.
    + destruct timer; reflexivity.
Qed.
