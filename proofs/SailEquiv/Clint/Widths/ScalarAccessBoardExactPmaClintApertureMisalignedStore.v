(** * Source fault and ordered transactions for misaligned stores at CLINT *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPaging
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintSplitWindowSource
  ScalarAccessBoardExactPmaClintWindowWidthCases
  ScalarAccessBoardExactPmaClintApertureEdges
  ScalarAccessBoardExactPmaClintNarrowSplitStoreClassify
  ScalarAccessBoardExactPmaClintNarrowSplitPmpStoreSource
  ScalarAccessBoardExactPmaClintW8FirstPmpSource
  ScalarAccessBoardExactPmaClintW8SecondPmpWindowSource
  ScalarAccessBoardExactPmaClintW8WordSplitRoute
  ScalarAccessBoardExactPmaClintW8FirstWordFaultSource
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessBoardExactPmaClintW8PlusFourStoreSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_clint_aperture_misaligned_store_fault pa w (source : word64) cs priv tlb sys :
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  is_aligned pa w = false ->
  translation_active cs (effective_priv cs priv AccStore) = false ->
  exists fault txns sys',
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
      txns (StoreFault ExcStoreAccessFault fault [] tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) txns sys sys'.
Proof.
  intros Hstart Hend Halign Hbare.
  destruct (scalar_clint_aperture_intersecting_data_pma pa w AccStore Hstart Hend (or_intror eq_refl))
    as [[Hwindow _] | [Hedge Hpma]].
  - destruct (scalar_clint_window_misaligned_split_cases pa w Hwindow Halign)
      as [[chunk Hchunk] | [Hw [Hrange Hsplit]]].
    + destruct (scalar_clint_narrow_split_store_pmp_cases pa w chunk cs (effective_priv cs priv AccStore))
        as [Hall | (denied & Hidx & Hdenied & Hbefore)].
      * exists pa, [scalar_clint_window_store_fault_txn pa chunk source], sys.
        exact (scalar_exact_board_clint_split_window_source_store_fault pa w chunk source cs priv tlb sys
          Hchunk Hbare Hall).
      * exists (bv_add_Z pa (Z.of_nat denied * width_bytes_Z chunk)), [], sys.
        split; [|constructor].
        exact (scalar_exact_board_clint_narrow_split_source_store_pmp_fault pa w chunk denied source cs priv tlb
          Hchunk Hidx Hbare Hbefore Hdenied).
    + subst w.
      destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa W4 AccStore) eqn:Hfirst.
      * destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) (bv_add_Z pa 4) W4 AccStore)
          eqn:Hsecond.
        -- destruct (scalar_clint_w8_word_split_route pa Hrange Hsplit)
             as (_ & [(timer & Haddr & _) | (Hdecode & _)]).
           ++ subst pa.
              exists (scalar_clint_w8_plus_four_fault_addr (Some timer)),
                (scalar_clint_w8_plus_four_store_txns (Some timer) source),
                (scalar_clint_w8_plus_four_store_sys (Some timer) sys source).
              exact (scalar_exact_board_clint_w8_plus_four_source_store_fault (Some timer) source cs priv tlb sys
                Hbare Hfirst Hsecond).
           ++ exists pa, [scalar_clint_window_store_fault_txn pa W4 source], sys.
              exact (scalar_exact_board_clint_w8_first_word_source_store_fault pa source cs priv tlb sys
                Hdecode Hbare Hfirst Hsecond).
        -- exists (bv_add_Z pa 4), [], sys. split; [|constructor].
           exact (scalar_exact_board_clint_w8_window_source_store_second_pmp_fault pa source cs priv tlb
             Hrange Halign Hsplit Hbare Hfirst Hsecond).
      * exists pa, [], sys. split; [|constructor].
        exact (scalar_exact_board_clint_w8_source_store_first_pmp_fault pa source cs priv tlb
          Hrange Hsplit Hbare Hfirst).
  - exists pa, [], sys. split; [|constructor].
    unfold store_scalar_using. rewrite Halign.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccStore)) pa w)
      (word_to_le_bytes w source) [] (StoreFault ExcStoreAccessFault pa [] tlb)).
    rewrite Hbare.
    eapply ScalarWriteRangesPmaFault.
    + now apply TransDirect_Bare.
    + exact Hpma.
Qed.
