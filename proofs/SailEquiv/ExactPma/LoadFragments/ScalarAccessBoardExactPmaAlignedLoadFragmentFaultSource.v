(** * Relate a reflected aligned fragment failure to the source single load *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailScalarPhysicalBus
  MemComposition ScalarAccessAlignedRange ScalarAccessTranslatedAlignment
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange
  ScalarAccessBoardExactPmaSplitLoadRangeFaultReflect ScalarAccessSourceFetchReadPrefix
  ScalarAccessSourceReadRangesFullDeterminism.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_aligned_load_fragment_fault_is_scalar
    s ram cs priv tlb va w txns exc target data_tlb walk :
  let len := width_bytes w in
  let eff := effective_priv cs priv AccLoad in
  is_aligned va w = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  scalar_exact_board_load_fragment_route cs priv tlb va len txns exc target data_tlb walk ->
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    [(va, len)] txns (LoadFault exc target data_tlb) ->
  bus_txns_step bus txns ram ram ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w txns (LoadFault exc target data_tlb).
Proof.
  intros len eff Halign Htable Hroute Hsource Hbus.
  unfold load_scalar_using. rewrite Halign, Bool.andb_false_r.
  rewrite split_access_chunks_aligned by
    exact (ScalarAccessTranslatedAlignment.scalar_is_aligned_remainder _ _ Halign).
  apply LoadChunks_Fault.
  destruct Hroute as [(Htrans & Htlb & Htxns)|
    (pa & Hexc & Htrans & [(Hpma & Hva & Htxns)|
      (fault & reads & Hdenied & Hva & Htxns & Hrange)])].
  - subst txns data_tlb.
    assert (Hcanonical : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      [(va, len)] walk (LoadFault exc va tlb)).
    { now apply ScalarReadRangesTranslationFault. }
    destruct (scalar_direct_read_ranges_ram_outcome_deterministic
      (vb_ram_base board) (vb_ram_size board) ram cfg cs priv [] tlb [(va, len)]
      walk walk _ _ Hsource Hcanonical Hbus Hbus) as (_ & Hsame).
    assert (Htarget : target = va) by now inversion Hsame.
    subst target. now apply LoadChunk_TransFault.
  - subst exc target txns. eapply LoadChunk_PmpPmaFault; [exact Htrans|].
    right. exact Hpma.
  - subst exc target txns.
    pose proof (translate_addr_direct_success_preserves_alignment _ _ _ _ _ _ _ _ _ _
      Htrans Halign) as Hpa_align.
    pose proof (ScalarAccessAlignedRange.scalar_aligned_checks_are_single cs eff AccLoad pa
      w pma_ram_attrs Hpa_align) as Hchecks.
    change (scalar_first_denied
      (scalar_physical_checks cs eff AccLoad pa (width_bytes w) pma_ram_attrs) = Some fault) in Hdenied.
    assert (Hpmp : pmp_check (csr_pmp cs) eff pa w AccLoad = false /\ fault = pa).
    { rewrite Hchecks in Hdenied. destruct (pmp_check (csr_pmp cs) eff pa w AccLoad);
        cbn [scalar_first_denied] in Hdenied; [discriminate|].
      injection Hdenied as <-. exact (conj eq_refl eq_refl). }
    destruct Hpmp as (Hpmp & ->).
    assert (Htarget : scalar_fault_address va pa pa = va).
    { unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0. }
    pose proof (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans) as Hloads.
    destruct (scalar_ram_read_prefix _ _ walk reads ram ram Hloads Hbus) as (Hwalk & _).
    assert (Hlen : (1 <= len <= 8)%nat) by (destruct w; cbv [len width_bytes]; lia).
    pose proof (proj1 (scalar_exact_board_ram_range_permissions 0x80000000 s pa len false
      ltac:(lia) Hlen Hrange Htable)) as Hpma.
    assert (Hcanonical : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      [(va, len)] walk (LoadFault ExcLoadAccessFault (scalar_fault_address va pa pa) data_tlb)).
    { rewrite <- (app_nil_r walk).
      eapply ScalarReadRangesAccessFault with (attrs := pma_ram_attrs) (fault := pa).
      - exact Htrans.
      - exact Hpma.
      - left. reflexivity.
      - change (scalar_read_chunks []
          (scalar_physical_checks cs eff AccLoad pa (width_bytes w) pma_ram_attrs) [] (inr pa)).
        rewrite Hchecks, Hpmp. constructor. }
    destruct (scalar_direct_read_ranges_ram_outcome_deterministic
      (vb_ram_base board) (vb_ram_size board) ram cfg cs priv [] tlb [(va, len)]
      (walk ++ reads) walk _ _ Hsource Hcanonical Hbus Hwalk) as (Htxns & _).
    rewrite Htarget, Htxns.
    eapply LoadChunk_PmpPmaFault; [exact Htrans|left; exact Hpmp].
Qed.
