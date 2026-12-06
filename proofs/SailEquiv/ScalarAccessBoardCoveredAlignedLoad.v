(** * Classify aligned LOADs for covered board replay *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask
  ScalarAccessBoardSourceAlignedLoadTotal ScalarAccessBoardDispatchBaseResidual
  ScalarAccessBoardDispatchDataResidual ScalarAccessBoardCoveredProgram
  ScalarAccessBoardCoveredAlignedStore.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.

Theorem scalar_base_aligned_load_covered_or_non_ram sys h s tlb raw w signed rd rs delta :
  let va := bv_add (read_xreg h rs) delta in
  bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
  decode32 raw = Some (I_Load w signed rd rs delta) ->
  (effective_priv (hart_csr h) (hart_priv h) AccLoad = PrivM -> scalar_pmm_disabled s PrivM) ->
  is_aligned va w = true ->
  scalar_base_covered_encoding sys h s tlb raw \/
  scalar_aligned_data_non_ram_route sys h tlb AccLoad va w.
Proof.
  intros va Hop Hdecode Hpmm Halign.
  destruct (scalar_sail_board_source_aligned_load_total 0x80000000 0 (hart_csr h)
    (hart_priv h) tlb va w (sys_ram sys) ltac:(lia) Halign)
    as (walk & translated & Htranslate & Hwalk & _ & Hsource).
  destruct translated as [pa tlb_data|exc].
  - destruct (range_contains (vb_ram_base board) (vb_ram_size board) pa w) eqn:Hrange.
    + left.
      destruct (pmp_check (csr_pmp (hart_csr h)) (effective_priv (hart_csr h) (hart_priv h) AccLoad)
        pa w AccLoad) eqn:Hpmp.
      * assert (Hcovered : scalar_base_aligned_ram_encoding sys h s tlb raw).
        { eapply ScalarBaseAlignedRamLoad; [exact Hop | exact Hdecode |].
          split; [exact Hpmm|]. split; [exact Halign|].
          exists pa, tlb_data, walk. repeat split; assumption. }
        unfold scalar_base_covered_encoding. tauto.
      * pose proof (ScalarBaseAlignedRamLoadPmpFault sys h s tlb raw w signed rd rs delta walk pa tlb_data
          Hop Hdecode Hpmm Halign Htranslate Hwalk Hpmp Hrange) as Hcovered.
        unfold scalar_base_covered_encoding. tauto.
    + right. exists pa, tlb_data, walk.
      split; [exact Htranslate|]. split; [exact Hwalk|]. split; [exact Hrange|].
      destruct Hsource as (_ & [(Hdeny & _)|(Hpmp & attrs & Hpma & [Hram|Hmmio])]).
      * now left.
      * destruct Hram as (_ & Hin & _).
        change (range_contains (vb_ram_base board) (vb_ram_size board) pa w = true) in Hin.
        rewrite Hrange in Hin. discriminate.
      * right. split; [exact Hpmp|]. exists attrs. now split.
  - left.
    pose proof (ScalarBaseAlignedLoadTranslationFault sys h tlb raw w signed rd rs delta walk exc
      Hop Hdecode Halign Htranslate Hwalk) as Hcovered.
    unfold scalar_base_covered_encoding. tauto.
Qed.
