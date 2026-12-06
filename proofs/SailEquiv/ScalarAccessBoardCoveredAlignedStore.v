(** * Classify aligned STOREs for covered board replay *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask
  ScalarAccessBoardSourceAlignedStoreTotal ScalarAccessBoardDispatchBaseResidual
  ScalarAccessBoardCoveredProgram.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_aligned_data_non_ram_route sys h tlb access va w : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv access in
  exists pa tlb_data walk,
    translate_addr_direct cfg cs tlb priv access va walk (TransOk pa tlb_data) /\
    bus_txns_step bus walk (sys_ram sys) (sys_ram sys) /\
    range_contains (vb_ram_base board) (vb_ram_size board) pa w = false /\
    ((pmp_check (csr_pmp cs) eff pa w access = false \/
      pma_check_access cfg pa w access false false = None) \/
     (pmp_check (csr_pmp cs) eff pa w access = true /\
      exists attrs, pma_check_access cfg pa w access false false = Some attrs /\
        pma_mem_type attrs = IOMemory)).

Theorem scalar_base_aligned_store_covered_or_non_ram sys h s tlb raw w rs1 rs2 delta :
  let va := bv_add (read_xreg h rs1) delta in
  bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
  decode32 raw = Some (I_Store w rs1 rs2 delta) ->
  (effective_priv (hart_csr h) (hart_priv h) AccStore = PrivM -> scalar_pmm_disabled s PrivM) ->
  is_aligned va w = true ->
  scalar_base_covered_encoding sys h s tlb raw \/
  scalar_aligned_data_non_ram_route sys h tlb AccStore va w.
Proof.
  intros va Hop Hdecode Hpmm Halign.
  destruct (scalar_sail_board_source_aligned_store_total 0x80000000 0 (hart_csr h)
    (hart_priv h) tlb va w (read_xreg h rs2) (sys_ram sys) ltac:(lia) Halign)
    as (walk & translated & Htranslate & Hwalk & _ & Hsource).
  destruct translated as [pa tlb_data|exc].
  - destruct (range_contains (vb_ram_base board) (vb_ram_size board) pa w) eqn:Hrange.
    + left.
      destruct (pmp_check (csr_pmp (hart_csr h)) (effective_priv (hart_csr h) (hart_priv h) AccStore)
        pa w AccStore) eqn:Hpmp.
      * assert (Hcovered : scalar_base_aligned_ram_encoding sys h s tlb raw).
        { eapply ScalarBaseAlignedRamStore; [exact Hop | exact Hdecode |].
          split; [exact Hpmm|]. split; [exact Halign|].
          exists pa, tlb_data, walk. repeat split; assumption. }
        unfold scalar_base_covered_encoding. tauto.
      * pose proof (ScalarBaseAlignedRamStorePmpFault sys h s tlb raw w rs1 rs2 delta walk pa tlb_data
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
    pose proof (ScalarBaseAlignedStoreTranslationFault sys h tlb raw w rs1 rs2 delta walk exc
      Hop Hdecode Halign Htranslate Hwalk) as Hcovered.
    unfold scalar_base_covered_encoding. tauto.
Qed.
