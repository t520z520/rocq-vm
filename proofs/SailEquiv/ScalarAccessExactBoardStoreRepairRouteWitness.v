(** Replace the universal STORE route guard with concrete served translations. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailMacro SailMacroOutcome SeqMacroOutcome SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs SailRun ClockBridge MacroSchedule
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaGeneratedStoreCacheRepairable
  ScalarAccessBoardExactPmaReachableStoreBeforeCacheRepair
  ScalarAccessBoardExactPmaCacheRepairableSchedule
  ScalarAccessBoardSourceFetchTotal
  ScalarAccessExactBoardCacheRepairableReplaceSource
  ScalarAccessExactBoardStoreRoutedApertureRound
  ScalarAccessRawLoadStoreDecodeInversion
  ScalarAccessSourceRoutedStoreSourceRelabel
  ScalarAccessBoardExactPmaCacheRepairableRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardStoreRoutedApertureClassify.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaActualBaseFetchMatchLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaReachableDataProfile.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import MemComposition.
From RocqVMProofs.SailEquiv Require Import StoreBuffer ICacheBoundary.

From RocqVMProofs.SailEquiv Require Import RamChunks.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceFetchObservationDeterminism.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceServedTranslationWitness.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSplitStoreExecuteReflect.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition bus := ram_bus_step 0x80000000 0x80000000.
Local Definition served_store :=
  scalar_source_served_translation_above 0x80000000 0x80000000.

Definition scalar_exact_board_store_repair_route_witness sys h w (imm : bv 12) rs1 rs2 tlb : Prop :=
  let ram := sys_ram sys in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let room := 4096 - bv_unsigned va mod 4096 in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let first := fun pa tlb' => served_store ram cfg cs tlb priv AccStore va pa tlb' in
  if is_aligned va w then exists pa tlb', first pa tlb'
  else if translation_active cs (effective_priv cs priv AccStore) && (room <? width_bytes_Z w)
  then exists pa tlb' pa_high tlb'',
    first pa tlb' /\
    served_store (mem_write_bytes ram pa (firstn (Z.to_nat room) bytes))
      cfg cs tlb' priv AccStore (@add_vec_int 64 va room) pa_high tlb''
  else exists pa tlb', first pa tlb'.

Theorem scalar_exact_board_store_repair_route_from_witness
    sys h w (imm : bv 12) rs1 rs2 tlb fetch_txns ic :
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  fetch_instr_direct cfg h fetch_txns
    (FetchOk 4 (encode_store w imm rs1 rs2) (decode32 (encode_store w imm rs1 rs2)) tlb ic) ->
  bus_txns_step bus fetch_txns (sys_ram sys) (sys_ram sys) ->
  scalar_exact_board_store_repair_route_witness sys h w imm rs1 rs2 tlb ->
  scalar_exact_board_ram_store_repair_route sys h w imm rs1 rs2.
Proof.
  intros Hcache Hfetch Hbus Hwitness.
  unfold scalar_exact_board_ram_store_repair_route.
  cbn beta zeta.
  intros txns2 tlb2 ic2 Hfetch2 Hbus2.
  assert (Hrange : forall pa,
    pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 0x80000000 pa W2 = true).
  { intros pa Hallow.
    exact (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
      0x80000000 0 pa W2 ltac:(lia)) Hallow). }
  pose proof (scalar_source_coherent_fetch_observation_deterministic
    cfg h 0x80000000 0x80000000 (sys_ram sys) fetch_txns txns2 _ _ _ _
    Hrange Hcache Hfetch Hfetch2 Hbus Hbus2) as Heq.
  assert (tlb = tlb2) by (inversion Heq; reflexivity).
  subst tlb2.
  unfold scalar_exact_board_store_repair_route_witness in Hwitness.
  cbn beta zeta in Hwitness.
  destruct (is_aligned (bv_add (read_xreg h rs1) (sext64 imm)) w).
  - intros pa walk tlb' Htranslate Hwalk.
    eapply (scalar_source_served_translation_witness_bound 0x80000000 0x80000000);
      eassumption.
  - destruct (translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccStore)
        && (4096 - bv_unsigned (bv_add (read_xreg h rs1) (sext64 imm)) mod 4096 <? width_bytes_Z w)).
    + destruct Hwitness as (pa1 & tlb1 & pa2 & tlb2 & Hfirst & Hsecond).
      unfold scalar_exact_board_split_store_ram_base. cbn beta zeta.
      split.
      * intros pa walk tlb' Htranslate Hwalk.
        eapply (scalar_source_served_translation_witness_bound 0x80000000 0x80000000);
          [exists pa1, tlb1; exact Hfirst |exact Htranslate|exact Hwalk].
      * intros pa_low walk_low mid_tlb Htranslate Hwalk pa_high walk_high final_tlb Htranslate_high Hwalk_high.
        destruct (scalar_source_served_translation_witness_unique 0x80000000 0x80000000
          _ _ _ _ _ _ _ pa1 tlb1 pa_low mid_tlb walk_low Hfirst Htranslate Hwalk) as [<- <-].
        eapply (scalar_source_served_translation_witness_bound 0x80000000 0x80000000);
          [exists pa2, tlb2; exact Hsecond |exact Htranslate_high|exact Hwalk_high].
    + intros pa walk tlb' Htranslate Hwalk.
      eapply (scalar_source_served_translation_witness_bound 0x80000000 0x80000000);
        eassumption.
Qed.
