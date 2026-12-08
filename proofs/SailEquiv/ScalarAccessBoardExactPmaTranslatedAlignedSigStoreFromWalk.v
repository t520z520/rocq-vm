(** * Actual page-table reads followed by an aligned SIG version store *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan Sv39EquivWalkRun
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation FenceEquiv
  ScalarAccessBoardExactPma ScalarAccessExecuteStore ScalarAccessDirectTranslationCache
  ScalarAccessStoreMacro ScalarAccessBoardDeviceWordPayload
  ScalarAccessBoardExactPmaBareDeviceStoreWidth MemComposition
  ScalarAccessSourceTranslation ScalarAccessSourceBoardMacro RamChunks BoardMmioTrace Sv39EquivWalkBody
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreVirtual.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Lemma scalar_exact_board_translated_aligned_sig_store_source
    va (source : word64) cs priv tlb tlb' walk :
  let pa := scalar_board_sig_version_write_pa_focused in
  let txn := scalar_board_sig_version_store_txn_focused (scalar_store_payload W4 source) in
  is_aligned va W4 = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa W4 AccStore = true ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va W4 (word_to_le_bytes W4 source)
    (walk ++ [txn]) (StoreOk [] tlb').
Proof.
  intros pa txn Halign Htranslate Hallow.
  assert (Hsplit : split_access_chunks va W4 = [(va, W4)]).
  { apply split_access_chunks_aligned.
    rewrite Z.rem_mod_nonneg.
    - unfold is_aligned in Halign. exact (bool_decide_eq_true_1 _ Halign).
    - exact (proj1 (bv_unsigned_in_range 64 va)).
    - reflexivity. }
  assert (Hvalue : zext64 (scalar_store_payload W4 source) =
    le_bytes_to_word64 (word_to_le_bytes W4 source)).
  { pose proof (scalar_source_device_w4_store_txn_agrees pa source) as Hpayload.
    unfold scalar_source_device_store_txn in Hpayload.
    pose proof (f_equal (fun txn =>
      match fst txn with BusStore _ _ value => value | _ => Z_to_bv 64 0 end) Hpayload)
      as Hvalue.
    symmetry. exact Hvalue. }
  assert (Hpma : pma_check_access cfg pa W4 AccStore false false = Some pma_mmio_attrs)
    by reflexivity.
  unfold store_scalar_using. rewrite Halign, andb_false_r, Hsplit.
  replace (walk ++ [txn]) with ((walk ++ [txn]) ++ []) by now rewrite app_nil_r.
  eapply StoreChunks_Step with
    (txns1 := walk ++ [txn]) (txns2 := []) (sbuf1 := []) (tlb1 := tlb').
  - rewrite firstn_all2 by (rewrite length_word_to_le_bytes; reflexivity).
    change (store_chunk_using translate_addr_direct cfg cs priv [] tlb va W4
      (word_to_le_bytes W4 source) (walk ++
        [(BusStore pa W4 (zext64 (scalar_store_payload W4 source)), BusOk (Z_to_bv 64 0))])
      (StoreOk [] tlb')).
    rewrite Hvalue.
    exact (StoreChunk_IoOk translate_addr_direct cfg cs priv [] tlb va W4
      (word_to_le_bytes W4 source) walk pa tlb' pma_mmio_attrs (Z_to_bv 64 0)
      Htranslate Hallow Hpma eq_refl eq_refl).
  - constructor.
Qed.

Theorem scalar_exact_board_translated_aligned_sig_store_from_walk
    va (source : word64) h pre tlb' walk sys :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let pa := scalar_board_sig_version_write_pa_focused in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let txn := scalar_board_sig_version_store_txn_focused (scalar_store_payload W4 source) in
  is_aligned va W4 = true ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  R_hart h pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) pre = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated ttrans trace,
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r pre) /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) 4 (scalar_store_payload W4 source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Ok true) (translated, mem) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W4 (word_to_le_bytes W4 source)
      (walk ++ [txn]) (StoreOk [] tlb') /\
    bus_txns_step bus (walk ++ [txn]) sys sys /\
    board_mmio_trace board (walk ++ [txn]) = [txn].
Proof.
  intros cs priv tlb eff pa mem ai txn Hva Hactive Htranslation Hram Hsingle
    Hallow Hhart Hcache Hpaging Hsatp Hcontrols Hid Hlegal.
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb' va pa AccStore walk sys
    Hsingle Htranslation Hram) as Hwalk.
  destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [reflexivity | apply Z.le_refl]).
  pose proof (scalar_paging_registers_from_hart h pre eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h pre (sys_rom sys)
    (sys_ram sys) AccStore va walk pa tlb' Hhart Hcache Hprofile Sv39PermStore
    (fun _ => Hukte) Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va pre (sys_ram sys)
      (scalar_exact_board_pte_pma_regions 0x80000000 0 pre Hsize Hpma)
      (R_hart_pmp _ _ Hhart) Hlegal Hhtif)
    Htranslation Hram)
    as (translated & ttrans & Htranslate & Hptw & Htranslated & Hdata_cache & Hframe).
  assert (Htranslated_id : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0).
  { rewrite Hframe by discriminate. exact Hid. }
  assert (Htranslated_pma : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hpma. }
  destruct (sail_scalar_is_vmem_active_board board mem cs eff pre Hprofile) as (tpage & Hpage).
  rewrite Hactive in Hpage.
  destruct (sail_sig_translated_aligned_word_store_version va source cs priv sys pre translated ai ttrans tpage
    Hva Hallow eq_refl Htranslated_id Htranslated_pma (R_hart_pmp _ _ Htranslated) Hlegal Htranslate Hpage)
    as (trace & Hrun & Hroute & Hproject).
  exists translated, ttrans, trace.
  split; [exact Hptw|]. split; [exact Htranslated|]. split; [exact Hdata_cache|].
  split; [exact Hframe|]. split; [exact Hrun|].
  split.
  { exact (scalar_exact_board_translated_aligned_sig_store_source va source cs priv tlb tlb' walk
      Hva Htranslation Hallow). }
  split.
  - eapply bus_txns_step_append; [exact Hwalk | exact Hroute].
  - transitivity (board_mmio_trace board [txn]).
    + exact (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb' va pa AccStore
        walk [txn] (sys_ram sys) Htranslation Hram).
    + exact Hproject.
Qed.
