(** * Exact-PMA load-reserved from RAM *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv XRegBridge IrqEquivActive
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge FenceEquiv
  SeqMacroOutcome SeqMacro BoundaryOutcomeAgreement RamChunks BareFetch StoreBuffer
  TryStepSuccess ScalarAccessLoadState ActiveOpImm
  ScalarAccessActiveLoad ScalarAccessRetiredMacro ScalarAccessRetiredState
  ScalarAccessMacroObservation ScalarAccessPmaRangeComposition
  IrqEquivTimerProfile IrqEquivSourceMipBridge SigEquiv ScalarAccessUpdateMip ScalarAccessSampledNoIrq
  IrqEquivUpdateFull SailIrqUpdate MacroSchedule SailBoardInputs
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardSoftwareMip ScalarAccessBoardCachePostlude ScalarAccessBoardPostlude
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessFetchDataFrame ScalarAccessCounterGates MisaPreservation PrivEquiv_MretSretMacro
  MemComposition LrScEquiv ScalarAccessBoardLrCheckedRead ScalarAccessBoardLrReservationState
  ScalarAccessBoardRamPma ScalarAccessBoardAmoSourceRoute.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile WfiBoundary.
From RocqVMProofs.SailEquiv Require Import PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan
  SailScalarPhysicalBusEmbed SailCheckedRamRead ScalarAccessBootPma ScalarAccessBoardClintCheckedRead
  ScalarAccessBoardExactPmaAtomicRam ScalarAccessBoardExactPmaAtomicRound ScalarAccessBoardExactPma
  ScalarAccessBoardLrCheckedReadW4 ScalarAccessBoardAtomicRamPolicy ScalarAccessBoardAtomicGeometry
  ScalarAccessBoardLrTranslateRead ScalarAccessBoardLrPma.
From RocqVMProofs.SailEquiv Require Import MachineRegisterEquiv ScalarAccessAddressing
  ScalarAccessPaging ScalarAccessBareTranslation ScalarAccessPointerMask ScalarAccessLrPmlen
  ScalarAccessLrSetup ScalarMstatusModePreservation ScalarAccessBoardLrVirtual
  ScalarAccessBoardLrVmemRead SailEarlyReturn ScalarAccessTranslatedAlignment ScalarAccessVirtualRead.
From RocqVMProofs.SailEquiv Require Import ScalarAccessLrScRawDecode
  ScalarAccessAtomicSourceTranslation Sv39EquivAtomicPermission
  ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaFetchTotal.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_exact_board_lr_checked_read `{FloatOps}
    ram_size cs s rom ram pa priv aq rl aw :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let w := atomic_width_to_access aw in
  let bytes := width_bytes_Z w in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  is_aligned pa w = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccLoad = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA
      (pmp_sail_priv priv) (ST.Physaddr pa) bytes aq (aq && rl) true false)
    (s, mem) (Values.Ok (sail_lr_payload ram pa w, tt)) (s, mem) trace.
Proof.
  intros board mem handle w bytes Hsize Hrange Halign Hrelated Hlegal Hallow Htable Hhtif.
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\
      bv_unsigned pa + bytes <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Hwidth : 0 < bytes <= 8).
  { destruct aw; [change (0 < 4 <= 8) | change (0 < 8 <= 8)]; lia. }
  destruct (sail_aligned_atomic_virtual_geometry pa aw Halign) as [Halign_virt _].
  assert (Halign_phys : Sail.is_aligned_paddr (ST.Physaddr pa) bytes = true) by exact Halign_virt.
  destruct (sail_exact_board_matching_ram_region ram_size s pa bytes Hsize
    (proj1 Hwidth) Hlo Hhi Htable) as (region & Hregion & Hattrs).
  destruct (sail_lr_pma_check_selected s pa bytes aq rl region Hregion Halign_phys
    ltac:(rewrite Hattrs; reflexivity) ltac:(rewrite Hattrs; reflexivity)) as (tpma & Hpma).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma'.
  destruct (sail_lr_pma_priority_success handle _ _ (pmp_sail_priv priv) _ _ _ _ _ Hpma')
    as (tcheck & Hcheck).
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa bytes priv AccLoad
    Hrelated Hlegal ltac:(change (0 <= bytes < 18446744073709551616); lia)) as (tpmp & Hpmp).
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) bytes (ST.Load ST.Data) (pmp_sail_priv priv))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) priv pa w AccLoad))
    (s, mem) tpmp) in Hpmp.
  rewrite Hallow in Hpmp.
  assert (Hpmp' : sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) bytes (ST.LoadReserved (aq, rl, ST.Data))
      (pmp_sail_priv priv)) (s, mem) None (s, mem) tpmp).
  { now rewrite sail_lr_pmp_check_is_load. }
  destruct (sail_within_mmio_readable_non_mmio_width (vb_ram_base board)
    (vb_ram_size board) s ram pa bytes ltac:(lia) Hhtif
    ltac:(change (34340864 < bv_unsigned pa + bytes); lia)
    ltac:(change (201326624 < bv_unsigned pa + bytes); lia)) as (tmmio & Hmmio).
  assert (Hmmio' : sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) bytes)
      (s, mem) false (s, mem) tmmio).
  { eapply ram_read_run_embeds_into_scalar_board with
      (sr := (s, ram)) (sr' := (s, ram)). exact Hmmio. }
  assert (Hrem : Z.rem (bv_unsigned pa) bytes = 0).
  { unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
    rewrite Z.rem_mod_nonneg; [exact Halign | |lia]. apply bv_unsigned_in_range. }
  destruct aw.
  - assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 4 0 ST.CannotSplit =
        ST.returnM (1, 4)).
    { apply sail_split_misaligned_aligned4. exact Hrem. }
    destruct (scalar_sail_board_lr_read_ram_w4 board s mem aq rl pa Hrange) as (tread & Hread).
    exact (sail_checked_mem_read_lr_w4_from_runs handle
      ltac:(intros T e [regs memory]; reflexivity) pa (pmp_sail_priv priv)
      ST.PBMT_PMA (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)
      aq rl (sail_lr_payload ram pa W4) tcheck tpmp tmmio tread
      Halign_phys Hcheck Hsplit Hpmp' Hmmio' Hread).
  - assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 8 0 ST.CannotSplit =
        ST.returnM (1, 8)).
    { apply ScalarAccessBoardClintCheckedRead.scalar_clint_split_aligned8. exact Hrem. }
    exact (sail_board_lr_checked_read_ram_w8_from_runs board s mem pa priv aq rl
      tcheck tpmp tmmio ltac:(intros T e [regs memory]; reflexivity) Halign_phys
      Hcheck Hsplit Hpmp' Hmmio' Hrange).
Qed.

Theorem scalar_exact_board_lr_execute_loadres_after_translation `{FloatOps}
    bcfg h s translated mem va pa aq rl aw rs1 rd ttranslation tread :
  let w := atomic_width_to_access aw in
  let bytes := width_bytes_Z w in
  R_hart h s ->
  R_hart h translated ->
  scalar_paging_registers (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccLoad) s ->
  scalar_mstatus_mode_legal (csr_mstatus (hart_csr h)) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccLoad) ->
  va = read_xreg h rs1 ->
  bv_add (read_xreg h rs1) (sext64 (Z_to_bv 12 0)) = va ->
  paddr_valid pa = true ->
  is_aligned pa w = true ->
  (forall T (e : ST.exception) st,
    sail_scalar_physical_effects bcfg T (SI.ExtraOutcome e) st = None) ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translateAddr (ST.Virtaddr va) (ST.LoadReserved (aq, rl, ST.Data))
      (pmp_sail_priv (effective_priv (hart_csr h) (hart_priv h) AccLoad)))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttranslation ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.checked_mem_read (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA
      (pmp_sail_priv (effective_priv (hart_csr h) (hart_priv h) AccLoad))
      (ST.Physaddr pa) bytes aq (aq && rl) true false)
    (translated, mem)
    (Values.Ok (sail_lr_payload (sail_main_ram mem) pa w, tt))
    (translated, mem) tread ->
  Sail.is_aligned_vaddr (ST.Virtaddr va) bytes = true ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr (ST.Virtaddr va)) bytes =
    ST.returnM (bytes, 0) ->
  exists trace, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.execute_LOADRES aq rl (ST.Regidx rs1) bytes (ST.Regidx rd))
    (s, mem) Sail.RETIRE_SUCCESS
    (sail_xwrite (scalar_sail_set_reservation translated (Some pa)) rd
      (Sail.sign_extend' 64 (sail_lr_payload (sail_main_ram mem) pa w)), mem) trace.
Proof.
  intros w bytes Hrelated Htranslated Hpaging Hstatus Hmisa Hpmm Hva Hoffset Hvalid Haligned
    Hnoextra Htranslation Hchecked Haligned_v Hsplit.
  set (cs := hart_csr h).
  set (eff := effective_priv cs (hart_priv h) AccLoad).
  set (value := sail_lr_payload (sail_main_ram mem) pa w).
  destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs h s Hrelated)) as Hstatus_reg.
  assert (Hcur : ST.register_lookup (ST.R_Privilege ST.cur_privilege) s =
      pmp_sail_priv (hart_priv h)).
  { pose proof (R_hart_privilege h s Hrelated) as Hpriv.
    unfold R_privilege in Hpriv. destruct (hart_priv h); exact Hpriv. }
  destruct (sail_scalar_lr_pmlen_from_disabled_fields bcfg s mem eff aq rl Hmisa Hpmm)
    as [tpmlen Hpmlen].
  destruct (sail_scalar_default_lr_access_info bcfg s mem cs (hart_priv h) aq rl 0 tpmlen
    Hstatus_reg Hcur Hmpv Hmpp Hpmlen) as [tinfo Hinfo].
  destruct (sail_scalar_satp_mode_agrees reject_effects cs eff s Hpaging)
    as [tmode Hmode].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg mem _ _ _ _ _ _ Hmode) as Hmode_physical.
  destruct (sail_scalar_transformed_address bcfg h s mem rs1 (Z_to_bv 12 0)
    (ST.LoadReserved (aq, rl, ST.Data))
    {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
       ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
    w eff (if translation_active cs eff then ST.Sv39 else ST.Bare) tmode
    (R_hart_xregs h s Hrelated) eq_refl eq_refl Hmode_physical) as [taddr Haddr].
  try rewrite Hoffset in Haddr.
  try rewrite <- Hva in Haddr.
  try replace (Sail.sign_extend' 64 (Z_to_bv 12 0)) with (Sail.zeros' 64) in Haddr
    by reflexivity.
  assert (Hzero : bv_add va (sext64 (Z_to_bv 12 0)) = va).
  { rewrite Hva. rewrite Hva in Hoffset. exact Hoffset. }
  change (sail_run (sail_scalar_physical_effects bcfg)
    (Sail.get_transformed_data_addr (ST.Regidx rs1)
      (Sail.sign_extend' 64 (Sail.zeros' 12)) (ST.LoadReserved (aq, rl, ST.Data))
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}
      bytes)
    (s, mem)
    (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add va (sext64 (Z_to_bv 12 0)))))
    (s, mem) taddr) in Haddr.
  rewrite Hzero in Haddr.
  destruct (sail_scalar_is_vmem_active_board bcfg mem cs eff s Hpaging)
    as [tpaging Hpaging_run].
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
       ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hinfo_ai : sail_run (sail_scalar_physical_effects bcfg)
      (Sail.default_access_info (ST.LoadReserved (aq, rl, ST.Data)))
      (s, mem) ai (s, mem) tinfo).
  { exact Hinfo. }
  set (priv_reg := ST.R_Privilege ST.cur_privilege).
  set (priv := ST.register_lookup priv_reg s).
  assert (Hpriv_exists : exists tpriv, sail_run (sail_scalar_physical_effects bcfg)
      (ST.Defs.read_reg priv_reg) (s, mem) priv (s, mem) tpriv).
  { unfold priv. eexists. eapply SailRunNext; [reflexivity | constructor]. }
  destruct Hpriv_exists as [tpriv Hpriv].
  set (post_priv := ST.register_lookup priv_reg (scalar_sail_set_reservation translated (Some pa))).
  assert (Hpost_exists : exists tpost, sail_run (sail_scalar_physical_effects bcfg)
      (ST.Defs.read_reg priv_reg)
      (scalar_sail_set_reservation translated (Some pa), mem)
      post_priv
      (scalar_sail_set_reservation translated (Some pa), mem) tpost).
  { unfold post_priv. eexists. eapply SailRunNext; [reflexivity | constructor]. }
  destruct Hpost_exists as [tpost Hpost].
  set (handle := sail_scalar_physical_effects bcfg).
  set (kind := ST.LoadReserved (aq, rl, ST.Data)).
  assert (Hread : sail_run handle
    (Sail.mem_read kind ST.PBMT_PMA (pmp_sail_priv eff) (ST.Physaddr pa) bytes aq (aq && rl) true)
    (translated, mem) (Values.Ok value) (translated, mem) tread).
  { unfold kind. destruct aq, rl; cbn [andb] in *.
    all: replace tread with ((tread ++ []) ++ []) by now rewrite !app_nil_r.
    all: unfold Sail.mem_read, Sail.mem_read_priv_meta.
    all: cbn beta iota zeta.
    all: (eapply sail_run_bind with (tr1 := tread ++ []) (tr2 := []);
      [eapply sail_run_bind with (tr1 := tread) (tr2 := []); [exact Hchecked | constructor]
      | constructor]). }
  assert (Hdata : sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va) bytes kind ai aq (aq && rl) true)
    (s, mem) (Values.Ok (ST.Physaddr pa, value)) (translated, mem)
    (ttranslation ++ tread ++ [])).
  { unfold Sail.translate_and_read_value.
    eapply sail_run_bind; [exact Htranslation |].
    eapply sail_run_bind; [exact Hread | constructor]. }
  destruct (sail_aligned_lr_installs_related_reservation h translated pa aw Htranslated Hvalid Haligned)
    as (treserve & Hreserve & _ & _).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg mem _ _ _ _ _ _ Hreserve) as Hreserve_board.
  destruct (sail_vmem_read_addr_reserved_single_fragment handle Hnoextra
    (ST.Virtaddr va) w ai aq rl (ST.Physaddr pa) value
    (s, mem) (translated, mem) (scalar_sail_set_reservation translated (Some pa), mem)
    priv post_priv (translation_active cs eff) bytes 0 tpriv tpaging _ treserve tpost Hpriv
    (sail_lr_memory_trigger_before_disabled priv (ST.Virtaddr va) bytes ai)
    Haligned_v Hsplit Hpaging_run Hdata Hreserve_board Hpost
    ltac:(unfold Sail.match_memory_trigger_after; rewrite SailPostlude.sail_sdtrig_disabled; reflexivity))
    as (tread_addr & Haddr_read & _).
  pose proof (sail_vmem_read_lr_success handle Hnoextra
    (ST.Regidx rs1) (Sail.zeros' 64) bytes aq rl (ST.Virtaddr va) value
    (s, mem) ai (s, mem) (scalar_sail_set_reservation translated (Some pa), mem)
    tinfo taddr tread_addr Hinfo_ai Haddr Haddr_read) as Hvmem.
  destruct (sail_wX_bits_runs reject_effects (scalar_sail_set_reservation translated (Some pa)) rd
    (Sail.sign_extend' 64 value)) as [twrite Hwrite].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg mem _ _ _ _ _ _ Hwrite) as Hwrite_board.
  exact (sail_execute_LOADRES_from_mem handle (s, mem)
    (scalar_sail_set_reservation translated (Some pa), mem) _ aq rl rs1 bytes rd value _ twrite
    ltac:(destruct aw; reflexivity) Hvmem Hwrite_board).
Qed.

Theorem scalar_exact_board_lr_from_matched_fetch_with_controls `{FloatOps} ram_size sys h s step_no
    raw aw aq rl rd rs1 tlb tlb_data ic fetch_bus walk pa fetched tf :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := read_xreg h rs1 in
  let w := atomic_width_to_access aw in
  let rdata := sail_lr_load_value ram pa w in
  let value := vm_lr_return aw rdata in
  let data_bus := walk ++ [(BusLoad pa w RData, BusOk rdata)] in
  let h_read := set_icache (set_tlb h tlb_data) ic in
  let h_written := write_xreg (set_reservation h_read (Some pa)) rd value in
  let h_final := set_sbuf (retire_to h_written (bv_add_Z (hart_pc h) 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x2F ->
  decode32 raw = Some (I_LR aw aq rl rd rs1) ->
  fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus fetch_bus ram ram ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state (sail_mip_before_callback s), mem)
    (ST.F_Base raw) (fetched, mem) tf ->
  R_scalar_direct_translation_cache tlb fetched ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state (sail_mip_before_callback s))) ->
  Forall scalar_ram_load_store_success fetch_bus ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) ->
  bus_txns_step bus walk ram ram ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_bus ++ data_bus)) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary ram_size sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va w rdata value
    data_bus h_read h_written h_final sys_final Hsize Hboundary Hwait Hnone Hop Hdecode
    Hsource Hbus Hfetch Hfetched_cache Hfetch_frame Hfetch_trace Hpaging Hsatp Hstatus
    Hlegal Hpmm Halign_va Hdata Hwalk Hrange Hpmp.
  assert (Halign : is_aligned pa w = true)
    by (eapply translate_addr_direct_success_preserves_alignment; eassumption).
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\
      bv_unsigned pa + width_bytes_Z w <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Hwidth : 0 < width_bytes_Z w).
  { destruct aw; [change (0 < 4) | change (0 < 8)]; lia. }
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  assert (Hpma : pma_check_access cfg pa w AccLoad true false = Some pma_ram_attrs).
  { unfold pma_check_access, pma_check_range. rewrite Hvalid.
    unfold cfg, board. rewrite (scalar_sail_board_ram_pma_lookup ram_size 0 pa
      (width_bytes_Z w) Hsize Hwidth Hlo Hhi). destruct aw; reflexivity. }
  rewrite Hdecode in Hsource.
  set (sail_insn := ST.LOADRES (aq, rl, ST.Regidx rs1, width_bytes_Z w, ST.Regidx rd)).
  eapply (scalar_exact_board_atomic_macro_from_fetch_and_data_translation_with_controls
     ram_size sys h s step_no raw (I_LR aw aq rl rd rs1) sail_insn rd value (Some pa)
     tlb tlb_data ic fetch_bus data_bus ram Hsize Hboundary Hwait Hnone).
  - intros sampled Hsample Hcache Hcontrols Hmisa.
    split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, tf, [].
    split; [exact Hfetch|]. split; [exact Hfetched_cache|]. split; [exact Hfetch_frame|].
    unfold sail_insn, w. rewrite (scalar_decoded_lr_sail_decode raw aw aq rl rd rs1 Hop Hdecode).
    constructor.
  - intros body Hrelated Hcontrols Hcache Hbody_misa _.
    set (h_fetch := set_icache (set_tlb h tlb) ic).
    pose proof (scalar_paging_registers_from_hart h_fetch body eff Hrelated Hpaging Hsatp)
      as Hpaging_body.
    assert (Hexact_controls : scalar_exact_board_sv39_controls ram_size body).
    { eapply scalar_exact_board_sv39_controls_frame; [|exact (scalar_exact_boundary_controls _ _ _ _ Hboundary)].
      intros r Hr. apply Hcontrols. unfold scalar_exact_board_sv39_control_registers in Hr.
      unfold scalar_board_control_registers. cbn [In] in Hr |- *. tauto. }
    destruct Hexact_controls as [Hpma_table Hhtif Hukte Hsse Hpbmte].
    assert (HSbody : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
    { rewrite Hbody_misa, (scalar_exact_board_boundary_misa sys h s ram_size Hboundary). reflexivity. }
    assert (Hpmm_body : scalar_pmm_disabled body eff).
    { eapply scalar_board_controls_frame_pmm; eassumption. }
    destruct (scalar_source_atomic_direct_translation_runs_sail_with_trace board cfg h_fetch body
      rom ram AccLoad (ST.LoadReserved (aq, rl, ST.Data)) va walk pa tlb_data
      Hrelated Hcache Hpaging_body (Sv39AtomicPermLR aq rl) (fun _ => Hukte) Hsse Hpbmte
      (scalar_exact_board_ram_pte_reads_paired ram_size 0 cs va body ram
        (scalar_exact_board_pte_pma_regions ram_size 0 body Hsize Hpma_table)
        (R_hart_pmp _ _ Hrelated) Hlegal Hhtif) Hdata Hwalk)
      as (translated & ttranslation & Htranslation & _ & _ & Hnew_cache & Hframe).
    pose proof (R_hart_frame_tlb _ _ _ Hrelated Hframe) as Hrelated_translated.
    destruct (sail_exact_board_lr_checked_read ram_size cs translated rom ram pa eff aq rl aw
      Hsize Hrange Halign (R_hart_pmp _ _ Hrelated_translated) Hlegal Hpmp
      ltac:(now rewrite Hframe by discriminate) ltac:(now rewrite Hframe by discriminate))
      as (tread & Hchecked).
    destruct (sail_aligned_atomic_virtual_geometry va aw Halign_va) as (Halign_virt & Hsplit).
    assert (Hoffset : bv_add (read_xreg h_fetch rs1) (sext64 (Z_to_bv 12 0)) = va).
    { change (@add_vec_int 64 va 0 = va). apply ScalarAccessVirtualRead.add_addr_zero. }
    destruct (scalar_exact_board_lr_execute_loadres_after_translation
      board h_fetch body translated mem va pa aq rl aw rs1 rd ttranslation tread
      Hrelated Hrelated_translated Hpaging_body Hstatus HSbody Hpmm_body eq_refl Hoffset
      Hvalid Halign ltac:(intros T err [regs memory]; reflexivity) Htranslation Hchecked
      Halign_virt Hsplit) as (trace & Hexecute).
    exists translated, trace. split; [exact Hnew_cache|]. split; [exact Hframe|].
    assert (Hvalue : Sail.sign_extend' 64 (sail_lr_payload ram pa w) = value).
    { unfold w, value, rdata. destruct aw; [apply sail_lr_return_agrees_aw4|apply sail_lr_return_agrees_aw8]. }
    change (Sail.sign_extend' 64 (sail_lr_payload ram pa w)) with
      (Sail.sign_extend' 64 (sail_lr_payload (sail_main_ram mem) pa w)) in Hvalue.
    rewrite <- Hvalue. exact Hexecute.
  - intros Hfetch_source Hsbuf. unfold data_bus.
    exact (@StepUsing_LR H translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h fetch_bus walk 4 raw tlb ic
      aw aq rl rd rs1 pa tlb_data pma_ram_attrs rdata Hwait Hnone Hfetch_source Hsbuf
      Halign_va Hdata Hpmp Hpma).
  - unfold data_bus. eapply bus_txns_step_append; [exact Hwalk|].
    econstructor; [|constructor]. unfold rdata, sail_lr_load_value. now apply Ram_Load.
  - eapply Forall_impl with (P := scalar_ram_load_store_success).
    { intros t Ht. exact (proj2 Ht). }
    unfold data_bus. repeat rewrite Forall_app. repeat split.
    + exact Hfetch_trace.
    + eapply scalar_direct_success_translation_load_store_trace; eassumption.
    + constructor; [split; [exact I|eexists; reflexivity]|constructor].
Qed.

Theorem scalar_exact_board_lr_from_matched_fetch `{FloatOps} ram_size sys h s step_no
    raw aw aq rl rd rs1 tlb tlb_data ic fetch_bus walk pa fetched tf :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := read_xreg h rs1 in
  let w := atomic_width_to_access aw in
  let rdata := sail_lr_load_value ram pa w in
  let value := vm_lr_return aw rdata in
  let data_bus := walk ++ [(BusLoad pa w RData, BusOk rdata)] in
  let h_read := set_icache (set_tlb h tlb_data) ic in
  let h_written := write_xreg (set_reservation h_read (Some pa)) rd value in
  let h_final := set_sbuf (retire_to h_written (bv_add_Z (hart_pc h) 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x2F ->
  decode32 raw = Some (I_LR aw aq rl rd rs1) ->
  fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus fetch_bus ram ram ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state (sail_mip_before_callback s), mem)
    (ST.F_Base raw) (fetched, mem) tf ->
  R_scalar_direct_translation_cache tlb fetched ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state (sail_mip_before_callback s))) ->
  Forall scalar_ram_load_store_success fetch_bus ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) ->
  bus_txns_step bus walk ram ram ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_bus ++ data_bus)) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary ram_size sys_final h_final final.
Proof.
  cbv zeta.
  intros Hsize Hboundary Hwait Hnone Hop Hdecode Hsource Hbus Hfetch Hcache Hframe Htrace
    Hpaging Hsatp Hstatus Hlegal Hpmm Halign Htranslate Hwalk Hrange Hpmp.
  destruct (scalar_exact_board_lr_from_matched_fetch_with_controls
    ram_size sys h s step_no raw aw aq rl rd rs1 tlb tlb_data ic fetch_bus walk pa fetched tf
    Hsize Hboundary Hwait Hnone Hop Hdecode Hsource Hbus Hfetch Hcache Hframe Htrace
    Hpaging Hsatp Hstatus Hlegal Hpmm Halign Htranslate Hwalk Hrange Hpmp)
    as (final & trace & Hsource_step & Hmacro & Houtcome & Hclocked & Hexact & _).
  exists final, trace. exact (conj Hsource_step (conj Hmacro (conj Houtcome (conj Hclocked Hexact)))).
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_lr_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw aw aq rl rd rs1 fetched trace,
    bv_extract 0 7 raw = Z_to_bv 7 0x2F /\
    decode32 raw = Some (I_LR aw aq rl rd rs1) /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h txns tlb ic,
      related sys h s -> mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccLoad in
      let va := read_xreg h rs1 in
      let w := atomic_width_to_access aw in
      (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
      is_aligned va w = true /\
      exists walk pa tlb_data,
        translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
        bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
          walk (sys_ram sys) (sys_ram sys) /\
        range_contains (vb_ram_base board) (vb_ram_size board) pa w = true /\
        pmp_check (csr_pmp cs) eff pa w AccLoad = true).

Theorem scalar_exact_board_lr_round i sys h s :
  related sys h s ->
  scalar_exact_board_lr_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (_ & _ & Hactive & Hdispatch & raw & aw & aq & rl & rd & rs1 & fetched & tf & Hop & Hdecode &
     Hactual & Hpolicy).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  assert (Hwait : hart_wait h = false)
    by exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Hpc & _ & _ & _ & _ & Hpmm).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched tf
    Hboundary Hpaging Hsatp Hlegal Hcoherent Hpc Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  destruct (Hpolicy sys h txns tlb ic Hrelated eq_refl Hsource)
    as (Hmachine & Halign & walk & pa & tlb_data & Htranslate & Hwalk & Hrange & Hpmp).
  destruct (scalar_exact_board_lr_from_matched_fetch 0x80000000 sys h s (input_step_no i)
    raw aw aq rl rd rs1 tlb tlb_data ic txns walk pa fetched tf
    ltac:(lia) Hboundary Hwait Hnone Hop Hdecode Hsource Hbus Hfetch Hcache Hframe Htrace
    Hpaging Hsatp Hstatus Hlegal (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccLoad) Hmachine)
    Halign Htranslate Hwalk Hrange Hpmp)
    as (final & trace & _ & Hrun & _ & [[Hschedule _ _] _] & Hfinal).
  set (value := vm_lr_return aw (sail_lr_load_value (sys_ram sys) pa (atomic_width_to_access aw))).
  set (h' := set_sbuf (retire_to
    (write_xreg (set_reservation (set_icache (set_tlb h tlb_data) ic) (Some pa)) rd value)
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hfinal].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
Qed.

End Replay.
