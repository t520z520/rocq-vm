(** * Paged instruction fetch composed with an aligned RAM STORE *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps PMP Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv RamChunks XRegBridge IrqEquivTimerProfile PmpEquiv Sv39EquivPmpScan
  MemComposition RamChunks StoreBuffer TryStepSuccess ScalarAccessPointerMask ScalarAccessPaging ScalarMstatusModePreservation
  ScalarAccessBoardScalarSetup ScalarAccessBootPma ScalarAccessAlignedStoreFrameMacro
  ScalarAccessUpdateMip SailBoardInputs IrqEquivUpdateFull MacroSchedule FenceEquiv
  ScalarAccessTranslatedAlignment ScalarAccessBoardAlignedStore ScalarAccessBoardPagedFetch
  DirectTlbInvariant BareFetch ScalarAccessExecuteStore PrivEquiv_MretSretMacro.

From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessBoardControls ScalarAccessBoardSoftwareMip.

Import ListNotations.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardPostlude.

Open Scope Z_scope.
From RocqVMProofs.SailEquiv Require SailPostlude.

Theorem scalar_sail_board_paged_aligned_store_macro `{FloatOps} ram_size sys h
    s fetched translated step_no exit_wait w
    (imm : mword 12) (rs1 rs2 : reg_id) (fetch_pa pa : paddr) tlb1 tlb2
    fetch_walk walk low_trace translate_trace :
  let bcfg := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg bcfg 0 in
  let translate := translate_addr_direct in
  let input := sail_board_macro_input ram_size sys step_no exit_wait in
  let irqs := input_hart_irqs input in
  let mtime := input_mtime input in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z w in
  let len := width_bytes w in
  let raw := ram_word32 ram fetch_pa in
  let fetch_hi := bv_add_Z fetch_pa 2 in
  let ic_lo := icache_insert_half (hart_icache h) fetch_pa (ram_half ram fetch_pa) in
  let ic1 := icache_insert_half ic_lo fetch_hi (ram_half ram fetch_hi) in
  let fetch_bus := (fetch_walk ++ [ram_read_txn ram RFetch (fetch_pa, W2)]) ++
    [ram_read_txn ram RFetch (fetch_hi, W2)] in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let value := scalar_store_payload w (read_xreg h rs2) in
  let h_ret := retire_to (set_sbuf (set_icache (set_tlb h tlb2) ic1)
    (sbuf_enqueue_bytes_aux pa (bv_to_little_endian (Z.of_nat len) 8
      (bv_unsigned value)))) (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf h_ret [] in
  let final_ram := mem_write_bytes ram pa
    (bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned value)) in
  (0 < ram_size <= 0x80000000) ->
  R_hart h s ->
  R_sail_board_devices sys s ->
  scalar_mip_software_frame cs s ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  hart_wait h = false ->
  hart_sbuf h = [] ->
  select_pending_interrupt cs priv irqs mtime = None ->
  translation_active cs priv = true ->
  Z.rem (bv_unsigned (hart_pc h)) 4 = 0 ->
  bv_extract 0 2 raw = Z_to_bv 2 3 ->
  raw = encode_store w imm rs1 rs2 ->
  tlb_slot_unique (hart_tlb h) ->
  translate cfg cs (hart_tlb h) priv AccFetch (hart_pc h) fetch_walk
    (TransOk fetch_pa tlb1) ->
  bus_txns_step bus fetch_walk ram ram ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr (hart_pc h)) (ST.InstructionFetch tt)
      (pmp_sail_priv priv))
    (sample_retirement_state s_irq, mem)
    (Values.Ok (ST.Physaddr fetch_pa, ST.PBMT_PMA, tt)) (fetched, mem) low_trace ->
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) fetch_pa W4 = true ->
  pmp_check (csr_pmp cs) priv fetch_pa W4 AccFetch = true ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state s_irq)) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)) ->
  scalar_pmm_disabled
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)) eff ->
  is_aligned va w = true ->
  translate cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) ->
  bus_txns_step bus walk ram ram ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), mem)
    (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) translate_trace ->
  (forall r, r <> sail_tlb_reg ->
    ST.register_lookup r translated =
      ST.register_lookup r (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4))) ->
  paddr_valid pa = true ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base bcfg) (vb_ram_size bcfg) pa len = true ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists trace,
    hart_labeled_macro_step translate cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired
        ((fetch_bus ++ walk) ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa
          (bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned value))))) h_final final_ram /\
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false
      (tick_clock_state (successful_try_step_state translated))
      (mkSailPhysicalMemory rom final_ram) trace /\
    R_hart h_final (tick_clock_state (successful_try_step_state translated)) /\
    (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
     sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace HRetired) /\
    R_sail_board_devices
      (BuildSysState (<[0%nat := h_final]> (sys_harts sys)) rom final_ram (clint_tick (sys_clint sys))
        (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))
      (tick_clock_state (successful_try_step_state translated)) /\
    (exit_wait = false ->
     scalar_source_single_hart sys ->
     sys_harts sys !! 0%nat = Some h ->
     clos_refl_trans SysState (fun before after => sys_step bcfg before EvSilent after)
       sys (scalar_source_board_tick (scalar_source_board h_final sys final_ram))) /\
    (R_scalar_direct_translation_cache tlb2 translated ->
     R_scalar_direct_translation_cache (hart_tlb h_final) (tick_clock_state (successful_try_step_state translated))) /\
    scalar_board_controls_preserved s (tick_clock_state (successful_try_step_state translated)) /\
    scalar_mip_software_frame (hart_csr h_final) (tick_clock_state (successful_try_step_state translated)).
Proof.
  intros bcfg cfg translate input irqs mtime rom ram s_irq handle mem bus cs priv eff width len
    raw fetch_hi ic_lo ic1 fetch_bus va value h_ret h_final final_ram
    Hsize Hrel Hdev Hsoftware Htable Hhtif HS Hwait Hempty Hpending Hactive_fetch Hpc Hword
    Hraw Hunique Hlow Hfetch_walk Hlow_run Hfetch_range Hfetch_pmp Hfetch_frame Hstatus Hprofile
    Hpmm Hva Hsrc_translate Hwalk Htranslate Htranslate_frame Hvalid Hlegal Hdenied Hrange
    Hhtif_trans Hcycle Hretire.
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no exit_wait h s mem
    Hrel HS Hdev Hsoftware) as (irq_trace & Hirq & Hirq_rel & Hmip & Hmask).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  assert (Htable_sample : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions)
      (sample_retirement_state s_irq) = sail_rva20s64_pma_regions).
  { rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  assert (Hhtif_sample : ST.register_lookup
      (ST.R_option_bitvector_64 ST.htif_tohost_base) (sample_retirement_state s_irq) = None).
  { rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sail_board_paged_fetch32_from_low ram_size 0 h
      (sample_retirement_state s_irq) fetched rom ram fetch_pa tlb1 fetch_walk low_trace
      Hsample Hsize Hfetch_frame Htable_sample Hactive_fetch Hpc Hword Hunique Hlow
      Hfetch_walk Hlow_run Hfetch_range Hlegal Hfetch_pmp Hhtif_sample)
    as (Hsource_fetch & Hfetch_bus & t_bytes & t_fetch & Hbytes & Hfetch).
  change (fetch_instr_using translate cfg h fetch_bus
    (FetchOk 4 raw (decode32 raw) tlb1 ic1)) in Hsource_fetch.
  change (sail_run handle (Sail.fetch tt) (sample_retirement_state s_irq, mem)
    (ST.F_Base raw) (fetched, mem) t_fetch) in Hfetch.
  assert (Hdecoded : decode32 raw = Some (I_Store w rs1 rs2 (sext64 imm))).
  { rewrite Hraw. apply vm_decode_store. }
  rewrite Hdecoded in Hsource_fetch.
  rewrite Hraw in Hfetch.
  destruct (scalar_sail_board_aligned_ram_store_macro ram_size sys step_no exit_wait h s fetched
    translated rom ram w imm rs1 rs2 pa raw tlb1 ic1 tlb2 fetch_bus walk t_fetch
    translate_trace Hwait Hempty Hpending Hrel HS Hdev Hsoftware Hsize Htable Hsource_fetch
    Hfetch_bus Hfetch Hfetch_frame Hstatus Hprofile Hpmm Hva Hsrc_translate Hwalk Htranslate
    Htranslate_frame Hvalid Hlegal Hdenied Hrange Hhtif_trans Hcycle Hretire)
    as (trace & Hsource & Hsail & Hrelated & Houtcome & Hdevices).
  exists trace. split; [exact Hsource|]. split; [exact Hsail|].
  split; [exact Hrelated|]. split; [exact Houtcome|]. split; [exact Hdevices|].
  split.
  - intros Hexit Hsingle Hhart. subst exit_wait.
    eapply scalar_sail_board_source_macro_realizes_sys_steps with
      (observation := mkHartMacroObservation HRetired
        ((fetch_bus ++ walk) ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa
          (bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned value))))).
    + apply scalar_sail_board_ram_trace_routes.
    + exact Hsingle.
    + exact Hhart.
    + eapply scalar_hart_ram_macro_trace_routable; [|exact Hsource].
      cbn [macro_bus_trace]. unfold fetch_bus.
      repeat (apply Forall_app; split).
      all: try solve [eapply scalar_direct_success_translation_load_store_trace; eassumption].
      all: try solve [apply scalar_drain_trace_succeeds].
      all: constructor; [apply scalar_ram_read_txn_success|constructor].
    + exact Hsource.
  - split.
    + intro Hcache. change (R_scalar_direct_translation_cache tlb2
        (tick_clock_state (successful_try_step_state translated))).
      now apply scalar_ram_store_clock_preserves_direct_cache.
    + split.
      * exact (scalar_board_store_preserves_controls s fetched translated Hfetch_frame Htranslate_frame).
      * change (scalar_mip_software_frame (bump_counters true cs)
          (tick_clock_state (successful_try_step_state translated))).
        exact (scalar_ram_store_preserves_software_mip cs s_irq fetched translated
          (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask) Hfetch_frame Htranslate_frame).
Qed.
