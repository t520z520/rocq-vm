(** * Paged instruction fetch composed with an aligned RAM load *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps PMP Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv RamChunks XRegBridge IrqEquivTimerProfile PmpEquiv Sv39EquivPmpScan MemComposition
  ScalarAccessPointerMask ScalarAccessPaging ScalarMstatusModePreservation
  ScalarAccessBoardScalarSetup ScalarAccessBootPma ScalarAccessAlignedLoadFrameMacro
  ScalarAccessUpdateMip SailBoardInputs IrqEquivUpdateFull MacroSchedule FenceEquiv
  ScalarAccessTranslatedAlignment ScalarAccessBoardAlignedLoad ScalarAccessBoardPagedFetch
  DirectTlbInvariant BareFetch PrivEquiv_MretSretMacro.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardPostlude TryStepSuccess.

From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessBoardControls ScalarAccessBoardSoftwareMip.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_paged_aligned_load_macro `{FloatOps} ram_size sys h
    s fetched translated step_no exit_wait w (signed : bool)
    (imm : mword 12) (rs rd : reg_id) (fetch_pa pa : paddr) tlb1 tlb2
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
  let attrs := pma_ram_attrs in
  let eff := effective_priv cs priv AccLoad in
  let width := width_bytes_Z w in
  let len := width_bytes w in
  let raw := ram_word32 ram fetch_pa in
  let fetch_hi := bv_add_Z fetch_pa 2 in
  let ic_lo := icache_insert_half (hart_icache h) fetch_pa (ram_half ram fetch_pa) in
  let ic1 := icache_insert_half ic_lo fetch_hi (ram_half ram fetch_hi) in
  let fetch_bus := (fetch_walk ++ [ram_read_txn ram RFetch (fetch_pa, W2)]) ++
    [ram_read_txn ram RFetch (fetch_hi, W2)] in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let bytes := mem_read_bytes ram pa len in
  let h_read := set_icache (set_tlb h tlb2) ic1 in
  let value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
  let h_write := write_xreg h_read rd value in
  let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
  let initial_body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let final_body := sail_xwrite translated rd value in
  let data_bus := walk ++ [ram_read_txn ram RData (pa, w)] in
  (w = W8 -> signed = true) ->
  0 < ram_size <= 0x80000000 ->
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
  raw = encode_load w signed imm rs rd ->
  tlb_slot_unique (hart_tlb h) ->
  translate cfg cs (hart_tlb h) priv AccFetch (hart_pc h) fetch_walk (TransOk fetch_pa tlb1) ->
  bus_txns_step bus fetch_walk ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr (hart_pc h)) (ST.InstructionFetch tt)
    (pmp_sail_priv priv)) (sample_retirement_state s_irq, mem)
    (Values.Ok (ST.Physaddr fetch_pa, ST.PBMT_PMA, tt)) (fetched, mem) low_trace ->
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) fetch_pa W4 = true ->
  pmp_check (csr_pmp cs) priv fetch_pa W4 AccFetch = true ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state s_irq)) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff initial_body ->
  scalar_pmm_disabled initial_body eff ->
  is_aligned va w = true ->
  translate cfg cs tlb1 priv AccLoad va walk (TransOk pa tlb2) ->
  bus_txns_step bus walk ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (initial_body, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) translate_trace ->
  (forall r, r <> sail_tlb_reg ->
    ST.register_lookup r translated = ST.register_lookup r initial_body) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len attrs) = None ->
  sail_physical_byte_range (vb_ram_base bcfg) (vb_ram_size bcfg) pa len = true ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_bus ++ data_bus)) h_final ram /\
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace HRetired /\
    R_hart h_final final /\
    final = tick_clock_state (successful_try_step_state final_body) /\
    R_sail_board_devices
      (BuildSysState (<[0%nat := h_final]> (sys_harts sys)) rom ram (clint_tick (sys_clint sys))
        (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))
      final /\
    (exit_wait = false ->
     scalar_source_single_hart sys ->
     sys_harts sys !! 0%nat = Some h ->
     clos_refl_trans SysState (fun before after => sys_step bcfg before EvSilent after)
       sys (scalar_source_board_tick (scalar_source_board h_final sys ram))) /\
    (R_scalar_direct_translation_cache tlb2 translated ->
     R_scalar_direct_translation_cache (hart_tlb h_final) final) /\
    scalar_board_controls_preserved s final /\
    scalar_mip_software_frame (hart_csr h_final) final.
Proof.
  intros bcfg cfg translate input irqs mtime rom ram s_irq handle mem bus cs priv attrs eff width len
    raw fetch_hi ic_lo ic1 fetch_bus va bytes h_read value h_write h_final initial_body final_body
    data_bus Hwidth Hsize Hrel Hdev Hsoftware Htable Hhtif HS Hwait Hempty Hpending
    Hactive_fetch Hpc Hword Hraw Hunique Hlow Hfetch_walk Hlow_run Hfetch_range Hfetch_pmp
    Hfetch_frame Hstatus Hprofile Hpmm Hva Hsrc_translate Hwalk Htranslate Htranslate_frame
    Hlegal Hallow Hrange Hcycle Hretire.
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no exit_wait h s mem
    Hrel HS Hdev Hsoftware) as (irq_trace & Hirq & Hirq_rel & Hmip & Hmask).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  assert (Htable_sample : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions)
    (sample_retirement_state s_irq) = sail_rva20s64_pma_regions).
  { rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  assert (Hhtif_sample : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base)
    (sample_retirement_state s_irq) = None).
  { rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sail_board_paged_fetch32_from_low ram_size 0 h (sample_retirement_state s_irq)
    fetched rom ram fetch_pa tlb1 fetch_walk low_trace Hsample Hsize Hfetch_frame Htable_sample
    Hactive_fetch Hpc Hword Hunique Hlow Hfetch_walk Hlow_run Hfetch_range Hlegal Hfetch_pmp Hhtif_sample)
    as (Hsource_fetch & Hfetch_bus & t_bytes & t_fetch & Hbytes & Hfetch).
  change (fetch_instr_using translate cfg h fetch_bus (FetchOk 4 raw (decode32 raw) tlb1 ic1))
    in Hsource_fetch.
  change (sail_run handle (Sail.fetch tt) (sample_retirement_state s_irq, mem)
    (ST.F_Base raw) (fetched, mem) t_fetch) in Hfetch.
  rewrite Hraw, vm_decode_load in Hsource_fetch by exact Hwidth.
  rewrite Hraw in Hfetch.
  destruct (scalar_sail_board_aligned_load_macro ram_size sys h s fetched translated step_no exit_wait
    w signed imm rs rd pa (encode_load w signed imm rs rd) tlb1 ic1 tlb2 fetch_bus walk t_fetch
    translate_trace Hwidth Hsize Hrel Hdev Hsoftware Htable Hhtif HS Hwait Hempty Hpending
    Hsource_fetch Hfetch_bus Hfetch Hfetch_frame Hstatus Hprofile Hpmm Hva Hsrc_translate
    Hwalk Htranslate Htranslate_frame Hlegal Hallow Hrange Hcycle Hretire)
    as (final & trace & Hsource & Hsail & Houtcome & Hrelated & Hendpoint & Hdevices).
  exists final, trace. split; [exact Hsource|]. split; [exact Hsail|].
  split; [exact Houtcome|]. split; [exact Hrelated|]. split; [exact Hendpoint|].
  split; [exact Hdevices|].
  split.
  - intros Hexit Hsingle Hhart. subst exit_wait.
    eapply scalar_sail_board_source_macro_realizes_sys_steps with
      (observation := mkHartMacroObservation HRetired (fetch_bus ++ data_bus)).
    + apply scalar_sail_board_ram_trace_routes.
    + exact Hsingle.
    + exact Hhart.
    + eapply scalar_hart_ram_macro_trace_routable; [|exact Hsource].
      cbn [macro_bus_trace]. unfold fetch_bus, data_bus.
      repeat (apply Forall_app; split).
      all: try solve [eapply scalar_direct_success_translation_load_store_trace; eassumption].
      all: constructor; [apply scalar_ram_read_txn_success|constructor].
    + exact Hsource.
  - split.
    + intro Hcache. rewrite Hendpoint.
      replace (hart_tlb h_final) with tlb2.
      * exact (scalar_ram_load_clock_preserves_direct_cache tlb2 translated rd value Hcache).
      * unfold h_final, h_write, h_read, retire_to, write_xreg.
        destruct (decidable.bool_decide (bv_unsigned rd = 0)); reflexivity.
    + rewrite Hendpoint. split.
      * exact (scalar_board_load_preserves_controls s fetched translated rd value Hfetch_frame Htranslate_frame).
      * replace (hart_csr h_final) with (bump_counters true cs).
        -- exact (scalar_ram_load_preserves_software_mip cs s_irq fetched translated rd value
             (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask) Hfetch_frame Htranslate_frame).
        -- unfold h_final, h_write, h_read, retire_to, write_xreg.
           destruct (decidable.bool_decide (bv_unsigned rd = 0)); reflexivity.
Qed.
