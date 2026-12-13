(** * Bare instruction fetch and aligned RAM load on the concrete Sail board *)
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
  ScalarAccessTranslatedAlignment ScalarAccessBoardAlignedLoad ScalarAccessBoardBareFetch
  ScalarAccessBareTranslation ScalarPagingProfilePreservation SatpModePreservation BareFetch PrivEquiv_MretSretMacro.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardPostlude TryStepSuccess.

From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessBoardControls ScalarAccessBoardSoftwareMip.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_bare_aligned_load_macro `{FloatOps} ram_size sys h
    s step_no exit_wait w (signed : bool) (imm : mword 12) (rs rd : reg_id) :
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
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let tlb := hart_tlb h in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := ram_word32 ram pc in
  let ic_lo := icache_insert_half (hart_icache h) pc (ram_half ram pc) in
  let ic1 := icache_insert_half ic_lo hi (ram_half ram hi) in
  let fetch_bus := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (hi, W2)] in
  let data_bus := [ram_read_txn ram RData (va, w)] in
  let sample := sample_retirement_state s_irq in
  let initial_body := put_sail_nextpc sample (@add_vec_int 64 (sail_pc sample) 4) in
  let bytes := mem_read_bytes ram va len in
  let h_read := set_icache (set_tlb h tlb) ic1 in
  let value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
  let h_write := write_xreg h_read rd value in
  let h_final := set_sbuf (retire_to h_write (bv_add_Z pc 4)) [] in
  let final_body := sail_xwrite initial_body rd value in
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
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  translation_active cs priv = false ->
  translation_active cs eff = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_extract 0 2 raw = Z_to_bv 2 3 ->
  raw = encode_load w signed imm rs rd ->
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) pc W4 = true ->
  pmp_check (csr_pmp cs) priv pc W4 AccFetch = true ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled initial_body eff ->
  is_aligned va w = true ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad va len attrs) = None ->
  sail_physical_byte_range (vb_ram_base bcfg) (vb_ram_size bcfg) va len = true ->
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
    (R_scalar_direct_translation_cache tlb s ->
     R_scalar_direct_translation_cache (hart_tlb h_final) final) /\
    scalar_board_controls_preserved s final /\
    scalar_mip_software_frame (hart_csr h_final) final.
Proof.
  intros bcfg cfg translate input irqs mtime rom ram s_irq handle mem bus cs priv attrs eff width len
    pc hi tlb va raw ic_lo ic1 fetch_bus data_bus sample initial_body bytes h_read value h_write
    h_final final_body Hwidth Hsize Hrel Hdev Hsoftware Htable Hhtif HS Hwait Hempty Hpending
    Hprofile Hsatp Hbare_fetch Hbare_load Hpc Hword Hraw Hfetch_range Hfetch_pmp Hstatus Hpmm
    Hva Hlegal Hallow Hrange Hcycle Hretire.
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no exit_wait h s mem
    Hrel HS Hdev Hsoftware) as (irq_trace & Hirq & Hirq_rel & Hmip & Hmask).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  assert (Htable_sample : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) sample =
    sail_rva20s64_pma_regions).
  { unfold sample. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  assert (Hhtif_sample : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) sample = None).
  { unfold sample. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sail_board_bare_fetch32 ram_size 0 h sample rom ram Hsize Hsample
    (scalar_paging_registers_from_hart h sample priv Hsample Hprofile Hsatp)
    Hbare_fetch Hpc Hword Hfetch_range Hfetch_pmp Hlegal Htable_sample Hhtif_sample)
    as (Hsource_fetch & Hfetch_bus & t_fetch & Hfetch).
  change (fetch_instr_using translate cfg h fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic1))
    in Hsource_fetch.
  change (sail_run handle (Sail.fetch tt) (sample, mem) (ST.F_Base raw) (sample, mem) t_fetch) in Hfetch.
  rewrite Hraw, vm_decode_load in Hsource_fetch by exact Hwidth. rewrite Hraw in Hfetch.
  assert (Hbody : R_hart h initial_body) by (unfold initial_body; now apply R_hart_put_sail_nextpc).
  pose proof (scalar_paging_registers_from_hart h initial_body eff Hbody Hprofile Hsatp) as Hdata_profile.
  destruct (sail_scalar_translate_bare bcfg cs eff va (ST.Load ST.Data) initial_body mem
    Hdata_profile Hbare_load eq_refl) as [t_translate Hdata].
  assert (Hsource_data : translate cfg cs tlb priv AccLoad va [] (TransOk va tlb)).
  { exact (TransDirect_Bare cfg cs tlb priv AccLoad va Hbare_load). }
  destruct (scalar_sail_board_aligned_load_macro ram_size sys h s sample initial_body step_no exit_wait
    w signed imm rs rd va (encode_load w signed imm rs rd) tlb ic1 tlb fetch_bus [] t_fetch
    t_translate Hwidth Hsize Hrel Hdev Hsoftware Htable Hhtif HS Hwait Hempty Hpending
    Hsource_fetch Hfetch_bus Hfetch ltac:(reflexivity) Hstatus Hdata_profile Hpmm Hva Hsource_data
    ltac:(constructor) Hdata ltac:(reflexivity) Hlegal Hallow Hrange Hcycle Hretire)
    as (final & trace & Hsource & Hsail & Houtcome & Hrelated & Hendpoint & Hdevices).
  exists final, trace. split; [exact Hsource|]. split; [exact Hsail|].
  split; [exact Houtcome|]. split; [exact Hrelated|]. split; [exact Hendpoint|].
  split; [exact Hdevices|]. split.
  - intros Hexit Hsingle Hhart. subst exit_wait.
    eapply scalar_sail_board_source_macro_realizes_sys_steps with
      (observation := mkHartMacroObservation HRetired (fetch_bus ++ data_bus)).
    + apply scalar_sail_board_ram_trace_routes.
    + exact Hsingle.
    + exact Hhart.
    + eapply scalar_hart_ram_macro_trace_routable; [|exact Hsource].
      cbn [macro_bus_trace]. unfold fetch_bus, data_bus.
      repeat (constructor; [apply scalar_ram_read_txn_success|]). constructor.
    + exact Hsource.
  - split.
    + intro Hcache. rewrite Hendpoint.
      replace (hart_tlb h_final) with tlb.
      * apply scalar_ram_load_clock_preserves_direct_cache.
        apply (scalar_direct_cache_lookup_frame tlb s); [|exact Hcache].
        unfold initial_body, put_sail_nextpc.
        rewrite register_lookup_set_other by reflexivity.
        unfold sample. rewrite sample_retirement_lookup_other by reflexivity.
        unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup.
      * unfold h_final, h_write, h_read, retire_to, write_xreg.
        destruct (decidable.bool_decide (bv_unsigned rd = 0)); reflexivity.
    + rewrite Hendpoint. split.
      * exact (scalar_board_load_preserves_controls s sample initial_body rd value
          ltac:(reflexivity) ltac:(reflexivity)).
      * replace (hart_csr h_final) with (bump_counters true cs).
        -- exact (scalar_ram_load_preserves_software_mip cs s_irq sample initial_body rd value
             (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask)
             ltac:(reflexivity) ltac:(reflexivity)).
        -- unfold h_final, h_write, h_read, retire_to, write_xreg.
           destruct (decidable.bool_decide (bv_unsigned rd = 0)); reflexivity.
Qed.
