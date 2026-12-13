(** * Bare instruction fetch and aligned RAM store on the concrete Sail board *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps Sv39 PMP Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv RamChunks XRegBridge IrqEquivTimerProfile PmpEquiv Sv39EquivPmpScan
  MemComposition ScalarAccessPointerMask ScalarAccessPaging ScalarMstatusModePreservation
  ScalarAccessBoardScalarSetup ScalarAccessBootPma ScalarAccessUpdateMip SailBoardInputs
  IrqEquivUpdateFull MacroSchedule FenceEquiv ScalarAccessTranslatedAlignment
  ScalarAccessBoardAlignedStore ScalarAccessExecuteStore ScalarAccessBoardBareFetch ScalarAccessBareTranslation
  ScalarPagingProfilePreservation SatpModePreservation BareFetch PrivEquiv_MretSretMacro
  CsrMacroMcountinhibit ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessBoardControls ScalarAccessBoardSoftwareMip.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardPostlude TryStepSuccess.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_bare_aligned_store_macro `{FloatOps} ram_size
    sys step_no exit_wait w (imm : mword 12) (rs1 rs2 : reg_id)
    h s :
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
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let tlb := hart_tlb h in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let raw := ram_word32 ram pc in
  let ic_lo := icache_insert_half (hart_icache h) pc (ram_half ram pc) in
  let ic1 := icache_insert_half ic_lo hi (ram_half ram hi) in
  let fetch_bus := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (hi, W2)] in
  let sample := sample_retirement_state s_irq in
  let fetched := sample in
  let translated := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let value := scalar_store_payload w (read_xreg h rs2) in
  let h_body := set_sbuf (set_icache (set_tlb h tlb) ic1) [] in
  let h_ret := retire_to (set_sbuf (set_icache (set_tlb h tlb) ic1)
    (sbuf_enqueue_bytes_aux va (bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned value))))
    (bv_add_Z pc 4) in
  let h_final := set_sbuf h_ret [] in
  let final_ram := mem_write_bytes ram va
    (bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned value)) in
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
  raw = encode_store w imm rs1 rs2 ->
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) pc W4 = true ->
  pmp_check (csr_pmp cs) priv pc W4 AccFetch = true ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled translated eff ->
  is_aligned va w = true ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore va len pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base bcfg) (vb_ram_size bcfg) va len = true ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired
        (fetch_bus ++ scalar_drain_txns (sbuf_enqueue_bytes_aux va
          (bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned value))))) h_final final_ram /\
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false final
      (mkSailPhysicalMemory rom final_ram) trace /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace HRetired /\
    R_hart h_final final /\
    final = tick_clock_state (successful_try_step_state translated) /\
    R_sail_board_devices
      (BuildSysState (<[0%nat := h_final]> (sys_harts sys)) rom final_ram
        (clint_tick (sys_clint sys)) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)) final /\
    (exit_wait = false ->
      scalar_source_single_hart sys ->
      sys_harts sys !! 0%nat = Some h ->
      clos_refl_trans SysState (fun before after => sys_step bcfg before EvSilent after)
        sys (scalar_source_board_tick (scalar_source_board h_final sys final_ram))) /\
    (R_scalar_direct_translation_cache tlb translated ->
      R_scalar_direct_translation_cache (hart_tlb h_final)
        (tick_clock_state (successful_try_step_state translated))) /\
    scalar_board_controls_preserved s (tick_clock_state (successful_try_step_state translated)) /\
    scalar_mip_software_frame (hart_csr h_final)
      (tick_clock_state (successful_try_step_state translated)).
Proof.
  intros bcfg cfg translate input irqs mtime rom ram s_irq handle mem bus cs priv eff width len
    pc hi tlb va raw ic_lo ic1 fetch_bus sample fetched translated value h_body h_ret h_final
    final_ram Hsize Hrel Hdev Hsoftware Htable Hhtif HMisa Hwait Hempty Hpending Hprofile
    Hsatp Hbare_fetch Hbare_store Hpc Hword Hraw Hfetch_range Hfetch_pmp Hstatus Hpmm Hva
    Hlegal Hallow Hrange Hcycle Hretire.
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no exit_wait h s mem
    Hrel HMisa Hdev Hsoftware) as (irq_trace & Hirq & Hirq_rel & Hmip & Hmask).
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
  change (fetch_instr_using translate cfg h fetch_bus
    (FetchOk 4 raw (decode32 raw) tlb ic1)) in Hsource_fetch.
  change (sail_run handle (Sail.fetch tt) (sample, mem) (ST.F_Base raw) (sample, mem) t_fetch) in Hfetch.
  rewrite Hraw, vm_decode_store in Hsource_fetch.
  rewrite Hraw in Hfetch.
  rewrite <- Hraw in Hsource_fetch.
  assert (Hbody : R_hart h fetched) by (unfold fetched; exact Hsample).
  assert (Hnext : R_hart h translated).
  { unfold translated. apply R_hart_put_sail_nextpc. exact Hbody. }
  pose proof (scalar_paging_registers_from_hart h translated eff Hnext Hprofile Hsatp) as Hdata_profile.
  destruct (sail_scalar_translate_bare bcfg cs eff va (ST.Store ST.Data) translated mem
    Hdata_profile Hbare_store eq_refl) as [t_translate Hdata].
  assert (Hsource_data : translate cfg cs tlb priv AccStore va [] (TransOk va tlb)).
  { exact (TransDirect_Bare cfg cs tlb priv AccStore va Hbare_store). }
  assert (Hvalid : paddr_valid va = true).
  { unfold paddr_valid, sail_physical_byte_range in Hrange.
    apply bool_decide_true. change (bv_unsigned va < 2 ^ 56).
    apply bool_decide_eq_true_1 in Hrange. change (0x80000000 <= bv_unsigned va /\
      bv_unsigned va + Z.of_nat len <= 0x80000000 + ram_size) in Hrange.
    destruct Hrange as [Hlo Hhi]. change (bv_unsigned va < 72057594037927936). lia. }
  assert (Hhtif_translated : ST.register_lookup
      (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None).
  { unfold translated.
    assert (Hneq : ST.register_beq (ST.R_option_bitvector_64 ST.htif_tohost_base)
      sail_nextpc_reg = false) by (vm_compute; reflexivity).
    rewrite (nextpc_lookup_other (ST.R_option_bitvector_64 ST.htif_tohost_base)
      fetched (@add_vec_int 64 (sail_pc fetched) 4) Hneq). exact Hhtif_sample. }
  assert (Hfetch_frame : forall r, r <> sail_tlb_reg ->
      ST.register_lookup r fetched = ST.register_lookup r sample).
  { intros r Hr. unfold fetched. reflexivity. }
  assert (Htranslate_frame : forall r, r <> sail_tlb_reg ->
      ST.register_lookup r translated = ST.register_lookup r translated).
  { intros r Hr. reflexivity. }
  destruct (scalar_sail_board_aligned_ram_store_macro ram_size sys step_no exit_wait h s
    fetched translated rom ram w imm rs1 rs2 va raw tlb ic1 tlb fetch_bus [] t_fetch t_translate
    Hwait Hempty Hpending Hrel HMisa Hdev Hsoftware Hsize Htable Hsource_fetch Hfetch_bus Hfetch
    Hfetch_frame Hstatus Hdata_profile Hpmm Hva Hsource_data
    ltac:(constructor) Hdata Htranslate_frame Hvalid Hlegal Hallow Hrange Hhtif_translated
    Hcycle Hretire) as (trace & Hsource & Hsail & Hrelated & Houtcome & Hdevices).
  assert (Hactive : ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt).
  { exact (R_hart_active h s Hrel Hwait). }
  exists (tick_clock_state (successful_try_step_state translated)), trace.
  split; [exact Hsource|]. split; [exact Hsail|].
  split; [apply Houtcome; exact Hactive|]. split; [exact Hrelated|].
  split; [reflexivity|]. split; [exact Hdevices|].
  split.
  - intros Hexit Hsingle Hhart. subst exit_wait.
    eapply scalar_sail_board_source_macro_realizes_sys_steps with
      (observation := mkHartMacroObservation HRetired
        (fetch_bus ++ scalar_drain_txns (sbuf_enqueue_bytes_aux va
          (bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned value))))).
    + apply scalar_sail_board_ram_trace_routes.
    + exact Hsingle.
    + exact Hhart.
    + eapply scalar_hart_ram_macro_trace_routable; [|exact Hsource].
      cbn [macro_bus_trace]. rewrite Forall_app. split.
      * unfold fetch_bus. repeat (constructor; [apply scalar_ram_read_txn_success|]).
        constructor.
      * apply scalar_drain_trace_succeeds.
    + exact Hsource.
  - split.
    + intro Hcache. change (R_scalar_direct_translation_cache tlb
        (tick_clock_state (successful_try_step_state translated))).
      now apply scalar_ram_store_clock_preserves_direct_cache.
    + split.
      * exact (scalar_board_store_preserves_controls s fetched translated Hfetch_frame Htranslate_frame).
      * change (scalar_mip_software_frame (bump_counters true cs)
          (tick_clock_state (successful_try_step_state translated))).
        exact (scalar_ram_store_preserves_software_mip cs s_irq fetched translated
          (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask) Hfetch_frame Htranslate_frame).
Qed.
