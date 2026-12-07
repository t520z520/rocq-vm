(** * Retire a single-fragment misaligned RAM STORE under exact PMA *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv XRegBridge PCBridge ClockBridge
  ScalarAccessStoreMacro ScalarAccessSetupPmm ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMisalignedRamStore
  ScalarAccessBoardExactPmaRam ScalarAccessWriteRangeSource ScalarAccessBoardControls
  ScalarAccessSourceFetchReadPrefix
  ScalarAccessBoardPostlude ScalarAccessBoardPostlude SailBoardInputs MacroSchedule
  TryStepSuccess SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement IrqEquivTimerProfile
  PmpEquiv Sv39EquivPmpScan MemComposition RamChunks StoreBuffer
  ScalarAccessUpdateMip ScalarAccessBoardDataPma ScalarAccessBoardScalarSetup
  ScalarAccessTranslatedAlignment ScalarAccessAlignedStoreFrameMacro
  ScalarAccessExecuteStore ScalarAccessBootPma DirectTlbInvariant FenceEquiv
  ScalarMstatusModePreservation ScalarAccessPointerMask ScalarAccessCounterGates
  ScalarAccessSampledNoIrq IrqEquivSourceMipBridge IrqEquivSelect IrqEquivUpdateFull
  SailIrqUpdate BareFetch ScalarAccessPaging.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

(** The fetched and translated states are supplied with their non-TLB frame
    relations. This isolates retirement from scheduler replay and cache closure. *)
Theorem scalar_exact_board_misaligned_ram_store_macro `{FloatOps}
    ram_size sys step_no exit_wait h s fetched addressed translated
    w (imm : mword 12) (rs1 rs2 : reg_id) (pa : paddr) raw tlb1 ic1 tlb2
    fetch_bus walk fetch_trace address_info address_trace paging_trace translate_trace
    irq_trace interrupt_trace reenter_trace reentrant ai :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let input := sail_board_macro_input ram_size sys step_no exit_wait in
  let irqs := input_hart_irqs input in
  let s_irq := sail_mip_before_callback s in
  let mtime := input_mtime input in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z w in
  let len := width_bytes w in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let source := read_xreg h rs2 in
  let bytes := word_to_le_bytes w source in
  let value := scalar_store_payload w source in
  let body_in := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let h_body := set_sbuf (set_icache (set_tlb h tlb2) ic1) [] in
  let h_ret := retire_to (set_sbuf (set_icache (set_tlb h tlb2) ic1)
    (sbuf_enqueue_bytes_aux pa bytes)) (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf h_ret [] in
  let final_ram := mem_write_bytes ram pa bytes in
  hart_wait h = false ->
  hart_sbuf h = [] ->
  select_pending_interrupt cs priv irqs mtime = None ->
  0 < ram_size <= 0x80000000 ->
  R_hart h s_irq ->
  R_sail_board_devices sys s ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) irq_trace ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg
      (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) None (sample_retirement_state s_irq, mem) interrupt_trace ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) reentrant (sample_retirement_state s_irq, mem)
    reenter_trace ->
  fetch_instr_using translate_addr_direct cfg h fetch_bus
    (FetchOk 4 raw (Some (I_Store w rs1 rs2 (sext64 imm))) tlb1 ic1) ->
  bus_txns_step bus fetch_bus ram ram ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state s_irq, mem)
    (ST.F_Base (encode_store w imm rs1 rs2)) (fetched, mem) fetch_trace ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state s_irq)) ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  R_hart h_body translated ->
  R_xregs h_body translated ->
  R_xregs h translated ->
  R_xregs h body_in ->
  sail_nextpc translated = bv_add_Z (hart_pc h) 4 ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated =
    ST.register_lookup r body_in) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff body_in ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body_in))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled body_in eff ->
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)] ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  sail_run handle (Sail.default_access_info (ST.Store ST.Data))
    (body_in, mem) ai (body_in, mem) address_info ->
  sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.sign_extend' 64 imm)
      (ST.Store ST.Data) ai width)
    (body_in, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va))
    (addressed, mem) address_trace ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (addressed, mem) (translation_active cs eff) (addressed, mem) paging_trace ->
  translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) ->
  bus_txns_step bus walk ram ram ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (addressed, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem)
    translate_trace ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
  scalar_board_controls_preserved s translated ->
  clock_gate translated (ST.register_lookup sail_priv_reg translated) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h_body)) 0) ->
  ST.register_lookup sail_minstret_increment_reg translated =
    negb (bv_bit (csr_mcountinhibit (hart_csr h_body)) 2) ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired
        ((fetch_bus ++ walk) ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa bytes))) h_final final_ram /\
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false
      (tick_clock_state (successful_try_step_state translated))
      (mkSailPhysicalMemory rom final_ram) trace /\
    R_hart h_final (tick_clock_state (successful_try_step_state translated)) /\
    (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
      sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace HRetired) /\
    scalar_board_controls_preserved s
      (tick_clock_state (successful_try_step_state translated)) /\
    R_sail_board_devices
      (BuildSysState (<[0%nat := h_final]> (sys_harts sys)) rom final_ram
        (clint_tick (sys_clint sys)) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))
      (tick_clock_state (successful_try_step_state translated)).
Proof.
  intros board cfg input irqs s_irq mtime rom ram handle mem bus cs priv eff width len va source bytes value
    body_in h_body h_ret h_final final_ram Hwait Hempty Hpending Hsize Hirqrel Hdevices Hirq Hinitial Hactive
    Hinterrupt Hreenter Hsrcfetch Hfetchbus Hfetch Hfetchframe Hzeroelp Hrelated Hxrelated
    Hxout Hlanding Hpc Htranslateframe Hstatus Hprofile HS Hpmm Hmisalign Hranges Hpriv Hinfo Haddress
    Hpaging Hsource Hwalkbus Htranslate Htable Hhtif Hpmp Hlegal Hallow Hrange Hcontrols Hcycle Hretire.
  destruct (scalar_exact_board_single_fragment_misaligned_ram_store ram_size cs priv tlb1 tlb2
    addressed translated rom ram va pa w value ai walk paging_trace translate_trace
    Hsize Hmisalign Hranges Hpriv Hpaging Hsource Hwalkbus Htranslate Htable Hhtif Hpmp
    Hlegal Hallow Hrange)
    as (pma_trace & Hstore & Hdata_bus & Hvirtual_write).
  cbn beta zeta in Hstore, Hdata_bus, Hvirtual_write.
  assert (Hpayload : bv_to_little_endian (Z.of_nat (width_bytes w)) 8
      (bv_unsigned value) = bytes).
  { unfold bytes, value. apply scalar_store_payload_agrees. }
  rewrite Hpayload in Hstore, Hdata_bus, Hvirtual_write.
  assert (Hstore' : store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h)
      tlb1 va w bytes walk (StoreOk (sbuf_enqueue_bytes_aux pa bytes) tlb2)).
  { rewrite Hempty. exact Hstore. }
  destruct (scalar_ram_read_prefix (vb_ram_base board) (vb_ram_size board) walk
    (scalar_drain_txns (sbuf_enqueue_bytes_aux pa bytes)) ram final_ram
    (scalar_source_translation_only_loads cfg cs tlb1 priv AccStore va walk
      (TransOk pa tlb2) Hsource) Hdata_bus) as [_ Hdrain].
  assert (Hbody_active : ST.register_lookup SailPostlude.sail_hart_state_reg translated = ST.HART_ACTIVE tt).
  { eapply (R_hart_active h_body translated Hrelated).
    unfold h_body, set_sbuf, set_icache, set_tlb. exact Hwait. }
  pose proof (R_hart_no_trigger_index h_body translated Hrelated) as Htrigger.
  set (ai' := ai).
  destruct (scalar_store_macro_from_virtual board cfg translate_addr_direct irqs mtime h s s_irq fetched
    addressed translated rom ram ram ram final_ram step_no exit_wait w imm rs1 rs2 ai'
    reentrant raw tlb1 ic1 tlb2 (sbuf_enqueue_bytes_aux pa bytes) fetch_bus walk
    irq_trace interrupt_trace reenter_trace fetch_trace address_info address_trace pma_trace
    Hwait Hpending Hempty Hsrcfetch Hstore' Hfetchbus Hwalkbus Hdrain Hirq Hactive Hinterrupt
    Hreenter Hfetch Hzeroelp Hlanding Hinfo Haddress Hvirtual_write Hxout Hpc
    Hbody_active Htrigger)
    as (trace & Hsource_macro & Hsail_macro & _ & _ & Hretired & Houtcome).
  exists trace. split; [exact Hsource_macro|]. split; [exact Hsail_macro|]. split.
  - exact (Hretired Hrelated Hcycle Hretire).
  - split.
    + intro Hstart_active. exact (Houtcome Hstart_active).
    + split.
      * exact (scalar_board_store_preserves_controls s fetched translated
          Hfetchframe Htranslateframe).
      * pose proof (scalar_fetch_data_preserves_board_devices sys s fetched translated
          Hfetchframe Htranslateframe Hdevices) as Hdev_translated.
        apply scalar_successful_postlude_ticks_board_devices. exact Hdev_translated.
Qed.
