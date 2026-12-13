(** * Retirement of a single-fragment misaligned RAM load under exact board PMA *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv RamChunks XRegBridge IrqEquivTimerProfile PmpEquiv Sv39EquivPmpScan MemComposition
  ScalarAccessPointerMask ScalarAccessPaging ScalarMstatusModePreservation
  ScalarAccessBoardScalarSetup ScalarAccessBootPma ScalarAccessAlignedLoadFrameMacro
  ScalarAccessUpdateMip SailBoardInputs IrqEquivUpdateFull MacroSchedule FenceEquiv
  ScalarAccessAlignedLoadMacro ScalarAccessCounterGates ScalarAccessSampledNoIrq
  ScalarAccessReadRam ScalarAccessBoardExactPma ScalarAccessBoardExactPmaMisalignedRamLoad
  ScalarAccessBoardControls MisaPreservation.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardPostlude TryStepSuccess.
From RocqVMProofs.SailEquiv Require SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_single_fragment_misaligned_load_macro `{FloatOps} ram_size sys h
    s fetched translated step_no exit_wait w (signed : bool)
    (imm : mword 12) (rs rd : reg_id) (pa : paddr) raw tlb1 ic1 tlb2
    fetch_bus walk fetch_trace translate_trace (data_route : list BusTxn -> Prop) :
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
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let bytes := mem_read_bytes ram pa len in
  let h_read := set_icache (set_tlb h tlb2) ic1 in
  let value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
  let h_write := write_xreg h_read rd value in
  let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
  let initial_body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let final_body := sail_xwrite translated rd value in
  (w = W8 -> signed = true) ->
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_sail_board_devices sys s ->
  scalar_mip_software_frame cs s ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  hart_wait h = false ->
  hart_sbuf h = [] ->
  select_pending_interrupt cs priv irqs mtime = None ->
  fetch_instr_using translate cfg h fetch_bus
    (FetchOk 4 raw (Some (I_Load w signed rd rs (sext64 imm))) tlb1 ic1) ->
  bus_txns_step bus fetch_bus ram ram ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state s_irq, mem)
    (ST.F_Base (encode_load w signed imm rs rd)) (fetched, mem) fetch_trace ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state s_irq)) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff initial_body ->
  scalar_pmm_disabled initial_body eff ->
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)] ->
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
  (forall txns, load_scalar_using translate cfg cs priv [] tlb1 va w txns
    (LoadOk bytes tlb2) -> data_route txns) ->
  exists reads final trace,
    load_scalar_using translate cfg cs priv [] tlb1 va w
      (walk ++ reads) (LoadOk bytes tlb2) /\
    bus_txns_step bus (walk ++ reads) ram ram /\
    data_route (walk ++ reads) /\
    hart_labeled_macro_step translate cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_bus ++ (walk ++ reads))) h_final ram /\
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace HRetired /\
    R_hart h_final final /\
    final = tick_clock_state (successful_try_step_state final_body) /\
    scalar_board_controls_preserved s final /\
    R_sail_board_devices
      (BuildSysState (<[0%nat := h_final]> (sys_harts sys)) rom ram (clint_tick (sys_clint sys))
        (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))
      final.
Proof.
  intros bcfg cfg translate input irqs mtime rom ram s_irq handle mem bus cs priv attrs eff width len
    va bytes h_read value h_write h_final initial_body final_body Hwidth Hsize Hrel Hdev Hsoftware
    Htable Hhtif HS Hwait Hempty Hpending Hsrc_fetch Hfetch_bus Hfetch Hfetch_frame Hstatus Hprofile
    Hpmm Hmisaligned Hranges Hsrc_translate Hwalk Htranslate Htranslate_frame Hlegal Hallow Hrange
    Hcycle_irq Hretire_irq Hdata_route.
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no exit_wait h s mem
    Hrel HS Hdev Hsoftware) as (irq_trace & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq))
    (MachineWord.N_to_word 1 1) = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none bcfg h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hpending) as (interrupt_trace & Hinterrupt).
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) false (sample_retirement_state s_irq, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (scalar_fetch_data_hart_frame h s_irq fetched translated tlb2 ic1
    Hirq_rel Hfetch_frame Htranslate_frame) as (Hbody & Hlanding & Htranslated & Hnext & Hframe).
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa initial_body))
    (MachineWord.N_to_word 1 1) = true).
  { unfold initial_body, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    rewrite Hfetch_frame by discriminate. now rewrite sample_retirement_lookup_other by reflexivity. }
  pose proof (R_hart_active h s Hrel Hwait) as Hactive.
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hactive_irq.
  destruct (scalar_counter_gates_after_load_write cs s_irq translated rd value
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcycle_irq Hretire_irq Hframe) as (Hcycle & Hretire).
  assert (Hcsr : hart_csr h_write = cs).
  { unfold h_write. rewrite MisaPreservation.write_xreg_preserves_csr. reflexivity. }
  rewrite <- Hcsr in Hcycle, Hretire.
  assert (Htable' : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size).
  { rewrite (scalar_board_data_register_frame s fetched translated)
      by (try eassumption; reflexivity || discriminate).
    exact Htable. }
  assert (Hhtif' : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None).
  { rewrite (scalar_board_data_register_frame s fetched translated)
      by (try eassumption; reflexivity || discriminate).
    exact Hhtif. }
  pose proof (R_hart_pmp h_read translated Htranslated) as Hpmp.
  set (route := fun txns =>
    (exists reads, txns = walk ++ reads) /\
    load_scalar_using translate cfg cs priv [] tlb1 va w txns (LoadOk bytes tlb2) /\
    bus_txns_step bus txns ram ram /\
    data_route txns).
  assert (Hdata : forall ai tp, ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
    sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
      (initial_body, mem) (translation_active cs eff) (initial_body, mem) tp ->
    exists txns tread,
      route txns /\
      load_scalar_using translate cfg cs priv [] tlb1 va w txns (LoadOk bytes tlb2) /\
      bus_txns_step bus txns ram ram /\
      sail_run handle
        (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
        (initial_body, mem) (Values.Ok (scalar_ram_read_payload ram pa len))
        (translated, mem) tread).
  { intros ai tp Hprivilege Hpaging.
    destruct (scalar_exact_board_single_fragment_misaligned_ram_load ram_size cs priv tlb1 tlb2
      initial_body translated rom ram va pa w ai walk tp translate_trace
      Hsize Hmisaligned Hranges Hprivilege Hpaging Hsrc_translate Hwalk Htranslate Htable' Hhtif'
      Hpmp Hlegal Hallow Hrange) as (reads & tread & _ & Hload & Hbus & Hread).
    exists (walk ++ reads), tread. split.
    - unfold route. split; [now exists reads|].
      exact (conj Hload (conj Hbus (Hdata_route _ Hload))).
    - exact (conj Hload (conj Hbus Hread)). }
  destruct (scalar_ram_load_macro_from_data bcfg cfg translate irqs mtime h s s_irq fetched translated
    rom ram step_no exit_wait w signed imm rs rd pa false raw tlb1 ic1 tlb2 fetch_bus irq_trace
    interrupt_trace [] fetch_trace route
    Hwidth Hwait Hempty Hpending Hsrc_fetch Hfetch_bus Hirq Hactive Hactive_irq Hinterrupt Hreenter
    Hfetch Hbody Hlanding Hstatus Hprofile HS_body Hpmm Htranslated Hnext Hdata Hcycle Hretire)
    as (data_bus & final & trace & Hroute & Hsource & Hsail & Houtcome & Hrelated & Hendpoint).
  unfold route in Hroute.
  destruct Hroute as ((reads & Hprefix) & Hload & Hbus & Hsuccess). subst data_bus.
  exists reads, final, trace.
  split; [exact Hload|]. split; [exact Hbus|]. split; [exact Hsuccess|].
  split; [exact Hsource|]. split; [exact Hsail|]. split; [exact Houtcome|].
  split; [exact Hrelated|]. split; [exact Hendpoint|]. split.
  - rewrite Hendpoint.
    exact (scalar_board_load_preserves_controls s fetched translated rd value Hfetch_frame Htranslate_frame).
  - rewrite Hendpoint. apply scalar_successful_postlude_ticks_board_devices.
    apply scalar_ram_load_wb_preserves_board_devices.
    eapply scalar_fetch_data_preserves_board_devices; eassumption.
Qed.
