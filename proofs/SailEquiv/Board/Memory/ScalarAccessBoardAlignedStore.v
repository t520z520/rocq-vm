(** * Aligned STORE retirement on the concrete Sail board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement
  PCBridge ClockBridge MacroSchedule HartStateEquiv XRegBridge IrqEquivTimerProfile PmpEquiv
  Sv39EquivPmpScan MemComposition RamChunks StoreBuffer TryStepSuccess
  ScalarAccessUpdateMip ScalarAccessBoardDataPma ScalarAccessBoardScalarSetup
  ScalarAccessTranslatedAlignment ScalarAccessAlignedStoreFrameMacro
  ScalarAccessExecuteStore ScalarAccessBootPma
  DirectTlbInvariant FenceEquiv
  ScalarMstatusModePreservation
  ScalarAccessPointerMask
  ScalarAccessCounterGates ScalarAccessSampledNoIrq IrqEquivSourceMipBridge
  IrqEquivSelect SailBoardInputs IrqEquivUpdateFull SailIrqUpdate BareFetch
  ScalarAccessPaging ScalarAccessSetupPmm.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardPostlude.

Open Scope Z_scope.

(** This wrapper fixes the board profile and device/time inputs. The fetch and
    data translation runs remain explicit; the two pointwise PMA results are
    derived from the exact boot JSON PMA table and the actual board geometry. *)
Theorem scalar_sail_board_aligned_ram_store_macro `{FloatOps}
    ram_size sys step_no exit_wait h s fetched translated rom ram w
    (imm : mword 12) (rs1 rs2 : reg_id) (pa : paddr) raw tlb1 ic1 tlb2
    fetch_bus walk fetch_trace translate_trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let input := sail_board_macro_input ram_size sys step_no exit_wait in
  let irqs := input_hart_irqs input in
  let mtime := input_mtime input in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z w in
  let len := width_bytes w in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let value := scalar_store_payload w (read_xreg h rs2) in
  let body_in := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let h_body := set_sbuf (set_icache (set_tlb h tlb2) ic1) [] in
  let h_ret := retire_to (set_sbuf (set_icache (set_tlb h tlb2) ic1)
    (sbuf_enqueue_bytes_aux pa (bv_to_little_endian (Z.of_nat len) 8
      (bv_unsigned value)))) (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf h_ret [] in
  let final_ram := mem_write_bytes ram pa
    (bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned value)) in
  hart_wait h = false ->
  hart_sbuf h = [] ->
  select_pending_interrupt cs priv irqs mtime = None ->
  R_hart h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  R_sail_board_devices sys s ->
  scalar_mip_software_frame cs s ->
  0 < ram_size <= 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  fetch_instr_using translate_addr_direct cfg h fetch_bus
    (FetchOk 4 raw (Some (I_Store w rs1 rs2 (sext64 imm))) tlb1 ic1) ->
  bus_txns_step bus fetch_bus ram ram ->
  sail_run handle (Sail.fetch tt)
    (sample_retirement_state s_irq, mem)
    (ST.F_Base (encode_store w imm rs1 rs2)) (fetched, mem) fetch_trace ->
  (forall r, r <> sail_tlb_reg ->
    ST.register_lookup r fetched = ST.register_lookup r (sample_retirement_state s_irq)) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff body_in ->
  scalar_pmm_disabled body_in eff ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) ->
  bus_txns_step bus walk ram ram ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (body_in, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt))
    (translated, mem) translate_trace ->
  (forall r, r <> sail_tlb_reg ->
    ST.register_lookup r translated = ST.register_lookup r body_in) ->
  paddr_valid pa = true ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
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
      (tick_clock_state (successful_try_step_state translated)).
Proof.
  intros board cfg input irqs mtime s_irq handle mem bus cs priv eff width len va value body_in
    h_body h_ret h_final final_ram Hwait Hempty Hpending Hhart HMisa Hdevices Hsoftware Hsize Htable
    Hfetch_source Hfetch_bus Hfetch Hfetch_frame Hstatus Hprofile Hpmm Hva Htranslate Hwalk
    Htranslate_run Htranslate_frame Hvalid Hlegal Hdenied Hram Hhtif Hcycle Hretire.
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no exit_wait h s mem
    Hhart HMisa Hdevices Hsoftware)
    as (irq_trace & Hirq & Hhart_irq & Hmip & Hmask).
  assert (Hinitial_active : ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt).
  { exact (R_hart_active h s Hhart Hwait). }
  assert (Hirq_active : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { exact (R_hart_active h s_irq Hhart_irq Hwait). }
  assert (HMisa_irq : @eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq))
      (MachineWord.N_to_word 1 1) = true).
  { unfold s_irq. rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity.
    exact HMisa. }
  assert (Htable_translated :
      ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
        sail_rva20s64_pma_regions).
  { pose proof (ScalarAccessBoardScalarSetup.scalar_board_data_register_frame
      s fetched translated (ST.R_list_PMA_Region ST.pma_regions)
      Hfetch_frame Htranslate_frame ltac:(discriminate)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
      ltac:(vm_compute; reflexivity)) as Hframe.
    rewrite Hframe. exact Htable. }
  destruct (scalar_board_ram_data_permissions ram_size translated pa w true
      Hsize Hram Htable_translated)
    as (Hpma & Hsail_pma & Hnowrap & Hclint & Hsig).
  assert (Hattrs : pma_mem_type pma_ram_attrs = MainMemory) by reflexivity.
  assert (Hphysical_alignment : is_aligned pa w = true).
  { eapply translate_addr_direct_success_preserves_alignment; eassumption. }
  destruct (scalar_aligned_ram_store_macro_from_frames board cfg translate_addr_direct irqs mtime h
    s s_irq fetched translated rom ram step_no exit_wait w imm rs1 rs2 pa pma_ram_attrs raw
    tlb1 ic1 tlb2 fetch_bus walk irq_trace fetch_trace translate_trace
    Hwait Hempty Hpending Hfetch_source Hfetch_bus Hirq Hinitial_active Hirq_active Hmip Hmask
    Hfetch Hhart_irq Hfetch_frame Hstatus Hprofile HMisa_irq Hpmm Hva Hphysical_alignment
    Htranslate Hwalk Htranslate_run Htranslate_frame Hsail_pma Hpma Hattrs Hlegal Hdenied
    Hram Hnowrap Hhtif Hclint Hsig Hcycle Hretire)
    as (trace & Hsource & Hsail & Hrelated & Houtcome).
  exists trace. split; [exact Hsource|]. split; [exact Hsail|].
  split; [exact Hrelated|]. split; [exact Houtcome|].
  apply scalar_successful_postlude_ticks_board_devices.
  eapply scalar_fetch_data_preserves_board_devices; eassumption.
Qed.
