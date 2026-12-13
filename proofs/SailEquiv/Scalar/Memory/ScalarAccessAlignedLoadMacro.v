(** * Paired aligned RAM LOAD with generated address setup and data access *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv XRegBridge IrqEquivTimerProfile PmpEquiv Sv39EquivPmpScan MemComposition RamChunks
  ScalarAccessLoadMacro ScalarAccessLoadState ScalarAccessPointerMask ScalarAccessSetupPmm
  ScalarAccessAlignedVirtualLoad ScalarAccessPaging ScalarMstatusModePreservation
  ScalarAccessReadRam ScalarAccessSailPma TryStepSuccess.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessDataPmaAccess.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_ram_load_macro_from_data `{FloatOps} bcfg cfg translate irqs mtime h
    s s_irq fetched translated rom ram step_no exit_wait w (signed : bool)
    (imm : mword 12) (rs rd : reg_id) (pa : paddr) reentrant raw tlb1 ic1 tlb2
    fetch_bus irq_trace interrupt_trace reenter_trace fetch_trace (data_route : list BusTxn -> Prop) :
  let handle := sail_scalar_physical_effects bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg) in
  let cs := hart_csr h in
  let priv := hart_priv h in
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
  hart_wait h = false ->
  hart_sbuf h = [] ->
  select_pending_interrupt cs priv irqs mtime = None ->
  fetch_instr_using translate cfg h fetch_bus
    (FetchOk 4 raw (Some (I_Load w signed rd rs (sext64 imm))) tlb1 ic1) ->
  bus_txns_step bus fetch_bus ram ram ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) irq_trace ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) None (sample_retirement_state s_irq, mem) interrupt_trace ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) reentrant (sample_retirement_state s_irq, mem) reenter_trace ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state s_irq, mem)
    (ST.F_Base (encode_load w signed imm rs rd)) (fetched, mem) fetch_trace ->
  R_hart h initial_body ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff initial_body ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa initial_body))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled initial_body eff ->
  R_hart h_read translated ->
  sail_nextpc translated = bv_add_Z (hart_pc h) 4 ->
  (forall ai tp, ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
    sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
      (initial_body, mem) (translation_active cs eff) (initial_body, mem) tp ->
    exists data_bus tread,
      data_route data_bus /\
      load_scalar_using translate cfg cs priv [] tlb1 va w data_bus (LoadOk bytes tlb2) /\
      bus_txns_step bus data_bus ram ram /\
      sail_run handle
        (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
        (initial_body, mem) (Values.Ok (scalar_ram_read_payload ram pa len))
        (translated, mem) tread) ->
  clock_gate final_body (ST.register_lookup sail_priv_reg final_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h_write)) 0) ->
  ST.register_lookup sail_minstret_increment_reg final_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h_write)) 2) ->
  exists data_bus final trace,
    data_route data_bus /\
    hart_labeled_macro_step translate cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_bus ++ data_bus)) h_final ram /\
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace HRetired /\
    R_hart h_final final /\
    final = tick_clock_state (successful_try_step_state final_body).
Proof.
  intros handle mem bus cs priv eff width len va bytes h_read value h_write h_final initial_body
    final_body Hwidth Hwait Hempty Hpending Hsrc_fetch Hfetch_bus Hirq Hinitial Hactive
    Hinterrupt Hreenter Hfetch Hbody Hlanding Hstatus Hprofile HS Hpmm Hrelated Hpc Hdata
    Hclock Hretire.
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (sail_scalar_access_setup_from_pmm_profile bcfg h initial_body mem false w rs imm
    Hbody Hstatus Hprofile HS Hpmm) as (ti & ta & tp & Hinfo & Haddress & Hpaging).
  destruct (Hdata ai tp eq_refl Hpaging) as (data_bus & tread & Hroute & Hload & Hdata_bus & Hvirtual).
  assert (Hsrc_load : load_scalar_using translate cfg cs priv (hart_sbuf h) tlb1 va w
      data_bus (LoadOk bytes tlb2)).
  { now rewrite Hempty. }
  assert (Hbus : bus_txns_step bus (fetch_bus ++ data_bus) ram ram).
  { eapply bus_txns_step_append; eassumption. }
  assert (Hbytes : length bytes = width_bytes w) by apply length_mem_read_bytes.
  pose proof (R_hart_write_xreg h_read translated rd value Hrelated) as Hwrite_rel.
  assert (Hafter : ST.register_lookup SailPostlude.sail_hart_state_reg final_body = ST.HART_ACTIVE tt).
  { eapply (R_hart_active h_write final_body Hwrite_rel).
    unfold h_write, h_read, write_xreg. destruct (decidable.bool_decide (bv_unsigned rd = 0)); exact Hwait. }
  pose proof (R_hart_no_trigger_index h_write final_body Hwrite_rel) as Htrigger.
  destruct (scalar_load_macro_from_virtual bcfg cfg translate irqs mtime h s s_irq fetched
    initial_body translated rom ram step_no exit_wait w signed imm rs rd ai reentrant raw tlb1 ic1 tlb2
    bytes fetch_bus data_bus irq_trace interrupt_trace reenter_trace fetch_trace ti ta tread
    Hwidth Hbytes Hwait Hpending Hempty Hsrc_fetch Hsrc_load Hbus Hirq Hactive Hinterrupt Hreenter
    Hfetch Hlanding Hinfo Haddress Hvirtual (R_hart_xregs _ _ Hrelated) Hpc Hafter Htrigger)
    as (trace & Hsource & Hsail & _ & _ & Hfinal & Houtcome).
  exists data_bus, (tick_clock_state (successful_try_step_state final_body)), trace.
  split; [exact Hroute|].
  split; [exact Hsource|split; [exact Hsail|split]].
  - now apply Houtcome.
  - split; [now apply Hfinal|reflexivity].
Qed.

Theorem scalar_aligned_ram_load_macro `{FloatOps} bcfg cfg translate irqs mtime h
    s s_irq fetched translated rom ram step_no exit_wait w (signed : bool)
    (imm : mword 12) (rs rd : reg_id) (pa : paddr) attrs reentrant raw tlb1 ic1 tlb2
    fetch_bus walk irq_trace interrupt_trace reenter_trace fetch_trace translate_trace :
  let handle := sail_scalar_physical_effects bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg) in
  let cs := hart_csr h in
  let priv := hart_priv h in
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
  let data_bus := walk ++ [ram_read_txn ram RData (pa, w)] in
  (w = W8 -> signed = true) ->
  hart_wait h = false ->
  hart_sbuf h = [] ->
  select_pending_interrupt cs priv irqs mtime = None ->
  fetch_instr_using translate cfg h fetch_bus
    (FetchOk 4 raw (Some (I_Load w signed rd rs (sext64 imm))) tlb1 ic1) ->
  bus_txns_step bus fetch_bus ram ram ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) irq_trace ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) None (sample_retirement_state s_irq, mem) interrupt_trace ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) reentrant (sample_retirement_state s_irq, mem) reenter_trace ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state s_irq, mem)
    (ST.F_Base (encode_load w signed imm rs rd)) (fetched, mem) fetch_trace ->
  R_hart h initial_body ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff initial_body ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa initial_body))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled initial_body eff ->
  is_aligned va w = true ->
  is_aligned pa w = true ->
  translate cfg cs tlb1 priv AccLoad va walk (TransOk pa tlb2) ->
  bus_txns_step bus walk ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (initial_body, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) translate_trace ->
  R_hart h_read translated ->
  sail_nextpc translated = bv_add_Z (hart_pc h) 4 ->
  scalar_data_pma_allows translated false pa width ->
  pma_check_range cfg pa width AccLoad false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len attrs) = None ->
  sail_physical_byte_range (vb_ram_base bcfg) (vb_ram_size bcfg) pa len = true ->
  bv_unsigned pa + width < bv_modulus 64 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa ->
  clock_gate final_body (ST.register_lookup sail_priv_reg final_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h_write)) 0) ->
  ST.register_lookup sail_minstret_increment_reg final_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h_write)) 2) ->
  exists final trace,
    hart_labeled_macro_step translate cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_bus ++ data_bus)) h_final ram /\
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace HRetired /\
    R_hart h_final final /\
    final = tick_clock_state (successful_try_step_state final_body).
Proof.
  intros handle mem bus cs priv eff width len va bytes h_read value h_write h_final initial_body
    final_body data_bus Hwidth Hwait Hempty Hpending Hsrc_fetch Hfetch_bus Hirq Hinitial Hactive
    Hinterrupt Hreenter Hfetch Hbody Hlanding Hstatus Hprofile HS Hpmm Hva Hpa Hsrc_translate
    Hwalk Htranslate Hrelated Hpc Hsail_pma Hpma Hram Hlegal Hallowed Hrange Hnowrap
    Hhtif Hclint Hsig Hclock Hretire.
  assert (Hdata : forall ai tp, ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
    sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
      (initial_body, mem) (translation_active cs eff) (initial_body, mem) tp ->
    exists txns tread,
      txns = data_bus /\
      load_scalar_using translate cfg cs priv [] tlb1 va w txns (LoadOk bytes tlb2) /\
      bus_txns_step bus txns ram ram /\
      sail_run handle
        (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
        (initial_body, mem) (Values.Ok (scalar_ram_read_payload ram pa len))
        (translated, mem) tread).
  { intros ai tp Hprivilege Hpaging.
    pose proof (R_hart_pmp h_read translated Hrelated) as Hpmp.
    destruct (scalar_aligned_virtual_ram_load_agrees bcfg cfg translate cs priv tlb1 tlb2
      initial_body translated rom ram va pa w ai attrs walk tp translate_trace Hva Hpa Hprivilege Hpaging
      Hsrc_translate Hwalk Htranslate Hsail_pma Hpma Hram Hpmp Hlegal Hallowed Hrange Hnowrap
      Hhtif Hclint Hsig) as (tread & Hload & Hbus & Hvirtual).
    exists data_bus, tread. exact (conj eq_refl (conj Hload (conj Hbus Hvirtual))). }
  destruct (scalar_ram_load_macro_from_data bcfg cfg translate irqs mtime h s s_irq fetched translated
    rom ram step_no exit_wait w signed imm rs rd pa reentrant raw tlb1 ic1 tlb2 fetch_bus irq_trace
    interrupt_trace reenter_trace fetch_trace (fun txns => txns = data_bus)
    Hwidth Hwait Hempty Hpending Hsrc_fetch Hfetch_bus Hirq Hinitial Hactive Hinterrupt Hreenter
    Hfetch Hbody Hlanding Hstatus Hprofile HS Hpmm Hrelated Hpc Hdata Hclock Hretire)
    as (txns & final & trace & -> & Hresult).
  now exists final, trace.
Qed.
