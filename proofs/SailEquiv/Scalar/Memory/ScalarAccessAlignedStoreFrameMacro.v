(** * Aligned RAM STORE from translations that frame non-TLB registers *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv XRegBridge IrqEquivTimerProfile PmpEquiv Sv39EquivPmpScan MemComposition
  RamChunks StoreBuffer TryStepSuccess ScalarAccessStoreMacro ScalarAccessExecuteStore
  ScalarAccessPointerMask ScalarAccessSetupPmm ScalarAccessAlignedVirtualStore
  ScalarAccessPaging ScalarMstatusModePreservation ScalarAccessSailPma.
From SailStdpp Require Import MachineWord.
From RocqVMProofs.SailEquiv Require Import FenceEquiv ScalarAccessCounterGates
  ScalarAccessAlignedLoadFrameMacro ScalarAccessAlignedStoreMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSampledNoIrq IrqEquivSourceMipBridge IrqEquivSelect.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessDataPmaAccess.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_aligned_ram_store_macro_from_frames `{FloatOps} bcfg cfg translate irqs mtime h
    s s_irq fetched translated rom ram step_no exit_wait w
    (imm : mword 12) (rs1 rs2 : reg_id) (pa : paddr) attrs raw tlb1 ic1 tlb2
    fetch_bus walk irq_trace fetch_trace translate_trace :
  let handle := sail_scalar_physical_effects bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg) in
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
    (sbuf_enqueue_bytes_aux pa (bv_to_little_endian (Z.of_nat len) 8
      (bv_unsigned value)))) (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf h_ret [] in
  let final_ram := mem_write_bytes ram pa
    (bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned value)) in
  hart_wait h = false ->
  hart_sbuf h = [] ->
  select_pending_interrupt cs priv irqs mtime = None ->
  fetch_instr_using translate cfg h fetch_bus
    (FetchOk 4 raw (Some (I_Store w rs1 rs2 (sext64 imm))) tlb1 ic1) ->
  bus_txns_step bus fetch_bus ram ram ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) irq_trace ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  source_sail_mip_boundary cs irqs mtime s_irq ->
  six_irq_mask (sail_mip_raw s_irq) ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state s_irq, mem)
    (ST.F_Base (encode_store w imm rs1 rs2)) (fetched, mem) fetch_trace ->
  R_hart h s_irq ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state s_irq)) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff body_in ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled body_in eff ->
  is_aligned va w = true ->
  is_aligned pa w = true ->
  translate cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) ->
  bus_txns_step bus walk ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (body_in, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem)
    translate_trace ->
  (forall r, r <> sail_tlb_reg ->
    ST.register_lookup r translated = ST.register_lookup r body_in) ->
  scalar_data_pma_allows translated true pa width ->
  pma_check_range cfg pa width AccStore false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len attrs) = None ->
  sail_physical_byte_range (vb_ram_base bcfg) (vb_ram_size bcfg) pa len = true ->
  bv_unsigned pa + width < bv_modulus 64 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa ->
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
     sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace HRetired).
Proof.
  intros handle mem bus cs priv eff width len va source bytes value body_in h_body h_ret
    h_final final_ram Hwait Hempty Hpending Hsrc_fetch Hfetch_bus Hirq Hinitial Hactive
    Hmip Hmask Hfetch Hirq_rel Hfetch_frame Hstatus Hprofile HS_irq Hpmm Hva Hpa Hsrc_translate
    Hwalk Htranslate Htranslate_frame Hsail_pma Hpma Hram Hlegal Hallowed Hrange Hnowrap
    Hhtif Hclint Hsig Hcy Hir.
  destruct (scalar_fetch_data_hart_frame h s_irq fetched translated tlb2 ic1
    Hirq_rel Hfetch_frame Htranslate_frame) as (Hbody & Hlanding & Htranslated & Hnext & Hframe).
  assert (Hrelated : R_hart h_body translated).
  { unfold h_body. rewrite <- Hempty.
    replace (set_sbuf (set_icache (set_tlb h tlb2) ic1) (hart_sbuf h)) with
      (set_icache (set_tlb h tlb2) ic1) by reflexivity.
    exact Htranslated. }
  assert (Hxout : R_xregs h translated) by exact (R_hart_xregs _ _ Hrelated).
  destruct (scalar_counter_gates_after_fetch_data cs s_irq translated
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcy Hir Hframe) as [Hcycle Hretire].
  destruct (scalar_sampled_dispatch_none bcfg h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hpending) as [interrupt_trace Hinterrupt].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body_in))
      (MachineWord.N_to_word 1 1) = true).
  { unfold body_in, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    rewrite Hfetch_frame by discriminate. now rewrite sample_retirement_lookup_other by reflexivity. }
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) false (sample_retirement_state s_irq, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  exact (scalar_aligned_ram_store_macro bcfg cfg translate irqs mtime h s s_irq fetched translated
    rom ram step_no exit_wait w imm rs1 rs2 pa attrs false raw tlb1 ic1 tlb2 fetch_bus walk
    irq_trace interrupt_trace [] fetch_trace translate_trace Hwait Hempty Hpending
    Hsrc_fetch Hfetch_bus Hirq Hinitial Hactive Hinterrupt Hreenter Hfetch Hbody Hlanding Hstatus Hprofile
    HS Hpmm Hva Hpa Hsrc_translate Hwalk Htranslate Hrelated Hnext Hsail_pma Hpma Hram Hlegal
    Hallowed Hrange Hnowrap Hhtif Hclint Hsig (R_hart_xregs _ _ Hrelated) Hxout Hcycle Hretire).
Qed.
