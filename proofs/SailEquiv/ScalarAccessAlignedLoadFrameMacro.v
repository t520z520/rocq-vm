(** * Aligned RAM LOAD from translations that frame non-TLB registers *)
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
  ScalarAccessReadRam ScalarAccessSailPma TryStepSuccess ScalarAccessGeometry
  ScalarAccessAlignedLoadMacro ScalarAccessCounterGates PrivEquiv_MretSretMacro FenceEquiv MisaPreservation.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSampledNoIrq IrqEquivSourceMipBridge IrqEquivSelect.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessDataPmaAccess.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_fetch_data_hart_frame h s_irq fetched translated tlb ic :
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let h_read := set_icache (set_tlb h tlb) ic in
  R_hart h s_irq ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state s_irq)) ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body) ->
  R_hart h body /\
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") /\
  R_hart h_read translated /\
  sail_nextpc translated = bv_add_Z (hart_pc h) 4 /\
  scalar_fetch_data_reg_frame (sample_retirement_state s_irq) translated.
Proof.
  intros initial_body h_read Hirq_rel Hfetch_frame Htranslate_frame.
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  pose proof (R_hart_frame_tlb _ _ _ Hsample Hfetch_frame) as Hfetched.
  pose proof (R_hart_no_landing_pad _ _ Hfetched) as Hlanding.
  assert (Hbody : R_hart h initial_body) by now apply R_hart_put_sail_nextpc.
  assert (Hread_cache : R_hart h_read initial_body).
  { destruct Hbody as [Hpc Hx Hp Hmc Hsc Hextra Hcnt Hci Hf Hfcsr Hpmp Hactive' Hb].
    destruct Hb. constructor; try assumption. constructor; assumption. }
  pose proof (R_hart_frame_tlb _ _ _ Hread_cache Htranslate_frame) as Htranslated.
  assert (Hnext : sail_nextpc translated = bv_add_Z (hart_pc h) 4).
  { unfold sail_nextpc. rewrite Htranslate_frame by discriminate. fold (sail_nextpc initial_body).
    unfold initial_body. rewrite sail_nextpc_put_nextpc, sail_scalar_address_offset.
    now rewrite (R_hart_pc _ _ Hfetched). }
  assert (Hframe : scalar_fetch_data_reg_frame (sample_retirement_state s_irq) translated).
  { eapply scalar_fetch_data_reg_frame_trans with (s' := fetched).
    - intros r Htlb _. exact (Hfetch_frame r Htlb).
    - eapply scalar_fetch_data_reg_frame_trans with (s' := initial_body).
      + apply scalar_fetch_data_reg_frame_nextpc.
      + intros r Htlb _. exact (Htranslate_frame r Htlb). }
  repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

Theorem scalar_aligned_ram_load_macro_from_frames `{FloatOps} bcfg cfg translate irqs mtime h
    s s_irq fetched translated rom ram step_no exit_wait w (signed : bool)
    (imm : mword 12) (rs rd : reg_id) (pa : paddr) attrs raw tlb1 ic1 tlb2
    fetch_bus walk irq_trace fetch_trace translate_trace :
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
  source_sail_mip_boundary cs irqs mtime s_irq ->
  six_irq_mask (sail_mip_raw s_irq) ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state s_irq, mem)
    (ST.F_Base (encode_load w signed imm rs rd)) (fetched, mem) fetch_trace ->
  R_hart h s_irq ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state s_irq)) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff initial_body ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled initial_body eff ->
  is_aligned va w = true ->
  is_aligned pa w = true ->
  translate cfg cs tlb1 priv AccLoad va walk (TransOk pa tlb2) ->
  bus_txns_step bus walk ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (initial_body, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) translate_trace ->
  (forall r, r <> sail_tlb_reg ->
    ST.register_lookup r translated = ST.register_lookup r initial_body) ->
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
    final = tick_clock_state (successful_try_step_state final_body).
Proof.
  intros handle mem bus cs priv eff width len va bytes h_read value h_write h_final initial_body
    final_body data_bus Hwidth Hwait Hempty Hpending Hsrc_fetch Hfetch_bus Hirq Hinitial Hactive
    Hmip Hmask Hfetch Hirq_rel Hfetch_frame Hstatus Hprofile HS_irq Hpmm Hva Hpa Hsrc_translate
    Hwalk Htranslate Htranslate_frame Hsail_pma Hpma Hram Hlegal Hallowed Hrange Hnowrap
    Hhtif Hclint Hsig Hcy Hir.
  destruct (scalar_fetch_data_hart_frame h s_irq fetched translated tlb2 ic1
    Hirq_rel Hfetch_frame Htranslate_frame) as (Hbody & Hlanding & Htranslated & Hnext & Hframe).
  destruct (scalar_counter_gates_after_load_write cs s_irq translated rd value
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcy Hir Hframe) as [Hcycle Hretire].
  assert (Hcsr : hart_csr h_write = cs).
  { unfold h_write. rewrite MisaPreservation.write_xreg_preserves_csr. reflexivity. }
  rewrite <- Hcsr in Hcycle, Hretire.
  destruct (scalar_sampled_dispatch_none bcfg h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hpending) as [interrupt_trace Hinterrupt].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa initial_body))
      (MachineWord.N_to_word 1 1) = true).
  { unfold initial_body, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    rewrite Hfetch_frame by discriminate. now rewrite sample_retirement_lookup_other by reflexivity. }
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) false (sample_retirement_state s_irq, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  exact (scalar_aligned_ram_load_macro bcfg cfg translate irqs mtime h s s_irq fetched translated
    rom ram step_no exit_wait w signed imm rs rd pa attrs false raw tlb1 ic1 tlb2 fetch_bus walk
    irq_trace interrupt_trace [] fetch_trace translate_trace Hwidth Hwait Hempty Hpending
    Hsrc_fetch Hfetch_bus Hirq Hinitial Hactive Hinterrupt Hreenter Hfetch Hbody Hlanding Hstatus Hprofile
    HS Hpmm Hva Hpa Hsrc_translate Hwalk Htranslate Htranslated Hnext Hsail_pma Hpma Hram Hlegal
    Hallowed Hrange Hnowrap Hhtif Hclint Hsig Hcycle Hretire).
Qed.
