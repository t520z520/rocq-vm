(** * Paired STORE instruction traps from an actual Sv39 walk fault *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv IrqEquivTimerProfile PmpEquiv MemComposition RamChunks
  Sv39EquivTranslateFault Sv39EquivWalkBody ScalarAccessActiveStore ScalarAccessStoreTrapMacro
  ScalarAccessPointerMask ScalarAccessSetupPmm ScalarAccessPaging ScalarMstatusModePreservation
  ScalarAccessSv39PageFault ScalarAccessTrapHandler ScalarAccessRoutedTrapMacro
  ScalarAccessExecuteStore StoreBuffer IrqEquivActive.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sv39_store_walk_trap_macro `{FloatOps} bcfg cfg irqs mtime h
    s s_irq fetched rom ram step_no exit_wait w
    (imm : mword 12) (rs rs2 : reg_id) reentrant raw tlb1 ic1 fault
    fetch_bus walk irq_trace interrupt_trace reenter_trace fetch_trace :
  let handle := sail_scalar_physical_effects bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let bus := ram_bus_step base size in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let page := scalar_sv39_is_page_fault fault in
  let exc := sv39_walk_exception AccStore fault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let htrap := apply_trap h_read false code va in
  let initial_body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  hart_wait h = false ->
  hart_sbuf h = [] ->
  select_pending_interrupt cs priv irqs mtime = None ->
  fetch_instr_using translate_addr cfg h fetch_bus
    (FetchOk 4 raw (Some (I_Store w rs rs2 (sext64 imm))) tlb1 ic1) ->
  bus_txns_step bus fetch_bus ram ram ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) irq_trace ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) None (sample_retirement_state s_irq, mem) interrupt_trace ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) reentrant (sample_retirement_state s_irq, mem) reenter_trace ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state s_irq, mem)
    (ST.F_Base (encode_store w imm rs rs2)) (fetched, mem) fetch_trace ->
  R_hart h_read initial_body ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa initial_body))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled initial_body eff ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  (is_aligned va w = true \/ cfg_sail_scalar_access cfg = true) ->
  scalar_virtual_ranges true va w = [(va, width_bytes w)] ->
  scalar_sv39_fault_registers cs eff va initial_body ->
  sv39_translate_fault_reads cfg cs eff AccStore base size va initial_body ram
    (ST.Store ST.Data) (pmp_sail_priv eff) table walk fault ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    hart_labeled_macro_step translate_addr cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) htrap ram /\
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace (HTrap false code va) /\
    sail_pc final = hart_pc htrap /\
    ST.register_lookup sail_minstret_reg final = ST.register_lookup sail_minstret_reg initial_body /\
    R_privilege htrap final /\
    ST.register_lookup (ST.R_bitvector_64 ST.mstatus) final = csr_mstatus (hart_csr htrap) /\
    ((if delegated then
        Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) initial_body)
          ST.Supervisor = ('b"0")
      else Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) initial_body)
          ST.Machine = ('b"0")) ->
      R_hart htrap final).
Proof.
  intros handle mem base size bus cs priv eff va h_read page exc code delegated vec htrap initial_body table
    Hwait Hempty Hpending Hsrc_fetch Hfetch_bus Hirq Hactive Hinterrupt Hreenter Hfetch
    Hrelated Hlanding Hstatus HS Hpmm Hvm Hcanonical Hpolicy Hranges Hregs Hwalk HEPC Hsd Hmachine Hvec.
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  pose proof (scalar_sv39_fault_paging _ _ _ _ Hregs) as Hprofile.
  destruct (sail_scalar_access_setup_from_pmm_profile bcfg h_read initial_body mem true w rs imm
    Hrelated Hstatus Hprofile HS Hpmm) as (ti & ta & tp & Hinfo & Haddress & _).
  destruct (scalar_sv39_virtual_store_walk_fault_agrees bcfg cfg cs priv (hart_sbuf h) tlb1
    initial_body rom ram va w (scalar_store_payload w (read_xreg h rs2)) ai
    (word_to_le_bytes w (read_xreg h rs2)) walk fault eq_refl Hvm Hcanonical Hpolicy Hranges Hregs Hwalk)
    as (ctx & t_walk & tread & Hstore & _ & _ & Hbus_walk & Houtcome & _ & _ & _ & Hctx & Hvirtual).
  assert (Hbus : bus_txns_step bus (fetch_bus ++ walk) ram ram).
  { eapply bus_txns_step_append; eassumption. }
  assert (Hdrain : bus_txns_step bus
    (map drain_txn (hart_sbuf (apply_trap (set_sbuf h_read (hart_sbuf h)) false code va))) ram ram).
  { rewrite hart_sbuf_apply_trap. change (bus_txns_step bus (map drain_txn (hart_sbuf h)) ram ram).
    rewrite Hempty. constructor. }
  pose proof (scalar_source_store_fault_macro cfg translate_addr irqs mtime h ram ram ram bus w imm
    rs rs2 raw tlb1 ic1 tlb1 fetch_bus walk exc va (hart_sbuf h)
    Hempty Hwait Hpending Hsrc_fetch Hstore Hbus Hdrain) as Hsource.
  cbv zeta in Hsource.
  change (hart_labeled_macro_step translate_addr cfg irqs mtime bus h ram
    (mkHartMacroObservation (HTrap false code va)
      ((fetch_bus ++ walk) ++ map drain_txn (hart_sbuf htrap))) (set_sbuf htrap []) ram) in Hsource.
  assert (Htrap_empty : hart_sbuf htrap = []) by (unfold htrap; rewrite hart_sbuf_apply_trap; exact Hempty).
  rewrite Htrap_empty, app_nil_r in Hsource.
  rewrite set_sbuf_nil_of_empty in Hsource by exact Htrap_empty.
  set (s0 := sample_retirement_state s_irq).
  set (sp := sail_privilege_of (hart_priv h_read)).
  assert (Hcurrent : ST.register_lookup sail_priv_reg initial_body = sp)
    by exact (R_hart_privilege _ _ Hrelated).
  rewrite Hcurrent, Hctx in Hvirtual.
  destruct (sail_run_hart_active_scalar_store_trap_from_virtual bcfg h_read s0 mem fetched mem
    initial_body initial_body mem step_no w imm rs rs2 reentrant ai (ST.Virtaddr va)
    sp (scalar_fault_context false page va (Sail.zeros' 5)) (sail_pc initial_body)
    interrupt_trace reenter_trace fetch_trace ti ta tread Hinterrupt Hreenter Hfetch Hlanding
    (R_hart_xregs _ _ Hrelated) Hinfo Haddress Hvirtual)
    as (reported & tbody & Hbody & _ & Hoffset).
  set (offset := vector_truncate (@sub_vec 64 va va) 5).
  assert (Hreported : reported = scalar_fault_context false page va offset).
  { injection Hoffset as Hctx'. exact Hctx'. }
  rewrite Hreported in Hbody.
  assert (Hcode : code = scalar_fault_code false page).
  { apply (ScalarAccessSv39PageFault.scalar_sv39_walk_exception_code false fault). }
  unfold htrap in Hsource. rewrite Hcode in Hsource.
  unfold vec, delegated in Hvec. unfold delegated in Hmachine.
  rewrite Hcode in Hvec, Hmachine.
  unfold htrap, delegated. rewrite Hcode.
  destruct (scalar_routed_trap_macro_agrees false bcfg step_no exit_wait h_read s mem s_irq mem
    initial_body mem page va offset _ irq_trace tbody Hrelated Hwait HS HEPC Hsd Hmachine Hvec
    Hirq Hactive Hbody) as (final & trace & Hmacro & Hlabel & Hpc & Hir & Hpriv & Hms & Hfull).
  exists final, trace. split; [exact Hsource |]. repeat match goal with |- _ /\ _ => split end; assumption.
Qed.
