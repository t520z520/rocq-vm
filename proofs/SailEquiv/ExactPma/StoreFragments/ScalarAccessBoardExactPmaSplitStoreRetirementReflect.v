(** * Confirm the source split STORE retirement represented by an actual sampled macro run *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailMacroOutcome BoundaryOutcomeAgreement SailPhysicalBus SailScalarPhysicalBus
  HartStateEquiv FenceEquiv PCBridge ClockBridge TryStepSuccess MemComposition ActiveOpImm
  ScalarAccessAlignedLoadFrameMacro ScalarAccessPointerMask ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardCachePostlude SeqMacroOutcome
  ScalarAccessExecuteStore ScalarAccessActiveStoreInversion ScalarAccessSampledActiveInversion ScalarAccessRetiredMacroInversion
  ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaSplitStoreWriteReflect ScalarAccessBoardExactPmaSplitStoreExecuteReflect
  ScalarAccessSourceStoreRetirement ScalarAccessStoreRetiredRelation.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_split_store_retirement_reflects `{FloatOps}
    h s s_irq fetched rom ram irqs mtime tlb1 ic1 fetch_txns
    step_no exit_wait w rs1 rs2 (imm : mword 12) first reentrant
    t_update t_irq t_reenter t_fetch waiting final final_mem trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let raw := encode_store w imm rs1 rs2 in
  let instruction := ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w) in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let low_bytes := firstn (Z.to_nat first) bytes in
  let high_bytes := skipn (Z.to_nat first) bytes in
  hart_wait h = false ->
  hart_sbuf h = [] ->
  select_pending_interrupt cs priv irqs mtime = None ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk 4 raw (Some (I_Store w rs1 rs2 (sext64 imm))) tlb1 ic1) ->
  bus_txns_step bus fetch_txns ram ram ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  R_hart h s_irq ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) t_update ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) ->
  R_scalar_direct_translation_cache tlb1 entry ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled entry eff ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  scalar_exact_board_split_store_ram_base (set_tlb h tlb1) ram va first bytes ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  sail_macro_step handle step_no exit_wait (fun _ => true) s mem waiting final final_mem trace ->
  (exists pa_low pa_high translated mid_tlb tlb2 walk_low walk_high,
    let low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes in
    let high_buffer := sbuf_enqueue_bytes_aux pa_high high_bytes in
    let before_drains := mem_write_bytes ram pa_low low_bytes in
    let final_ram := mem_write_bytes before_drains pa_high high_bytes in
    let data_txns := walk_low ++ scalar_drain_txns low_buffer ++ walk_high in
    let h_read := set_icache (set_tlb h tlb2) ic1 in
    let retired := set_sbuf (retire_to (set_sbuf h_read high_buffer) (bv_add_Z (hart_pc h) 4)) [] in
    translate_addr_direct cfg cs tlb1 priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
    translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high tlb2) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired ((fetch_txns ++ data_txns) ++ scalar_drain_txns high_buffer))
      retired final_ram /\
    R_hart retired final /\
    R_scalar_direct_translation_cache tlb2 final /\
    waiting = false /\ final_mem = mkSailPhysicalMemory rom final_ram /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem waiting trace HRetired /\
    Forall scalar_ram_load_store_success (data_txns ++ scalar_drain_txns high_buffer) /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r entry) /\
    final = tick_clock_state (successful_try_step_state translated)) \/
  (exists observed body t_active error executed t_virtual,
    sail_run handle (Sail.run_hart_active step_no) (sampled, mem) observed body t_active /\
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs1) (Sail.sign_extend' 64 imm) width
        (scalar_store_payload w (read_xreg h rs2)) (ST.Store ST.Data) false false false)
      (entry, mem) (Values.Err error) executed t_virtual /\
    match error with
    | ST.ExecuteAs _ => True
    | _ => observed = ST.Step_Execute
          (error, active_base_instruction_info sampled raw instruction reentrant) /\ body = executed
    end).
Proof.
  intros cs priv eff va mem sampled entry raw instruction width second va_high bytes low_bytes high_bytes Hwait Hempty Hpending Hsource_fetch
    Hfetch_bus Hinitial Hirq_rel Hupdate Hirq Hreenter Hfetch Hfetch_frame Hcache
    Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Hbounds Hsplit Hactive_data Hphysical Hcycle Hretire Hmacro.
  set (h_data := set_tlb h tlb1).
  destruct (scalar_fetch_data_hart_frame h s_irq fetched entry tlb1 ic1 Hirq_rel Hfetch_frame
    (fun r _ => eq_refl)) as (Hentry & Hlanding & _).
  assert (Hdata : R_hart h_data entry).
  { destruct Hentry as [Hpc Hx Hpriv Hmc Hsc Hex Hcnt Hinh Hf Hfc Hpmp Hw Hb].
    destruct Hb. constructor; try assumption. constructor; assumption. }
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hirq_active.
  assert (Hsample_active :
    ST.register_lookup SailPostlude.sail_hart_state_reg sampled = ST.HART_ACTIVE tt).
  { unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_macro_sampled_active_inversion board step_no exit_wait (fun _ => true)
    s mem s_irq waiting final final_mem trace t_update Hupdate Hsample_active Hmacro)
    as (observed & (active_regs, active_mem) & t_active & Hactive).
  destruct (sail_run_hart_active_matched_store_execution_inversion board step_no sampled mem fetched mem
    w imm rs1 rs2 reentrant t_irq t_reenter t_fetch observed (active_regs, active_mem) t_active
    Hirq Hreenter Hfetch Hlanding Hactive) as (executed & outcome & t_exec & Hexec & Hexit).
  destruct (scalar_exact_board_split_store_execute_reflects h_data entry rom ram w rs1 rs2
    imm first outcome executed t_exec Hdata Hcache Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal
    Hbounds Hsplit Hactive_data Hphysical Hexec)
    as [(t_write & Hwrite & Hsuccess & Hreflection) | (error & t_virtual & Herror & Houtcome)].
  - left. subst outcome.
    cbn beta iota zeta in Hexit.
    destruct Hexit as [Hobserved Hactive_end]. subst observed.
    destruct Hreflection as (pa_low & pa_high & mid_regs & translated & mid_tlb & tlb2 & walk_low
      & walk_high & Htrans_low & _ & _ & Htrans_high & _ & Hstore & Hdata_bus & Hdrain & _
      & Hsafe & Hwritten & _ & _ & Hrelated & Hbody_cache & Hframe).
    rewrite Hwritten in Hactive_end.
    injection Hactive_end as Hregs Hmemory. subst active_regs active_mem.
    set (low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes).
    set (high_buffer := sbuf_enqueue_bytes_aux pa_high high_bytes).
    set (before_drains := mem_write_bytes ram pa_low low_bytes).
    set (after := mem_write_bytes before_drains pa_high high_bytes).
    set (data_txns := walk_low ++ scalar_drain_txns low_buffer ++ walk_high).
    assert (Hbody_active : ST.register_lookup SailPostlude.sail_hart_state_reg translated = ST.HART_ACTIVE tt).
    { eapply R_hart_active; [exact Hrelated|exact Hwait]. }
    pose proof (R_hart_no_trigger_index _ translated Hrelated) as Htrigger.
    destruct (sail_scalar_retired_macro_inversion board step_no exit_wait s mem s_irq translated
      (mkSailPhysicalMemory rom after) final final_mem waiting _ t_update t_active trace
      Hupdate Hinitial Hirq_active Hactive Hbody_active Htrigger Hmacro)
      as (Hwaiting & Hend & Hfinal_mem & Hobserve).
    pose proof (scalar_source_store_retirement_from_served_data cfg irqs mtime
      (vb_ram_base board) (vb_ram_size board) h ram ram before_drains after w rs1 rs2 (sext64 imm)
      raw tlb1 ic1 tlb2 high_buffer fetch_txns data_txns
      Hwait Hpending Hempty Hsource_fetch Hstore Hfetch_bus Hdata_bus Hdrain) as Hsource.
    pose proof (scalar_store_retired_hart_relation h s_irq fetched translated tlb2 ic1 high_buffer final
      Hirq_rel Hfetch_frame Hframe Hcycle Hretire Hend) as Hfinal_hart.
    assert (Hfinal_cache : R_scalar_direct_translation_cache tlb2 final).
    { rewrite Hend. exact (scalar_ram_store_clock_preserves_direct_cache tlb2 translated Hbody_cache). }
    exists pa_low, pa_high, translated, mid_tlb, tlb2, walk_low, walk_high.
    split; [exact Htrans_low|]. split; [exact Htrans_high|].
    split; [exact Hsource|]. split; [exact Hfinal_hart|].
    split; [exact Hfinal_cache|]. split; [exact Hwaiting|].
    split; [exact Hfinal_mem|]. split; [exact Hobserve|].
    exact (conj Hsafe (conj Hframe Hend)).
  - right. subst outcome.
    exists observed, (active_regs, active_mem), t_active, error, executed, t_virtual.
    exact (conj Hactive (conj Herror Hexit)).
Qed.
