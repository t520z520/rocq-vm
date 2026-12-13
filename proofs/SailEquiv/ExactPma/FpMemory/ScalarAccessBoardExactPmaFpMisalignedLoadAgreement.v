From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace ScalarAccessFpSignState FloatEquiv_Freg FloatEquiv_Dirty FenceEquiv.
(** * Reflect a single-fragment misaligned RAM floating-point load in an actual sampled and clocked macro *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv ScalarAccessDirectTranslationCache
  ScalarMstatusModePreservation ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardCachePostlude ClockBridge PCBridge ActiveOpImm MemComposition
  SailMacro BoundaryOutcomeAgreement RamChunks SeqMacroOutcome IrqEquivActive
  ScalarAccessSampledActiveInversion ScalarAccessRetiredMacroInversion
  ScalarAccessBoardExactPmaFpMisalignedLoadBody ScalarAccessFpLoadExecution TryStepSuccess
  ScalarAccessBoardExactPmaFpMisalignedLoadMacro ScalarAccessBoardExactPmaFpMisalignedLoadSource ScalarAccessBoardExactPmaSplitLoadExecutionReflect.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_fp_misaligned_load_macro_agrees `{FloatOps}
    h irqs mtime fetch_txns fetched_tlb fetched_icache s s_irq fetched rom ram step_no exit_wait fmt rs rd (imm : mword 12) raw reentrant
    t_update t_irq t_reenter t_fetch t_decode waiting final final_mem trace :
  let postfetch := set_icache (set_tlb h fetched_tlb) fetched_icache in
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let instruction := scalar_sail_fp_load fmt imm rs rd in
  let info := active_base_instruction_info sampled raw instruction reentrant in
  hart_wait h = false ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) t_update ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  sail_run handle (Sail.ext_decode raw) (fetched, mem) instruction (fetched, mem) t_decode ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  R_hart postfetch entry ->
  R_scalar_direct_translation_cache fetched_tlb entry ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled entry eff ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  (forall walk pa tlb',
    translate_addr_direct cfg cs (hart_tlb postfetch) priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  select_pending_interrupt cs priv irqs mtime = None ->
  fp_enabled cs = true ->
  hart_sbuf h = [] ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk 4 raw (Some (I_FLoad fmt rd rs (sext64 imm))) fetched_tlb fetched_icache) ->
  bus_txns_step bus fetch_txns ram ram ->
  sail_nextpc entry = bv_add_Z (hart_pc h) 4 ->
  clock_gate entry (ST.register_lookup ClockBridge.sail_priv_reg entry) =
    negb (bv_bit (csr_mcountinhibit cs) 0) ->
  ST.register_lookup sail_minstret_increment_reg entry =
    negb (bv_bit (csr_mcountinhibit cs) 2) ->
  sail_macro_step handle step_no exit_wait (fun _ => true) s mem waiting final final_mem trace ->
  (exists body t_active data_txns tlb value translated,
    let retired := retire_to (write_freg (set_icache (set_tlb h tlb) fetched_icache) rd value)
      (bv_add_Z (hart_pc h) 4) in
    sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) (ST.Step_Execute (ST.Retire_Success tt, info)) (body, mem) t_active /\
    scalar_exact_board_fp_reflected_misaligned_load postfetch entry rom ram fmt rs rd imm (body, mem) /\
    hart_step_direct_labeled cfg irqs mtime h
      (HRetired, HBus (fetch_txns ++ data_txns)) retired /\
    bus_txns_step bus (fetch_txns ++ data_txns) ram ram /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired ram /\
    R_hart retired final /\
    waiting = false /\
    final = tick_clock_state (successful_try_step_state body) /\
    final_mem = mem /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem waiting trace HRetired /\
    (forall tlb', R_scalar_direct_translation_cache tlb' body ->
      R_scalar_direct_translation_cache tlb' final) /\
    Forall scalar_ram_load_store_success data_txns /\
    R_scalar_direct_translation_cache tlb translated /\
    body = fp_dirty_fd (fp_write_freg translated rd value) /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r entry)) \/
  (exists observed body t_active error executed t_exec,
    sail_run handle (Sail.run_hart_active step_no) (sampled, mem) observed body t_active /\
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (entry, mem) (Values.Err error) executed t_exec /\
    match error with
    | ST.ExecuteAs _ => True
    | _ => observed = ST.Step_Execute
          (error, active_base_instruction_info sampled raw instruction reentrant) /\ body = executed
    end).
Proof.
  intros postfetch w cs priv eff va mem sampled entry instruction info Hwait Hinitial Hirq_active
    Hupdate Hirq Hreenter Hfetch Hdecode Help Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Hmisaligned Hranges Hroute Hnone Hfp Hbuffer Hsource_fetch Hfetch_bus
    Hnext Hcycle Hretire Hmacro.
  destruct (scalar_exact_board_fp_misaligned_load_macro_reflects postfetch s s_irq fetched rom ram
    step_no exit_wait fmt rs rd imm raw reentrant t_update t_irq t_reenter t_fetch t_decode
    waiting final final_mem trace Hwait Hinitial Hirq_active Hupdate Hirq Hreenter Hfetch
    Hdecode Help Hhart Hcache Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Hmisaligned Hranges Hroute
    Hmacro) as [(body & t_active & Hactive & Hdata & Hwaiting & Hfinal & Hmem & Hobs & Hcache')
      | Herror].
  - left.
    destruct (scalar_exact_board_fp_reflected_misaligned_load_clocked_step h entry rom ram fmt rs rd imm
      (body, mem) irqs mtime fetch_txns raw fetched_tlb fetched_icache Hwait Hnone Hfp Hbuffer
      Hsource_fetch Hnext Hcycle Hretire Hdata) as (data_txns & tlb & value & translated & Hstep & Hrelated & Hbus & _
        & Hsafe & Htranslated_cache & Hwritten & Hframe).
    set (retired := retire_to (write_freg (set_icache (set_tlb h tlb) fetched_icache) rd value)
      (bv_add_Z (hart_pc h) 4)) in *.
    cbn in Hwritten.
    assert (Hall_bus : bus_txns_step bus (fetch_txns ++ data_txns) ram ram).
    { eapply bus_txns_step_append; eassumption. }
    exists body, t_active, data_txns, tlb, value, translated. cbn zeta.
    change (R_hart retired (tick_clock_state (successful_try_step_state body))) in Hrelated.
    rewrite <- Hfinal in Hrelated.
    assert (Hsource_macro : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired ram).
    { pose proof (R_hart_sbuf_nil _ _ Hrelated) as Hretired_empty.
      assert (Haction : hart_labeled_boundary_action translate_addr_direct cfg irqs mtime
        h HRetired (HBus (fetch_txns ++ data_txns)) retired).
      { now apply LabeledBoundaryBus. }
      pose proof (LabeledMacro translate_addr_direct cfg irqs mtime bus h ram HRetired
        (HBus (fetch_txns ++ data_txns)) retired ram ram Hbuffer Haction Hall_bus) as Hmake.
      rewrite Hretired_empty in Hmake. cbn in Hmake.
      rewrite app_nil_r, (set_sbuf_nil_of_empty retired Hretired_empty) in Hmake.
      apply Hmake. constructor. }
    split; [exact Hactive|]. split; [exact Hdata|]. split; [exact Hstep|].
    split; [exact Hall_bus|]. split; [exact Hsource_macro|]. split; [exact Hrelated|].
    split; [exact Hwaiting|]. split; [exact Hfinal|]. split; [exact Hmem|].
    split; [exact Hobs|]. split; [exact Hcache'|].
    exact (conj Hsafe (conj Htranslated_cache (conj Hwritten Hframe))).
  - right. exact Herror.
Qed.
