(** * Reflect an split RAM floating-point store in an actual sampled and clocked macro *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv ScalarAccessDirectTranslationCache
  ScalarMstatusModePreservation ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardCachePostlude ClockBridge PCBridge ActiveOpImm MemComposition
  SailMacro BoundaryOutcomeAgreement
  ScalarAccessSampledActiveInversion ScalarAccessRetiredMacroInversion
  ScalarAccessActiveRvcInversion RvcAddiComposition JumpAlignment
  ScalarAccessBoardExactPmaFpSplitStoreBody ScalarAccessBoardExactPmaSplitStoreExecuteReflect
  ScalarAccessBoardExactPmaSplitStoreWriteReflect ScalarAccessFpLoadExecution ScalarAccessFpStoreExecution ScalarAccessExecuteStore TryStepSuccess.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_fp_split_rvc_store_macro_reflects
    h s s_irq fetched rom ram step_no exit_wait fmt rs src (imm : mword 12) half compressed reentrant first
    t_update t_irq t_reenter t_fetch waiting final final_mem trace :
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let instruction := scalar_sail_fp_store fmt imm rs src in
  let info := active_rvc_redirect_info half sampled compressed instruction reentrant in
  hart_wait h = false ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) t_update ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_RVC half) (fetched, mem) t_fetch ->
  sail_misa_c_enabled fetched ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed half) fetched compressed fetched tr) ->
  Sail.execute compressed = ST.returnM (ST.ExecuteAs instruction) ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  R_hart h entry ->
  R_scalar_direct_translation_cache (hart_tlb h) entry ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled entry eff ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  0 < first < width_bytes_Z w ->
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
    ST.returnM (first, width_bytes_Z w - first) ->
  translation_active cs eff = true ->
  scalar_exact_board_split_store_ram_base h ram va first (word_to_le_bytes w (read_freg h src)) ->
  sail_macro_step handle step_no exit_wait (fun _ => true) s mem waiting final final_mem trace ->
  (exists body body_mem t_active,
    sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) (ST.Step_Execute (ST.Retire_Success tt, info)) (body, body_mem) t_active /\
    scalar_exact_board_split_store_reflection 0x80000000 h entry rom ram va w first
      (word_to_le_bytes w (read_freg h src)) (body, body_mem) /\
    waiting = false /\
    final = tick_clock_state (successful_try_step_state body) /\
    final_mem = body_mem /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem waiting trace HRetired /\
    (forall tlb', R_scalar_direct_translation_cache tlb' body ->
      R_scalar_direct_translation_cache tlb' final)) \/
  (exists observed body t_active error executed t_exec,
    sail_run handle (Sail.run_hart_active step_no) (sampled, mem) observed body t_active /\
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
        (scalar_store_payload w (read_freg h src)) (ST.Store ST.Data) false false false)
      (entry, mem) (Values.Err error) executed t_exec /\
    match error with
    | ST.ExecuteAs _ => True
    | _ => observed = ST.Step_Execute
          (error, active_rvc_redirect_info half sampled compressed instruction reentrant) /\ body = executed
    end).
Proof.
  intros w cs priv eff va mem sampled entry instruction info Hwait Hinitial Hirq_active
    Hupdate Hirq Hreenter Hfetch Hc Hdecode Hlower Help Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Hbounds Hsplit Htranslated Hroute Hmacro.
  assert (Hsample_active :
    ST.register_lookup SailPostlude.sail_hart_state_reg sampled = ST.HART_ACTIVE tt).
  { unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_macro_sampled_active_inversion board step_no exit_wait (fun _ => true)
    s mem s_irq waiting final final_mem trace t_update Hupdate Hsample_active Hmacro)
    as (observed & (body, body_mem) & t_active & Hactive).
  destruct (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sampled mem fetched half compressed instruction reentrant t_irq t_reenter t_fetch
    observed (body, body_mem) t_active Hc Hdecode Hlower Hirq Hreenter Hfetch Help Hactive)
    as (result & t_exec & Hexec & ->).
  destruct (scalar_exact_board_fp_split_store_execute_reflects
    h entry rom ram fmt rs src imm first result (body, body_mem) t_exec Hhart Hcache Hpaging
    Hsatp Hstatus Hpmm Hcontrols Hlegal Hbounds Hsplit Htranslated Hroute Hexec)
    as [(-> & Hdata) | (error & t_virtual & Herror & ->)].
  - left.
    pose proof Hdata as (pa_low & pa_high & mid_regs & final_regs & mid_tlb & tlb & walk_low & walk_high
      & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hwritten & _ & _ & Hrelated & _).
    injection Hwritten as Hregs Hmemory. subst final_regs.
    assert (Hbody_active : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt).
    { eapply R_hart_active; [exact Hrelated|exact Hwait]. }
    pose proof (R_hart_no_trigger_index _ body Hrelated) as Htrigger.
    destruct (sail_scalar_retired_macro_inversion board step_no exit_wait s mem s_irq
      body body_mem final final_mem waiting info t_update t_active trace Hupdate Hinitial Hirq_active
      Hactive Hbody_active Htrigger Hmacro) as (Hwaiting & Hfinal & Hfinal_mem & Hobservation).
    exists body, body_mem, t_active.
    refine (conj Hactive (conj Hdata (conj Hwaiting (conj Hfinal (conj Hfinal_mem (conj Hobservation _)))))).
    intros direct_tlb Hbody_cache. rewrite Hfinal.
    exact (scalar_ram_store_clock_preserves_direct_cache direct_tlb body Hbody_cache).
  - right.
    eexists _, (body, body_mem), t_active, error, (body, body_mem), t_virtual.
    split; [exact Hactive|]. split; [exact Herror|].
    destruct error; auto.
Qed.
