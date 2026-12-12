(** * Reflect an split RAM floating-point store in an actual sampled and clocked macro *)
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
  SailMacro BoundaryOutcomeAgreement RamChunks
  ScalarAccessSampledActiveInversion ScalarAccessRetiredMacroInversion
  ScalarAccessActiveRvcInversion RvcAddiComposition JumpAlignment
  ScalarAccessBoardExactPmaFpSplitStoreBody ScalarAccessBoardExactPmaSplitStoreExecuteReflect
  ScalarAccessBoardExactPmaSplitStoreWriteReflect ScalarAccessFpLoadExecution ScalarAccessFpStoreExecution ScalarAccessExecuteStore TryStepSuccess
  ScalarAccessBoardExactPmaFpSplitRvcStoreMacro ScalarAccessSourceFpStoreRetirement
  ScalarAccessRetiredState SeqMacroOutcome StoreBuffer FenceEquiv ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_fp_split_rvc_store_macro_agrees `{FloatOps}
    h irqs mtime fetch_txns fetched_tlb fetched_icache s s_irq fetched rom ram step_no exit_wait fmt rs src (imm : mword 12) half compressed reentrant first
    t_update t_irq t_reenter t_fetch waiting final final_mem trace :
  let postfetch := set_icache (set_tlb h fetched_tlb) fetched_icache in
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
  R_hart postfetch entry ->
  R_scalar_direct_translation_cache fetched_tlb entry ->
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
  scalar_exact_board_split_store_ram_base postfetch ram va first (word_to_le_bytes w (read_freg h src)) ->
  select_pending_interrupt cs priv irqs mtime = None ->
  fp_enabled cs = true ->
  hart_sbuf h = [] ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk 2 (zext32 half) (Some (I_FStore fmt rs src (sext64 imm))) fetched_tlb fetched_icache) ->
  bus_txns_step bus fetch_txns ram ram ->
  sail_nextpc entry = bv_add_Z (hart_pc h) 2 ->
  clock_gate entry (ST.register_lookup ClockBridge.sail_priv_reg entry) =
    negb (bv_bit (csr_mcountinhibit cs) 0) ->
  ST.register_lookup sail_minstret_increment_reg entry =
    negb (bv_bit (csr_mcountinhibit cs) 2) ->
  sail_macro_step handle step_no exit_wait (fun _ => true) s mem waiting final final_mem trace ->
  (exists body body_mem t_active data_txns tlb,
    let retired := retire_to (set_icache (set_tlb h tlb) fetched_icache)
      (bv_add_Z (hart_pc h) 2) in
    sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) (ST.Step_Execute (ST.Retire_Success tt, info)) (body, body_mem) t_active /\
    scalar_exact_board_split_store_reflection 0x80000000 postfetch entry rom ram va w first
      (word_to_le_bytes w (read_freg h src)) (body, body_mem) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus
      h ram (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired (sail_main_ram body_mem) /\
    R_hart retired final /\
    waiting = false /\
    final = tick_clock_state (successful_try_step_state body) /\
    final_mem = body_mem /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem waiting trace HRetired /\
    R_scalar_direct_translation_cache (hart_tlb retired) final /\
    Forall scalar_ram_load_store_success data_txns /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry)) \/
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
  intros postfetch w cs priv eff va mem sampled entry instruction info Hwait Hinitial Hirq_active
    Hupdate Hirq Hreenter Hfetch Hc Hdecode Hlower Help Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Hbounds Hsplit Htranslated Hroute Hnone Hfp Hbuffer Hsource_fetch Hfetch_bus
    Hnext Hcycle Hretire Hmacro.
  destruct (scalar_exact_board_fp_split_rvc_store_macro_reflects postfetch s s_irq fetched rom ram
    step_no exit_wait fmt rs src imm half compressed reentrant first t_update t_irq t_reenter t_fetch
    waiting final final_mem trace Hwait Hinitial Hirq_active Hupdate Hirq Hreenter Hfetch
    Hc Hdecode Hlower Help Hhart Hcache Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Hbounds Hsplit Htranslated Hroute
    Hmacro) as [(body & body_mem & t_active & Hactive & Hdata & Hwaiting & Hfinal & Hmem & Hobs & Hcache')
      | Herror].
  - left.
    pose proof Hdata as
      (pa_low & pa_high & mid_regs & final_regs & mid_tlb & tlb & walk_low & walk_high
      & _ & _ & _ & _ & _ & Hstore & Hserved & Hdrain & _ & Hsafe
      & Hbody & _ & _ & Hrelated & Hbody_cache & Hframe).
    injection Hbody as Hregs Hram. subst final_regs.
    set (bytes := word_to_le_bytes w (read_freg h src)).
    set (buffer := sbuf_enqueue_bytes_aux pa_high (skipn (Z.to_nat first) bytes)).
    set (txns := walk_low ++ scalar_drain_txns
      (sbuf_enqueue_bytes_aux pa_low (firstn (Z.to_nat first) bytes)) ++ walk_high).
    set (source_body := set_icache (set_tlb h tlb) fetched_icache).
    set (retired := retire_to source_body (bv_add_Z (hart_pc h) 2)).
    assert (Hsource_body : R_hart source_body body) by exact Hrelated.
    assert (Hsource : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus
      h ram (mkHartMacroObservation HRetired ((fetch_txns ++ txns) ++ scalar_drain_txns buffer))
      retired (sail_main_ram body_mem)).
    { rewrite Hram. cbn.
      replace retired with
        (set_sbuf (retire_to (set_sbuf source_body buffer) (bv_add_Z (hart_pc h) 2)) []).
      - eapply (scalar_source_fp_store_retirement_from_served_data_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 2); eassumption.
      - unfold retired, retire_to, source_body, set_sbuf, set_pc, set_csr. cbn.
        rewrite Hbuffer. reflexivity. }
    assert (Hfinal_related : R_hart retired final).
    { rewrite Hfinal. unfold retired.
      replace (bv_add_Z (hart_pc h) 2) with (sail_nextpc body).
      - apply scalar_retire_to_hart_agrees; [exact Hsource_body | | |].
        + unfold clock_gate in *. rewrite !Hframe by discriminate. exact Hcycle.
        + rewrite Hframe by discriminate. exact Hretire.
        + exact (R_hart_no_trigger_index _ _ Hsource_body).
      - unfold sail_nextpc in *. now rewrite Hframe by discriminate. }
    exists body, body_mem, t_active, (txns ++ scalar_drain_txns buffer), tlb.
    cbn zeta. fold retired. rewrite app_assoc.
    split; [exact Hactive|]. split; [exact Hdata|]. split; [exact Hsource|].
    split; [exact Hfinal_related|]. split; [exact Hwaiting|]. split; [exact Hfinal|].
    split; [exact Hmem|]. split; [exact Hobs|].
    split; [exact (Hcache' tlb Hbody_cache)|]. exact (conj Hsafe Hframe).
  - right. exact Herror.
Qed.
