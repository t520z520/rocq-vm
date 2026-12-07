(** * Exact-PMA floating-point comparisons and integer writeback *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv XRegBridge IrqEquivActive
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge FenceEquiv
  SeqMacroOutcome SeqMacro BoundaryOutcomeAgreement RamChunks BareFetch StoreBuffer
  TryStepSuccess ScalarAccessLoadState ActiveOpImm
  ScalarAccessActiveLoad ScalarAccessRetiredMacro ScalarAccessRetiredState
  ScalarAccessMacroObservation ScalarAccessPmaRangeComposition
  IrqEquivTimerProfile IrqEquivSourceMipBridge SigEquiv ScalarAccessUpdateMip ScalarAccessSampledNoIrq
  IrqEquivUpdateFull SailIrqUpdate MacroSchedule SailBoardInputs
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardSoftwareMip ScalarAccessBoardCachePostlude ScalarAccessBoardPostlude
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessFetchDataFrame ScalarAccessCounterGates MisaPreservation PrivEquiv_MretSretMacro
  ScalarAccessFpCompareState ScalarAccessFpCompareEncoding ScalarAccessFpCompareDecode
  FloatEquiv_Dirty FloatEquiv_Rel MachineRegisterEquiv ICacheBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import LrScEquiv WfiBoundary.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardMisaProfile ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaFetchFaultSchedule.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_fp_accrue_xreg_macro_from_fetch_with_controls `{FloatOps} ram_size sys h s step_no
    (evaluate : HartState -> Instr -> option (fp_flags * word64)) (raw : word32) (source_insn : Instr) (sail_insn : ST.instruction) rd tlb' ic txns :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let h_read := set_icache (set_tlb h tlb') ic in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (let sampled := sample_retirement_state s_irq in
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_exact_board_sv39_controls ram_size sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace decode_trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace) ->
  (forall body, R_hart h_read body ->
    exists flags value trace,
      evaluate h_read source_insn = Some (flags, value) /\
      sail_run (with_registers reject_effects) (Sail.execute sail_insn) body
        Sail.RETIRE_SUCCESS (scalar_fp_compare_sail_body body rd value flags) trace /\
      R_hart (scalar_fp_compare_source_body h_read rd value flags)
        (scalar_fp_compare_sail_body body rd value flags)) ->
  (forall flags value,
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) ->
    evaluate h_read source_insn = Some (flags, value) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
      (retire_to (scalar_fp_compare_source_body h_read rd value flags) (bv_add_Z (hart_pc h) 4))) ->
  Forall scalar_ram_load_store_success txns ->
  exists flags value final trace,
    let h_write := scalar_fp_compare_source_body h_read rd value flags in
    let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
    evaluate h_read source_insn = Some (flags, value) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary ram_size sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv h_read
    Hboundary Hwait Hnone Hfetch_opcode Hexecute_opcode Hsource_step Htrace_success.
  pose proof (scalar_exact_board_boundary_misa sys h s ram_size Hboundary) as Hmisa_value.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware
    Hwaiting Hreservation Hzero Hmisa Hmhartid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa_value; reflexivity).
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { unfold s_irq. destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq (ST.register_lookup sail_priv_reg s_irq)
    Hzero_irq) as [Hcy Hir].
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  set (sampled := sample_retirement_state s_irq).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  assert (Hsample_cache : R_scalar_direct_translation_cache (hart_tlb h) sampled).
  { apply (scalar_direct_cache_lookup_frame (hart_tlb h) s); [|exact Hcache].
    unfold sampled. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  assert (Hsample_misa : ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s).
  { unfold sampled, s_irq.
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. }
  destruct (Hfetch_opcode Hsample Hsample_cache
    (scalar_exact_board_controls_through_irq_sample ram_size s Hcontrols) Hsample_misa)
    as (Hsource_fetch & Hbus & fetched & tf & tdecode & Hfetch & Hfetched_cache & Hframe & Hdecode_regs).
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched body tlb' ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & Hnext & Hbody_frame).
  destruct (Hexecute_opcode body Hbody) as (flags & value & te & Hresult & Hexecute & Hwrite).
  set (h_write := scalar_fp_compare_source_body h_read rd value flags).
  set (retired := retire_to h_write (bv_add_Z (hart_pc h) 4)).
  set (h_final := set_sbuf retired []).
  set (sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram)).
  set (body_out := scalar_fp_compare_sail_body body rd value flags).
  set (final := tick_clock_state (successful_try_step_state body_out)).
  assert (Hexec : sail_run handle (Sail.execute sail_insn)
    (body, mem) Sail.RETIRE_SUCCESS (body_out, mem) te).
  { now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical. }
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hdecode_regs) as Hdecode.
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_base handle
    ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity)
    ltac:(intros; reflexivity)
    sampled mem fetched mem fetched mem body_out mem step_no raw sail_insn
    false td [] tf tdecode te (outcome := Sail.RETIRE_SUCCESS)
    Hdispatch Hreenter Hfetch Hdecode Hlanding I Hexec) as (tb & Hactive_run).
  set (info := active_base_instruction_info sampled raw sail_insn false) in *.
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg body_out = ST.HART_ACTIVE tt).
  { apply (R_hart_active h_write body_out Hwrite).
    unfold h_write, h_read, scalar_fp_compare_source_body, set_csr, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait. }
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hactive_irq.
  pose proof (R_hart_no_trigger_index h_write body_out Hwrite) as Htrigger.
  destruct (sail_scalar_macro_retired_from_active board step_no false s mem s_irq body_out mem
    info ti tb Hirq Hactive_irq Hactive_run Hactive_body Htrigger) as (trace & Hmacro).
  assert (Houtcome : sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired).
  { eapply sail_scalar_macro_observes_active; try eassumption.
    rewrite (R_hart_active h s Hrel Hwait). reflexivity. }
  destruct (scalar_counter_gates_after_fetch_data cs s_irq body
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcy Hir Hbody_frame) as [Hcycle Hretire].
  pose proof (scalar_fp_compare_postlude_agrees h_read body rd value flags Hbody Hcycle Hretire)
    as Hfinal.
  change (R_hart (retire_to h_write (sail_nextpc body)) final) in Hfinal.
  rewrite Hnext in Hfinal. change (R_hart retired final) in Hfinal.
  assert (Hretired_empty : hart_sbuf retired = []).
  { exact (R_hart_sbuf_nil _ _ Hfinal). }
  assert (Hmain : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation HRetired txns) h_final ram).
  { replace txns with (txns ++ map drain_txn (hart_sbuf retired))
      by now rewrite Hretired_empty, app_nil_r.
    eapply LabeledMacro with (event := HBus txns) (h1 := retired) (b1 := ram).
    - exact Hbuffer.
    - apply LabeledBoundaryBus.
      exact (Hsource_step flags value Hsource_fetch Hresult).
    - exact Hbus.
    - rewrite Hretired_empty. constructor. }
  assert (Hrelated_final : R_hart h_final final).
  { unfold h_final. rewrite (set_sbuf_nil_of_empty _ Hretired_empty). exact Hfinal. }
  assert (Hrequests : scalar_ram_macro_requests board txns).
  { exact (scalar_successful_ram_transactions_routable board txns ram ram Htrace_success Hbus). }
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys_final).
  { eapply scalar_sail_board_source_macro_realizes_sys_steps with
      (observation := mkHartMacroObservation HRetired txns); try eassumption.
    exact (scalar_sail_board_ram_trace_routes ram_size). }
  assert (Hbody_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Htlb Hnextpc Hinc Hreg.
    unfold body, put_sail_nextpc.
    rewrite register_lookup_set_other, Hframe by assumption.
    unfold sampled. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hwb : forall r,
    ST.register_beq r fp_mstatus_reg = false ->
    ST.register_beq r fp_fcsr_reg = false ->
    (forall x, sail_xreg rd = Some x -> ST.register_beq r (ST.R_bitvector_64 x) = false) ->
    ST.register_lookup r body_out = ST.register_lookup r body).
  { intros r Hms Hfc Hxreg. unfold body_out. now apply scalar_fp_compare_sail_body_lookup_other. }
  assert (Hdevices_final : R_sail_board_devices sys_final final).
  { apply (scalar_successful_postlude_ticks_board_devices sys).
    destruct Hdev as [[Hmsip Hcmp Htime] Hsignals]. constructor.
    - constructor; rewrite Hwb, Hbody_lookup by
        (first [reflexivity | discriminate | scalar_fp_compare_fixed_register rd]); assumption.
    - unfold R_sail_sig in *. now rewrite !Hwb, !Hbody_lookup by
        (first [reflexivity | discriminate | scalar_fp_compare_fixed_register rd]). }
  assert (Htlb_final : hart_tlb h_final = tlb').
  { unfold h_final, retired, h_write, h_read, scalar_fp_compare_source_body,
      retire_to, set_sbuf, set_pc, set_csr, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. unfold final. apply scalar_ram_store_clock_preserves_direct_cache.
    apply (scalar_direct_cache_lookup_frame tlb' fetched); [|exact Hfetched_cache].
    rewrite Hwb by scalar_fp_compare_fixed_register rd. unfold body, put_sail_nextpc.
    now rewrite register_lookup_set_other by reflexivity. }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin. unfold final.
    rewrite (scalar_board_controls_through_clock _ r Hin).
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      rewrite Hwb by scalar_fp_compare_fixed_register rd;
      apply Hbody_lookup; reflexivity || discriminate. }
  assert (Hirq_csr : csr_mip_sw (hart_csr h_final) = csr_mip_sw cs /\
    sstc_enabled (hart_csr h_final) = sstc_enabled cs).
  { unfold h_final, retired, h_write, scalar_fp_compare_source_body, retire_to.
    cbn [set_sbuf set_pc set_csr hart_csr].
    unfold bump_counters, accrue_fflags; cbn beta zeta.
    destruct (bool_decide (_ <> _)); split; reflexivity. }
  destruct Hirq_csr as [Hsoftware_bits Hsstc].
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr h_final) final).
  { eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [exact Hsoftware_bits|exact Hsstc| |].
    - unfold final, sail_mip_raw, r_mip.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite Hwb by scalar_fp_compare_fixed_register rd.
      unfold body, put_sail_nextpc.
      rewrite register_lookup_set_other, Hframe by (reflexivity || discriminate).
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final h_final final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s
      h_final final ram trace Hschedule Hmacro eq_refl Hrelated_final Hdevices_final Hfinal_cache
      Hfinal_controls Hfinal_mip). }
  assert (Hclocked : scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final).
  { now apply scalar_board_clocked_macro_from_controls. }
  assert (Hkeep : hart_wait h_final = hart_wait h /\
    hart_reservation h_final = hart_reservation h).
  { change (hart_wait h_write = hart_wait h /\
      hart_reservation h_write = hart_reservation h).
    unfold h_write, h_read, scalar_fp_compare_source_body, set_csr, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); split; reflexivity. }
  assert (Hreservation_final : R_sail_reservation (hart_reservation h_final) final).
  { unfold R_sail_reservation in *. rewrite (proj2 Hkeep).
    unfold final. rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite Hwb by scalar_fp_compare_fixed_register rd.
    exact (eq_trans (Hbody_lookup sail_reservation_addr_reg
      ltac:(discriminate) eq_refl eq_refl eq_refl) Hreservation). }
  assert (Hmhartid_final : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
  { unfold final. rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite Hwb by scalar_fp_compare_fixed_register rd.
    now rewrite Hbody_lookup by (reflexivity || discriminate). }
  exists flags, value, final, trace.
  split; [exact Hresult|]. split; [exact Hmain|]. split; [exact Hmacro|].
  split; [exact Houtcome|]. split; [exact Hclocked|].
  split; [|exact Hfinal_controls].
  constructor; try assumption.
  - intros hid Hhid.
    change (<[0%nat := h_final]> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  - change (<[0%nat := h_final]> (sys_harts sys) !! 0%nat = Some h_final). apply lookup_insert_eq.
  - exact (R_hart_sbuf_nil _ _ Hrelated_final).
  - eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hfinal_controls.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto.
  - apply R_wfi_boundary_active. exact (eq_trans (proj1 Hkeep) Hwait).
  - exact (scalar_board_clock_filters_preserved s final Hfinal_controls Hzero).
  - exact (scalar_board_silent_schedule_preserves_misa board sys sys_final Hschedule Hmisa).
Qed.

Theorem scalar_exact_board_fp_accrue_xreg_macro_from_fetch `{FloatOps} ram_size sys h s step_no
    (evaluate : HartState -> Instr -> option (fp_flags * word64)) (raw : word32) (source_insn : Instr) (sail_insn : ST.instruction) rd tlb' ic txns :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let h_read := set_icache (set_tlb h tlb') ic in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (let sampled := sample_retirement_state s_irq in
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_exact_board_sv39_controls ram_size sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace decode_trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace) ->
  (forall body, R_hart h_read body ->
    exists flags value trace,
      evaluate h_read source_insn = Some (flags, value) /\
      sail_run (with_registers reject_effects) (Sail.execute sail_insn) body
        Sail.RETIRE_SUCCESS (scalar_fp_compare_sail_body body rd value flags) trace /\
      R_hart (scalar_fp_compare_source_body h_read rd value flags)
        (scalar_fp_compare_sail_body body rd value flags)) ->
  (forall flags value,
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) ->
    evaluate h_read source_insn = Some (flags, value) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
      (retire_to (scalar_fp_compare_source_body h_read rd value flags) (bv_add_Z (hart_pc h) 4))) ->
  Forall scalar_ram_load_store_success txns ->
  exists flags value final trace,
    let h_write := scalar_fp_compare_source_body h_read rd value flags in
    let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
    evaluate h_read source_insn = Some (flags, value) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary ram_size sys_final h_final final.
Proof.
  cbv zeta.
  intros Hboundary Hwait Hnone Hfetch Hbody Hsource Htrace.
  destruct (scalar_exact_board_fp_accrue_xreg_macro_from_fetch_with_controls
    ram_size sys h s step_no evaluate raw source_insn sail_insn rd tlb' ic txns
    Hboundary Hwait Hnone Hfetch Hbody Hsource Htrace)
    as (flags & value & final & trace & Heval & Hlabel & Hrun & Hobserve & Hclock & Hexact & _).
  exists flags, value, final, trace.
  exact (conj Heval (conj Hlabel (conj Hrun (conj Hobserve (conj Hclock Hexact))))).
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_fp_compare_instruction fmt op rd rs1 rs2 :=
  I_FCmp fmt op rd rs1 rs2.

(** Only the arithmetic result and flags for this instruction need to
    agree with SailFloatOps. The default Sail instance discharges this by
    reflexivity. Allowing a different FloatOps instance keeps the common
    replay invariant independent of the arithmetic backend. *)
Definition scalar_exact_fp_compare_compatible `{fops : FloatOps} h fmt op rd rs1 rs2 : Prop :=
  let ins := scalar_exact_fp_compare_instruction fmt op rd rs1 rs2 in
  @eval_fp_to_int_instr fops h ins = @eval_fp_to_int_instr SailFloatOps h ins.

Theorem scalar_exact_board_fp_compare_from_matched_fetch_with_controls `{fops : FloatOps}
    sys h s step_no (fmt : FpWidth) (op : FpCmpOp)
    (rd : reg_id) (rs1 rs2 : freg_id) tlb ic txns fetched t_fetch :
  let raw := encode_fp_compare fmt op rd rs1 rs2 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let ins := scalar_exact_fp_compare_instruction fmt op rd rs1 rs2 in
  let h_read := set_icache (set_tlb h tlb) ic in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  scalar_exact_fp_compare_compatible h fmt op rd rs1 rs2 ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  exists flags value final trace,
    let h_write := scalar_fp_compare_source_body h_read rd value flags in
    let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
    eval_fp_to_int_instr h_read ins = Some (flags, value) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) h_final (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true)
      s (board_memory sys) false final (board_memory sys) trace /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros raw irqs mtime sampled ins h_read Hboundary Hwait Hnone Hfs Hcompatible Hmatch Htrace.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  unfold raw in Hsource. rewrite vm_decode_fp_compare in Hsource.
  apply (scalar_exact_board_fp_accrue_xreg_macro_from_fetch_with_controls 0x80000000 sys h s step_no
    eval_fp_to_int_instr raw ins (scalar_fp_compare_sail_instr fmt op rd rs1 rs2)
    rd tlb ic txns Hboundary Hwait Hnone); [| | |exact Htrace].
  - intros sampled_regs Hsample _ _ Hsample_misa.
    pose proof (R_hart_frame_tlb h sampled_regs fetched Hsample Hframe) as Hfetched.
    assert (Hfetched_misa : ST.register_lookup sail_r_misa fetched = rva20s64_misa).
    { exact (eq_trans (Hframe sail_r_misa ltac:(discriminate)) (eq_trans Hsample_misa Hmisa)). }
    assert (HF :
      @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg fetched)) ('b"1") = true).
    { change (@eq_vec 1 (Sail._get_Misa_F (ST.register_lookup sail_r_misa fetched)) ('b"1") = true).
      rewrite Hfetched_misa. reflexivity. }
    assert (HD :
      @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg fetched)) ('b"1") = true).
    { change (@eq_vec 1 (Sail._get_Misa_D (ST.register_lookup sail_r_misa fetched)) ('b"1") = true).
      rewrite Hfetched_misa. reflexivity. }
    destruct (sail_decode_fp_compare_agrees reject_effects h fetched fmt op rd rs1 rs2
      Hfetched Hfs HF (fun _ => HD)) as (td & Hdecoded).
    split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, t_fetch, td. exact (conj Hfetch (conj Hcache (conj Hframe Hdecoded))).
  - intros body Hbody.
    destruct (sail_scalar_fp_compare_body_agrees reject_effects h_read body fmt op
      rd rs1 rs2 Hbody) as (flags & value & trace & Heval & Hexecute & Hrelated).
    assert (Hread_compatible : @eval_fp_to_int_instr fops h_read ins =
        @eval_fp_to_int_instr SailFloatOps h_read ins).
    { unfold scalar_exact_fp_compare_compatible in Hcompatible.
      unfold h_read, ins, scalar_exact_fp_compare_instruction.
      unfold scalar_exact_fp_compare_instruction in Hcompatible.
      destruct fmt, op; exact Hcompatible. }
    exists flags, value, trace. split.
    + exact (eq_trans Hread_compatible Heval).
    + exact (conj Hexecute Hrelated).
  - intros flags value Hf Heval.
    exact (scalar_fp_compare_source_retires cfg irqs mtime h raw fmt op rd rs1 rs2 tlb ic
      txns flags value Hwait Hnone Hfs Hf Heval).
Qed.

Theorem scalar_exact_board_fp_compare_from_matched_fetch `{fops : FloatOps}
    sys h s step_no (fmt : FpWidth) (op : FpCmpOp)
    (rd : reg_id) (rs1 rs2 : freg_id) tlb ic txns fetched t_fetch :
  let raw := encode_fp_compare fmt op rd rs1 rs2 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let ins := scalar_exact_fp_compare_instruction fmt op rd rs1 rs2 in
  let h_read := set_icache (set_tlb h tlb) ic in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  scalar_exact_fp_compare_compatible h fmt op rd rs1 rs2 ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  exists flags value final trace,
    let h_write := scalar_fp_compare_source_body h_read rd value flags in
    let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
    eval_fp_to_int_instr h_read ins = Some (flags, value) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) h_final (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true)
      s (board_memory sys) false final (board_memory sys) trace /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final.
Proof.
  cbv zeta.
  intros Hboundary Hwait Hnone Hfs Hcompatible Hmatch Htrace.
  destruct (scalar_exact_board_fp_compare_from_matched_fetch_with_controls
    sys h s step_no fmt op rd rs1 rs2 tlb ic txns fetched t_fetch
    Hboundary Hwait Hnone Hfs Hcompatible Hmatch Htrace)
    as (flags & value & final & trace & Heval & Hsource & Hrun & Hobserve & Hclock & Hexact & _).
  exists flags, value, final, trace.
  exact (conj Heval (conj Hsource (conj Hrun (conj Hobserve (conj Hclock Hexact))))).
Qed.

Section Replay.
Context `{fops : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_fp_compare_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  negb (bool_decide (bv_unsigned
    (bv_extract 13 2 (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists fmt op rd rs1 rs2 fetched trace,
    (forall sys h, related sys h s -> mem = board_memory sys ->
      scalar_exact_fp_compare_compatible h fmt op rd rs1 rs2) /\
    sail_run handle (Sail.fetch tt)
      (sampled, mem) (ST.F_Base (encode_fp_compare fmt op rd rs1 rs2)) (fetched, mem) trace).

Theorem scalar_exact_board_fp_compare_round i sys h s :
  related sys h s ->
  scalar_exact_board_fp_compare_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (_ & _ & Hactive & Hfs & Hdispatch & fmt & op & rd & rs1 & rs2
      & fetched & t_fetch & Hcompatible & Hactual).
  specialize (Hcompatible sys h Hrelated eq_refl).
  destruct Hrelated as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hwait : hart_wait h = false) by exact (proj2 (proj2 (R_hart_wait h s Hhart)) Hactive).
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s (encode_fp_compare fmt op rd rs1 rs2)
    fetched t_fetch Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  destruct (scalar_exact_board_fp_compare_from_matched_fetch sys h s (input_step_no i)
    fmt op rd rs1 rs2 tlb ic txns fetched t_fetch
    Hboundary Hwait Hnone Hfs Hcompatible Hmatch Htrace)
    as (flags & value & final & trace & _ & _ & Hrun & _ & Hclocked & Hexact).
  set (h' := set_sbuf (retire_to
    (scalar_fp_compare_source_body (set_icache (set_tlb h tlb) ic) rd value flags)
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  destruct Hclocked as [[Hsource _ _] _].
  exists sys', h', final, trace. split; [exact Hsource|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', scalar_fp_compare_source_body, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
Qed.

End Replay.
