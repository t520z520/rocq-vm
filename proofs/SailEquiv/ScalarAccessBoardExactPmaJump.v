(** * Exact-PMA retirement with a redirect of the next-PC latch *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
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
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ScalarAccessBoardClockSchedule ScalarAccessBoardClockProfile
  ScalarAccessBoardClockMisaProfile ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect LrScEquiv WfiBoundary.
From RocqVMProofs.SailEquiv Require Import
  JumpAlignment DecodeEquiv_Jump JumpComposition
  ScalarAccessBoardIntWrite ScalarAccessBoardBranch ScalarAccessPaging
  ScalarAccessBoardJal ScalarAccessBoardJalr
  ICacheBoundary SailRunDeterminism ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardInitialBare
  ScalarAccessBoardReachableProfile ScalarAccessBoardReachableFetch BoardCurrentPcAlignment.
From RocqVMProofs.SailEquiv Require ActualResetRHart SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_optional_redirect_write_from_fetch_with_controls `{FloatOps} ram_size sys h s step_no
    (len : Z) (raw : word32) (source_insn : Instr) (sail_insn : ST.instruction)
    fetch_result rd value redirect tlb' ic txns :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let next_pc := match redirect with
    | Some target => target
    | None => bv_add_Z (hart_pc h) len
    end in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg h_read rd value in
  let retired := retire_to h_write next_pc in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_exact_board_sv39_controls ram_size sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk len raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) fetch_result (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  (forall sampled fetched result td tf te,
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) ->
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) td ->
    sail_run handle (Sail.fetch tt) (sampled, mem) fetch_result (fetched, mem) tf ->
    sail_run handle (Sail.execute sail_insn)
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) len), mem)
      Sail.RETIRE_SUCCESS (result, mem) te ->
    exists info tr, sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) (ST.Step_Execute (Sail.RETIRE_SUCCESS, info)) (result, mem) tr) ->
  (forall body, R_hart h_read body ->
    sail_nextpc body = bv_add_Z (hart_pc h) len ->
    ST.register_lookup sail_r_misa body = ST.register_lookup sail_r_misa s ->
    bv_bit (hart_pc h) 0 = false ->
    exists trace, sail_run handle (Sail.execute sail_insn)
      (body, mem) Sail.RETIRE_SUCCESS
      (sail_xwrite (match redirect with
        | Some target => put_sail_nextpc body target
        | None => body
        end) rd value, mem) trace) ->
  (fetch_instr_direct cfg h txns (FetchOk len raw (Some source_insn) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired) ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary ram_size sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram s_irq sampled handle mem bus cs priv next_pc h_read h_write
    retired h_final sys_final Hboundary Hwait Hnone Hfetch_opcode Hactive_opcode
    Hexecute_opcode Hsource_step Htrace_success.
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
    as (Hsource_fetch & Hbus & fetched & tf & Hfetch & Hfetched_cache & Hframe).
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) len)).
  set (updated_pc := match redirect with
    | Some target => put_sail_nextpc body target
    | None => body
    end).
  set (body_out := sail_xwrite updated_pc rd value).
  set (final := tick_clock_state (successful_try_step_state body_out)).
  destruct (scalar_fetch_data_hart_frame_at len h s_irq fetched body tlb' ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & Hnext & Hbody_frame).
  assert (Heven : bv_bit (hart_pc h) 0 = false) by (inversion Hsource_fetch; assumption).
  assert (Hbody_misa : ST.register_lookup sail_r_misa body = ST.register_lookup sail_r_misa s).
  { unfold body, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    now rewrite Hframe by discriminate. }
  destruct (Hexecute_opcode body Hbody Hnext Hbody_misa Heven) as (te & Hexec).
  assert (Hdecode_misa : ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s).
  { now rewrite Hframe by discriminate. }
  destruct (Hactive_opcode sampled fetched body_out td tf te Hframe Hdecode_misa
    Hlanding Hdispatch Hfetch Hexec) as (info & tb & Hactive_run).
  assert (Hupdated : R_hart h_read updated_pc).
  { unfold updated_pc. destruct redirect; [now apply R_hart_put_sail_nextpc|exact Hbody]. }
  pose proof (R_hart_write_xreg h_read updated_pc rd value Hupdated) as Hwrite.
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg body_out = ST.HART_ACTIVE tt).
  { apply (R_hart_active h_write body_out Hwrite).
    unfold h_write, h_read, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait. }
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hactive_irq.
  pose proof (R_hart_no_trigger_index h_write body_out Hwrite) as Htrigger.
  destruct (sail_scalar_macro_retired_from_active board step_no false s mem s_irq body_out mem
    info ti tb Hirq Hactive_irq Hactive_run Hactive_body Htrigger) as (trace & Hmacro).
  assert (Houtcome : sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired).
  { eapply sail_scalar_macro_observes_active; try eassumption.
    rewrite (R_hart_active h s Hrel Hwait). reflexivity. }
  assert (Hupdated_frame : scalar_fetch_data_reg_frame (sample_retirement_state s_irq) updated_pc).
  { eapply scalar_fetch_data_reg_frame_trans; [exact Hbody_frame|].
    unfold updated_pc. destruct redirect; [apply scalar_fetch_data_reg_frame_nextpc|].
    unfold scalar_fetch_data_reg_frame. intros; reflexivity. }
  destruct (scalar_counter_gates_after_load_write cs s_irq updated_pc rd value
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcy Hir Hupdated_frame) as [Hcycle Hretire].
  assert (Hcsr : hart_csr h_write = cs).
  { unfold h_write. rewrite MisaPreservation.write_xreg_preserves_csr. reflexivity. }
  rewrite <- Hcsr in Hcycle, Hretire.
  pose proof (scalar_retire_to_hart_agrees h_write body_out Hwrite Hcycle Hretire Htrigger) as Hfinal.
  change (R_hart (retire_to h_write (sail_nextpc body_out)) final) in Hfinal.
  assert (Hredirect : sail_nextpc body_out = next_pc).
  { unfold body_out, updated_pc, next_pc. rewrite xwrite_preserves_sail_nextpc.
    destruct redirect; [apply sail_nextpc_put_nextpc|exact Hnext]. }
  rewrite Hredirect in Hfinal.
  change (R_hart retired final) in Hfinal.
  assert (Hretired_empty : hart_sbuf retired = []).
  { exact (R_hart_sbuf_nil _ _ Hfinal). }
  assert (Hmain : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation HRetired txns) h_final ram).
  { replace txns with (txns ++ map drain_txn (hart_sbuf retired))
      by now rewrite Hretired_empty, app_nil_r.
    eapply LabeledMacro with (event := HBus txns) (h1 := retired) (b1 := ram).
    - exact Hbuffer.
    - apply LabeledBoundaryBus. now apply Hsource_step.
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
    ST.register_lookup r updated_pc = ST.register_lookup r s).
  { intros r Htlb Hnextpc Hinc Hreg.
    unfold updated_pc, body, put_sail_nextpc.
    destruct redirect; rewrite !register_lookup_set_other, Hframe by assumption.
    all: unfold sampled; rewrite sample_retirement_lookup_other by exact Hinc.
    all: now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hdevices_final : R_sail_board_devices sys_final final).
  { apply (scalar_successful_postlude_ticks_board_devices sys).
    apply scalar_ram_load_wb_preserves_board_devices.
    destruct Hdev as [[Hmsip Hcmp Htime] Hsignals]. constructor.
    - constructor; rewrite Hbody_lookup by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hbody_lookup by (reflexivity || discriminate). }
  assert (Htlb_final : hart_tlb h_final = tlb').
  { unfold h_final, retired, h_write, h_read, retire_to, set_sbuf, set_pc, set_csr, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. apply scalar_ram_load_clock_preserves_direct_cache.
    apply (scalar_direct_cache_lookup_frame tlb' fetched); [|exact Hfetched_cache].
    unfold updated_pc, body, put_sail_nextpc.
    now destruct redirect; rewrite !register_lookup_set_other by reflexivity. }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin. unfold final, body_out.
    rewrite (scalar_board_controls_through_clock _ r Hin),
      (scalar_board_controls_through_xwrite _ _ _ r Hin).
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hbody_lookup; reflexivity || discriminate. }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr h_final) final).
  { unfold h_final, retired, h_write, retire_to. cbn [set_sbuf set_pc set_csr hart_csr].
    rewrite MisaPreservation.write_xreg_preserves_csr.
    eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [reflexivity|reflexivity| |].
    - unfold final, body_out, sail_mip_raw, r_mip, updated_pc, body, put_sail_nextpc.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia).
      destruct redirect; rewrite !register_lookup_set_other, Hframe by (reflexivity || discriminate);
        unfold sampled; now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final h_final final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s
      h_final final ram trace Hschedule Hmacro eq_refl Hrelated_final Hdevices_final Hfinal_cache
      Hfinal_controls Hfinal_mip). }
  assert (Hclocked : scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final).
  { now apply scalar_board_clocked_macro_from_controls. }
  assert (Hkept : hart_wait h_final = hart_wait h /\ hart_reservation h_final = hart_reservation h).
  { change (hart_wait (write_xreg (set_icache (set_tlb h tlb') ic) rd value) = hart_wait h /\
      hart_reservation (write_xreg (set_icache (set_tlb h tlb') ic) rd value) = hart_reservation h).
    unfold write_xreg, set_icache, set_tlb.
    destruct (bool_decide (bv_unsigned rd = 0)); split; reflexivity. }
  assert (Hreservation_final : R_sail_reservation (hart_reservation h_final) final).
  { unfold R_sail_reservation in *. rewrite (proj2 Hkept).
    unfold final, body_out.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite sail_xwrite_lookup_other by (intros; reflexivity).
    now rewrite Hbody_lookup by (reflexivity || discriminate). }
  assert (Hmhartid_final : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
  { unfold final, body_out.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia).
    now rewrite Hbody_lookup by (reflexivity || discriminate). }
  exists final, trace. split; [exact Hmain|]. split; [exact Hmacro|].
  split; [exact Houtcome|]. split; [exact Hclocked|]. split.
  - constructor; try assumption.
    + intros hid Hhid.
      change (<[0%nat := h_final]> (sys_harts sys) !! hid = None).
      rewrite lookup_insert_ne by congruence. now apply Hsingle.
    + change (<[0%nat := h_final]> (sys_harts sys) !! 0%nat = Some h_final). apply lookup_insert_eq.
    + exact (R_hart_sbuf_nil _ _ Hrelated_final).
    + eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
      intros r Hin. apply Hfinal_controls.
      unfold scalar_exact_board_sv39_control_registers in Hin.
      unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto.
    + apply R_wfi_boundary_active. now rewrite (proj1 Hkept).
    + exact (scalar_board_clock_filters_preserved s final Hfinal_controls Hzero).
    + exact (scalar_board_silent_schedule_preserves_misa board sys sys_final Hschedule Hmisa).
  - exact Hfinal_controls.
Qed.

Theorem scalar_exact_board_optional_redirect_write_from_fetch `{FloatOps} ram_size sys h s step_no
    (len : Z) (raw : word32) (source_insn : Instr) (sail_insn : ST.instruction)
    fetch_result rd value redirect tlb' ic txns :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let next_pc := match redirect with
    | Some target => target
    | None => bv_add_Z (hart_pc h) len
    end in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_write := write_xreg h_read rd value in
  let retired := retire_to h_write next_pc in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  (R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_exact_board_sv39_controls ram_size sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk len raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) fetch_result (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  (forall sampled fetched result td tf te,
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) ->
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) td ->
    sail_run handle (Sail.fetch tt) (sampled, mem) fetch_result (fetched, mem) tf ->
    sail_run handle (Sail.execute sail_insn)
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) len), mem)
      Sail.RETIRE_SUCCESS (result, mem) te ->
    exists info tr, sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) (ST.Step_Execute (Sail.RETIRE_SUCCESS, info)) (result, mem) tr) ->
  (forall body, R_hart h_read body ->
    sail_nextpc body = bv_add_Z (hart_pc h) len ->
    ST.register_lookup sail_r_misa body = ST.register_lookup sail_r_misa s ->
    bv_bit (hart_pc h) 0 = false ->
    exists trace, sail_run handle (Sail.execute sail_insn)
      (body, mem) Sail.RETIRE_SUCCESS
      (sail_xwrite (match redirect with
        | Some target => put_sail_nextpc body target
        | None => body
        end) rd value, mem) trace) ->
  (fetch_instr_direct cfg h txns (FetchOk len raw (Some source_insn) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired) ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary ram_size sys_final h_final final.
Proof.
  intros board cfg irqs mtime rom ram s_irq sampled handle mem bus cs priv next_pc h_read h_write
    retired h_final sys_final Hboundary Hwait Hnone Hfetch_opcode Hactive_opcode
    Hexecute_opcode Hsource_step Htrace_success.
  destruct (scalar_exact_board_optional_redirect_write_from_fetch_with_controls ram_size sys h s step_no
    len raw source_insn sail_insn fetch_result rd value redirect tlb' ic txns Hboundary Hwait Hnone
    Hfetch_opcode Hactive_opcode Hexecute_opcode Hsource_step Htrace_success)
    as (final & trace & Hmain & Hrun & Hobserve & Hclock & Hnext & _).
  exists final, trace.
  exact (conj Hmain (conj Hrun (conj Hobserve (conj Hclock Hnext)))).
Qed.

(** The unconditional redirect keeps the same interface used by jump-and-link. *)
Definition scalar_exact_board_redirect_write_from_fetch `{FloatOps} ram_size sys h s step_no
    len raw source_insn sail_insn fetch_result rd value next_pc tlb' ic txns :=
  scalar_exact_board_optional_redirect_write_from_fetch ram_size sys h s step_no
    len raw source_insn sail_insn fetch_result rd value (Some next_pc) tlb' ic txns.

(** The same raw encoding fixes the source instruction, generated instruction,
    link destination and the source-computed target. *)
Inductive scalar_exact_board_jump_encoding (h : HartState) :
    word32 -> Instr -> ST.instruction -> reg_id -> word64 -> Prop :=
| ScalarExactBoardJal (imm20 : bv 20) rd :
    let imm := bv_concat 21 imm20 (Z_to_bv 1 0) in
    scalar_exact_board_jump_encoding h (encode_jal imm20 rd)
      (I_JAL rd (sext64 imm)) (ST.JAL (imm, ST.Regidx rd)) rd (jump_target h imm)
| ScalarExactBoardJalr (imm : bv 12) rs1 rd :
    scalar_exact_board_jump_encoding h (encode_jalr imm rs1 rd)
      (I_JALR rd rs1 (sext64 imm)) (ST.JALR (imm, ST.Regidx rs1, ST.Regidx rd))
      rd (jalr_target h rs1 imm).

Theorem scalar_exact_board_jump_from_matched_fetch_with_controls `{FloatOps}
    ram_size sys h s step_no raw source_insn sail_insn rd next_pc tlb' ic txns :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let link := bv_add_Z (hart_pc h) 4 in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_final := set_sbuf (retire_to (write_xreg h_read rd link) next_pc) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_exact_board_jump_encoding h raw source_insn sail_insn rd next_pc ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb' ic) ->
  bus_txns_step bus txns ram ram ->
  (exists fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary ram_size sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime ram mem handle bus sampled link h_read h_final sys_final
    Hboundary Hwait Hnone Hencoding Hsource Hbus Hfetch Htrace.
  pose proof (scalar_exact_board_boundary_misa sys h s ram_size Hboundary) as Hmisa.
  assert (HC : sail_misa_c_enabled s).
  { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa s) = Z_to_bv 1 1).
    rewrite Hmisa. apply bv_eq. reflexivity. }
  assert (Hsource_decode : decode32 raw = Some source_insn).
  { destruct Hencoding as [imm20 dst|imm rs1 dst].
    - exact (proj1 (jump_decode_agrees_jal imm20 dst)).
    - exact (proj1 (jump_decode_agrees_jalr imm rs1 dst)). }
  assert (Hdecode : forall fetched,
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched sail_insn fetched trace).
  { intros fetched _. exists []. destruct Hencoding as [imm20 dst|imm rs1 dst].
    - rewrite (proj2 (jump_decode_agrees_jal imm20 dst)). constructor.
    - rewrite (proj2 (jump_decode_agrees_jalr imm rs1 dst)). constructor. }
  assert (Hkind :
    (exists imm, source_insn = I_JAL rd imm /\ next_pc = bv_add (hart_pc h) imm) \/
    (exists rs1 imm, source_insn = I_JALR rd rs1 imm /\
      next_pc = bv_and (bv_add (read_xreg h rs1) imm) (bv_not (Z_to_bv 64 1)))).
  { destruct Hencoding as [imm20 dst|imm rs1 dst].
    - left. eexists. split; reflexivity.
    - right. do 2 eexists. split; reflexivity. }
  refine (scalar_exact_board_optional_redirect_write_from_fetch_with_controls ram_size sys h s step_no 4 raw
    source_insn sail_insn (ST.F_Base raw) rd link (Some next_pc) tlb' ic txns Hboundary Hwait Hnone
    _ _ _ _ Htrace).
  - intros _ _ _ _. rewrite Hsource_decode in Hsource.
    exact (conj Hsource (conj Hbus Hfetch)).
  - intros ss fetched result td tf te _ Hdecode_misa Hlanding Hdispatch Hgenerated Hexec.
    exact (scalar_sail_base_write_active board mem s ss fetched result step_no raw sail_insn td tf te
      Hdecode Hdecode_misa Hlanding Hdispatch Hgenerated Hexec).
  - intros body Hrel Hlink Hbody_misa Heven.
    destruct Hencoding as [imm20 dst|imm rs1 dst].
    + exact (ScalarAccessBoardJal.scalar_sail_jal_run_matching_target board mem h_read body s imm20 dst
        Hrel Hlink Hbody_misa Heven (or_intror HC)).
    + exact (ScalarAccessBoardJalr.scalar_sail_jalr_run_matching_target board mem h_read body s imm rs1 dst
        Hrel Hlink Hbody_misa (or_intror HC)).
  - intro Hfetch_instr. eapply StepUsing_Jump with (ins := source_insn) (rd := rd).
    + exact Hwait.
    + exact Hnone.
    + exact Hfetch_instr.
    + exact Hkind.
Qed.

Theorem scalar_exact_board_jump_from_matched_fetch `{FloatOps}
    ram_size sys h s step_no raw source_insn sail_insn rd next_pc tlb' ic txns :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let link := bv_add_Z (hart_pc h) 4 in
  let h_read := set_icache (set_tlb h tlb') ic in
  let h_final := set_sbuf (retire_to (write_xreg h_read rd link) next_pc) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_exact_board_jump_encoding h raw source_insn sail_insn rd next_pc ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb' ic) ->
  bus_txns_step bus txns ram ram ->
  (exists fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary ram_size sys_final h_final final.
Proof.
  intros board cfg irqs mtime ram mem handle bus sampled link h_read h_final sys_final
    Hboundary Hwait Hnone Hencoding Hsource Hbus Hfetch Htrace.
  destruct (scalar_exact_board_jump_from_matched_fetch_with_controls ram_size sys h s step_no
    raw source_insn sail_insn rd next_pc tlb' ic txns Hboundary Hwait Hnone Hencoding
    Hsource Hbus Hfetch Htrace) as (final & trace & Hsource_macro & Hrun & Hobserve & Hclock & Hnext & _).
  exists final, trace.
  exact (conj Hsource_macro (conj Hrun (conj Hobserve (conj Hclock Hnext)))).
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_jump_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw fetched trace,
    ((exists imm20 rd, raw = encode_jal imm20 rd) \/
     (exists imm rs1 rd, raw = encode_jalr imm rs1 rd)) /\
    sail_run handle (Sail.fetch tt)
      (sampled, mem) (ST.F_Base raw) (fetched, mem) trace).

Theorem scalar_exact_board_jump_round `{FloatOps} initial_ram disk sectors i sys h s :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_jump_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hdispatch & raw & actual_fetched & actual_trace & Hword & Hactual).
  assert (Hencoded : exists source_insn sail_insn rd next_pc,
      scalar_exact_board_jump_encoding h raw source_insn sail_insn rd next_pc).
  { destruct Hword as [(imm20 & rd & ->)|(imm & rs1 & rd & ->)].
    - do 4 eexists. exact (ScalarExactBoardJal h imm20 rd).
    - do 4 eexists. exact (ScalarExactBoardJalr h imm rs1 rd). }
  destruct Hencoded as (source_insn & sail_insn & rd & next_pc & Hencoding).
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
  assert (Hwait : hart_wait h = false).
  { exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive). }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  pose proof Hreach as Hprofile. unfold scalar_board_reset_sys in Hprofile.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys h Hprofile Hlookup) as (_ & Hpaging & Hsatp & _ & Hpmp).
  destruct (reachable_board_current_pc_bit0_clear board ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys eq_refl Hprofile) as [_ Hpc].
  pose proof (scalar_pc_half_alignment_of_bit0_clear (hart_pc h) (Hpc 0%nat h Hlookup)) as Haligned.
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hpmp Hcoherent Haligned)
    as (txns & source & result & tlb & fetched & canonical & Htrace & Hmatch).
  unfold scalar_exact_board_fetch_match in Hmatch.
  destruct Hmatch as (Hsource & Hbus & Hagree & Hcanonical & _ & Hfetched_cache & Hframe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical Hactual) as (Hresult & _ & _).
  rewrite Hresult in Hagree, Hcanonical. inversion Hagree; subst.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
    Hcoherent Hsource Hbus) as [Hicache _].
  destruct (scalar_exact_board_jump_from_matched_fetch 0x80000000 sys h s (input_step_no i)
    raw source_insn sail_insn rd next_pc tlb ic txns Hboundary Hwait Hnone Hencoding Hsource Hbus
    (ex_intro _ fetched (ex_intro _ canonical (conj Hcanonical (conj Hfetched_cache Hframe))))
    Htrace) as (final & trace & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (h' := set_sbuf (retire_to (write_xreg h_read rd (bv_add_Z (hart_pc h) 4)) next_pc) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
Qed.
