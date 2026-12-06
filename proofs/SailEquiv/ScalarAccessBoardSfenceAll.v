(** * SFENCE.VMA x0, x0 retires after a matched base fetch on the Sail board *)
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
  ScalarAccessFetchDataFrame ScalarAccessCounterGates ScalarAccessBoardIntWrite ScalarAccessBoardBareFetch PrivEquiv_MretSretMacro
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  Sv39EquivTlbFlush Sv39EquivSfenceHandler Sv39EquivSfenceExec Sv39EquivSfence
  ScalarAccessDirectTlbFlush.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import LrScEquiv WfiBoundary.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_sfence_all_word : word32 := Z_to_bv 32 0x12000073.

Definition scalar_sfence_all_zero : reg_id := Z_to_bv 5 0.

Definition scalar_sfence_all_source : Instr :=
  I_SFenceVMA scalar_sfence_all_zero scalar_sfence_all_zero.

Definition scalar_sfence_all_sail : ST.instruction :=
  ST.SFENCE_VMA (ST.Regidx scalar_sfence_all_zero, ST.Regidx scalar_sfence_all_zero).

Definition scalar_sfence_allowed (h : HartState) : Prop :=
  hart_priv h = PrivM \/
  (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TVM_bit = false).

Lemma scalar_sfence_all_decode_source : decode32 scalar_sfence_all_word = Some scalar_sfence_all_source.
Proof. vm_compute. f_equal. f_equal; apply bv_eq; reflexivity. Qed.

(** Lift the already checked S-stage execution through the actual board
    handler. Both memory images stay fixed and the generated TLB is flushed. *)
Lemma sail_scalar_execute_sfence_all board h s mem :
  R_hart h s ->
  scalar_sfence_allowed h ->
  exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.execute scalar_sfence_all_sail) (s, mem) Sail.RETIRE_SUCCESS
    (sail_sv39_flush_regs None None s, mem) tr.
Proof.
  intros Hrel Hallowed.
  destruct (sail_sv39_flush_sfence_handler_run None None s) as (tf & Hflush).
  destruct (sail_execute_sfence_vma_from_flush h s (sail_sv39_flush_regs None None s)
    scalar_sfence_all_zero scalar_sfence_all_zero tf Hrel Hallowed Hflush) as (tr & Hrun).
  exists tr. eapply (sail_run_embed sfence_handler (sail_scalar_physical_effects board)
    (fun regs => (regs, mem))); [|exact Hrun].
  intros T oc sr value sr' Hstep.
  destruct oc; cbn [sfence_handler reject_effects] in Hstep; try discriminate.
  - inversion Hstep. reflexivity.
  - destruct (ST.register_beq reg sail_tlb_reg); inversion Hstep. reflexivity.
  - inversion Hstep. reflexivity.
Qed.

Lemma scalar_sfence_all_source_retires `{FloatOps} cfg irqs mtime h tlb ic txns :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 scalar_sfence_all_word (Some scalar_sfence_all_source) tlb ic) ->
  scalar_sfence_allowed h ->
  hart_sbuf h = [] ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (set_icache (set_tlb h ∅) ic) (bv_add_Z (hart_pc h) 4)).
Proof.
  intros Hwait Hnone Hfetch Hallowed Hempty.
  assert (Hstep : hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (set_icache (set_tlb h (sfence_vma_filter None None tlb)) ic)
      (bv_add_Z (hart_pc h) 4))).
  { eapply StepUsing_SFenceVMA with (rs1 := scalar_sfence_all_zero) (rs2 := scalar_sfence_all_zero);
      eassumption. }
  now rewrite sv39_sfence_all_filter_empty in Hstep.
Qed.

(** The source retains its fetched I-cache and invalidates the entire S-stage
    TLB. The generated decoder certificate includes any reads at fetch time. *)
Theorem scalar_sail_board_sfence_all_macro_from_fetch `{FloatOps} ram_size sys h s step_no
    tlb' ic txns :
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
  let h_read := set_icache (set_tlb h ∅) ic in
  let retired := retire_to h_read (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_sfence_allowed h ->
  (forall sd,
    ST.register_lookup sail_r_misa sd = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode scalar_sfence_all_word)
      sd scalar_sfence_all_sail sd trace) ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchOk 4 scalar_sfence_all_word (Some scalar_sfence_all_source) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base scalar_sfence_all_word) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final /\
    scalar_board_controls_preserved s final /\
    R_wfi_boundary h_final final /\
    (R_sail_reservation (hart_reservation h) s -> R_sail_reservation (hart_reservation h_final) final).
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv h_read
    retired h_final sys_final Hboundary HS Hwait Hnone Hallowed Hdecode Hfetch_opcode Htrace_success Hcy Hir.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware].
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  set (sampled := sample_retirement_state s_irq).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  pose proof (scalar_board_controls_through_irq_sample s) as Hsample_frame.
  assert (Hsample_cache : R_scalar_direct_translation_cache (hart_tlb h) sampled).
  { apply (scalar_direct_cache_lookup_frame (hart_tlb h) s); [|exact Hcache].
    unfold sampled. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  destruct (Hfetch_opcode sampled Hsample Hsample_cache
    (scalar_board_sv39_controls_frame s sampled Hsample_frame Hcontrols))
    as (Hsource_fetch & Hbus & fetched & tf & Hfetch & Hfetched_cache & Hframe).
  set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  set (body := sail_sv39_flush_regs None None entry).
  set (final := tick_clock_state (successful_try_step_state body)).
  assert (Hflush_frame : forall r, r <> sail_tlb_reg ->
    ST.register_lookup r body = ST.register_lookup r entry).
  { intros r Hneq. unfold body. now apply sail_sv39_flush_regs_frame. }
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched body ∅ ic
    Hirq_rel Hframe Hflush_frame) as (Hentry & Hlanding & Hbody & Hnext & Hbody_frame).
  destruct (sail_scalar_execute_sfence_all board h entry mem Hentry Hallowed) as (te & Hexecute).
  assert (Hdecode_misa : ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s).
  { etransitivity; [exact (Hframe sail_r_misa ltac:(discriminate)) |].
    unfold sampled, s_irq.
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. }
  destruct (scalar_sail_base_write_active board mem s sampled fetched body step_no
    scalar_sfence_all_word scalar_sfence_all_sail td tf te Hdecode Hdecode_misa Hlanding Hdispatch
    Hfetch Hexecute) as (info & tb & Hactive_run).
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt).
  { exact (R_hart_active h_read body Hbody Hwait). }
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hactive_irq.
  pose proof (R_hart_no_trigger_index h_read body Hbody) as Htrigger.
  destruct (sail_scalar_macro_retired_from_active board step_no false s mem s_irq body mem
    info ti tb Hirq Hactive_irq Hactive_run Hactive_body Htrigger) as (trace & Hmacro).
  assert (Houtcome : sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired).
  { eapply sail_scalar_macro_observes_active; try eassumption.
    rewrite (R_hart_active h s Hrel Hwait). reflexivity. }
  destruct (scalar_counter_gates_after_fetch_data cs s_irq body
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcy Hir Hbody_frame) as [Hcycle Hretire].
  pose proof (scalar_retire_to_hart_agrees h_read body Hbody Hcycle Hretire Htrigger) as Hfinal.
  change (R_hart (retire_to h_read (sail_nextpc body)) final) in Hfinal.
  rewrite Hnext in Hfinal.
  change (R_hart retired final) in Hfinal.
  assert (Hretired_empty : hart_sbuf retired = []).
  { exact (R_hart_sbuf_nil _ _ Hfinal). }
  assert (Hmain : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation HRetired txns) h_final ram).
  { replace txns with (txns ++ map drain_txn (hart_sbuf retired))
      by now rewrite Hretired_empty, app_nil_r.
    eapply LabeledMacro with (event := HBus txns) (h1 := retired) (b1 := ram).
    - exact Hbuffer.
    - apply LabeledBoundaryBus. eapply scalar_sfence_all_source_retires; eassumption.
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
  assert (Hdevices_final : R_sail_board_devices sys_final final).
  { apply (scalar_successful_postlude_ticks_board_devices sys).
    eapply scalar_fetch_data_preserves_board_devices with (s := s) (fetched := fetched);
      [exact Hframe | exact Hflush_frame | exact Hdev]. }
  assert (Htlb_final : hart_tlb h_final = (∅ : TlbState)) by reflexivity.
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. apply scalar_ram_store_clock_preserves_direct_cache.
    assert (Hentry_cache : R_scalar_direct_translation_cache tlb' entry).
    { apply (scalar_direct_cache_lookup_frame tlb' fetched); [|exact Hfetched_cache].
      unfold entry, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
    pose proof (scalar_direct_cache_flush_preserves_relation None None tlb' entry
      ltac:(discriminate) Hentry_cache) as Hflush_cache.
    rewrite sv39_sfence_all_filter_empty in Hflush_cache.
    exact Hflush_cache. }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin. unfold final. rewrite (scalar_board_controls_through_clock _ r Hin).
    eapply scalar_board_controls_through_translation; [exact Hframe | exact Hflush_frame | exact Hin]. }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr h_final) final).
  { unfold h_final, retired, h_read, retire_to. cbn [set_sbuf set_pc set_csr hart_csr].
    eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [reflexivity|reflexivity| |].
    - unfold final, sail_mip_raw, r_mip.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite Hflush_frame by discriminate. unfold entry, put_sail_nextpc.
      rewrite register_lookup_set_other, Hframe by (reflexivity || discriminate).
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final h_final final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s
      h_final final ram trace Hschedule Hmacro eq_refl Hrelated_final Hdevices_final Hfinal_cache
      Hfinal_controls Hfinal_mip). }
  exists final, trace. split; [exact Hmain|]. split; [exact Hmacro|]. split; [exact Houtcome|].
  split; [exact Hexecution|]. split.
  - apply (scalar_macro_execution_boundary _ _ _ _ _ _ _ _ Hexecution).
    constructor; assumption.
  - split; [exact Hfinal_controls|]. split.
    + apply R_wfi_boundary_active. exact Hwait.
    + unfold R_sail_reservation. intro Hreservation.
      change (hart_reservation h_final) with (hart_reservation h).
      unfold final. rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other,
        Hflush_frame by (reflexivity || discriminate).
      unfold entry, put_sail_nextpc.
      rewrite register_lookup_set_other, Hframe by (reflexivity || discriminate).
      unfold sampled, s_irq.
      rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
        by reflexivity. exact Hreservation.
Qed.
