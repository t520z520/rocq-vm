(** * Exact-PMA retirement and replay of SFENCE.VMA *)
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
  Sv39EquivTlbFlush Sv39EquivSfenceHandler Sv39EquivSfenceExec
  ScalarAccessDirectTlbFlush ScalarAccessBoardSfenceAll.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import SailRunDeterminism MacroSchedule ICacheBoundary
  ScalarAccessBoardSfenceSelected ScalarAccessSfenceAllDecode
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardInitialBare ScalarAccessBoardReachableProfile
  ScalarAccessBoardReachableFetch BoardCurrentPcAlignment JumpAlignment LrScEquiv WfiBoundary
  MachineRegisterEquiv.
From RocqVMProofs.SailEquiv Require ActualResetRHart.
Import ListNotations.
Open Scope Z_scope.

(** A zero register number omits a selector. A nonzero register chooses
    its value, including zero, and an explicit VA must be canonical. *)
Theorem scalar_exact_board_sfence_selected_from_fetch_with_controls `{FloatOps} ram_size sys h s step_no
    (raw : word32) (rs1 rs2 : reg_id) tlb' ic txns :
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
  let va := sfence_va_selector h rs1 in
  let asid := sfence_asid_selector h rs2 in
  let filtered := sfence_vma_filter va asid tlb' in
  let h_read := set_icache (set_tlb h filtered) ic in
  let retired := retire_to h_read (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_sfence_allowed h ->
  (forall addr, va = Some addr -> sv39_va_canonical addr = true) ->
  (forall sd,
    ST.register_lookup sail_r_misa sd = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      sd (scalar_sfence_selected_sail rs1 rs2) sd trace) ->
  (fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (I_SFenceVMA rs1 rs2)) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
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
  intros board cfg irqs mtime rom ram s_irq sampled handle mem bus cs priv va asid filtered h_read
    retired h_final sys_final Hboundary Hwait Hnone Hallowed Hcanonical Hdecode
    Hfetch_opcode Htrace_success.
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
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  destruct Hfetch_opcode
    as (Hsource_fetch & Hbus & fetched & tf & Hfetch & Hfetched_cache & Hframe).
  set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  set (body := sail_sv39_flush_regs asid va entry).
  set (final := tick_clock_state (successful_try_step_state body)).
  assert (Hflush_frame : forall r, r <> sail_tlb_reg ->
    ST.register_lookup r body = ST.register_lookup r entry).
  { intros r Hneq. unfold body. now apply sail_sv39_flush_regs_frame. }
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched body filtered ic
    Hirq_rel Hframe Hflush_frame) as (Hentry & Hlanding & Hbody & Hnext & Hbody_frame).
  destruct (sail_scalar_execute_sfence_selected board h entry mem rs1 rs2 Hentry Hallowed) as (te & Hexecute).
  assert (Hdecode_misa : ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s).
  { etransitivity; [exact (Hframe sail_r_misa ltac:(discriminate)) |].
    unfold sampled, s_irq.
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. }
  destruct (scalar_sail_base_write_active board mem s sampled fetched body step_no
    raw (scalar_sfence_selected_sail rs1 rs2) td tf te Hdecode Hdecode_misa Hlanding Hdispatch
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
    - apply LabeledBoundaryBus.
      exact (scalar_sfence_selected_source_retires cfg irqs mtime h raw rs1 rs2 tlb' ic txns
        Hwait Hnone Hsource_fetch Hallowed Hbuffer).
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
  assert (Htlb_final : hart_tlb h_final = filtered) by reflexivity.
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. apply scalar_ram_store_clock_preserves_direct_cache.
    assert (Hentry_cache : R_scalar_direct_translation_cache tlb' entry).
    { apply (scalar_direct_cache_lookup_frame tlb' fetched); [|exact Hfetched_cache].
      unfold entry, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
    exact (scalar_direct_cache_flush_preserves_relation asid va tlb' entry Hcanonical Hentry_cache). }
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
  assert (Hregisters_final : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_beq r sail_pc_reg = false ->
    ST.register_beq r sail_minstret_reg = false ->
    ST.register_beq r SailPostlude.sail_written_event_index_reg = false ->
    ST.register_beq r sail_mtime_reg = false ->
    ST.register_beq r sail_mcycle_reg = false ->
    ST.register_lookup r final = ST.register_lookup r s).
  { intros r Htlb Hnextpc Hminstret_incr Hmip_reg Hpc Hminstret Hevent Hmtime Hmcycle.
    unfold final. rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by assumption.
    rewrite Hflush_frame by exact Htlb. unfold entry, put_sail_nextpc.
    rewrite register_lookup_set_other, Hframe by assumption.
    unfold sampled, s_irq.
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by assumption. }
  assert (Hreservation_final : R_sail_reservation (hart_reservation h_final) final).
  { change (R_sail_reservation (hart_reservation h) final).
    unfold R_sail_reservation in Hreservation |- *.
    rewrite Hregisters_final by (reflexivity || discriminate). exact Hreservation. }
  assert (Hid_final : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
  { rewrite Hregisters_final by (reflexivity || discriminate). exact Hmhartid. }
  assert (Hclocked : scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final).
  { exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hexecution Hfinal_controls). }
  exists final, trace. split; [exact Hmain|]. split; [exact Hmacro|]. split; [exact Houtcome|].
  split; [exact Hclocked|].
  split; [|exact Hfinal_controls].
  constructor; try assumption.
  - intros hid Hhid.
    change (<[0%nat := h_final]> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  - change (<[0%nat := h_final]> (sys_harts sys) !! 0%nat = Some h_final). apply lookup_insert_eq.
  - reflexivity.
  - eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hfinal_controls.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto.
  - apply R_wfi_boundary_active. exact Hwait.
  - exact (scalar_board_clock_filters_preserved s final Hfinal_controls Hzero).
  - exact (scalar_board_silent_schedule_preserves_misa board sys sys_final Hschedule Hmisa).
Qed.

Theorem scalar_exact_board_sfence_selected_from_fetch `{FloatOps} ram_size sys h s step_no
    (raw : word32) (rs1 rs2 : reg_id) tlb' ic txns :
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
  let va := sfence_va_selector h rs1 in
  let asid := sfence_asid_selector h rs2 in
  let filtered := sfence_vma_filter va asid tlb' in
  let h_read := set_icache (set_tlb h filtered) ic in
  let retired := retire_to h_read (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_sfence_allowed h ->
  (forall addr, va = Some addr -> sv39_va_canonical addr = true) ->
  (forall sd,
    ST.register_lookup sail_r_misa sd = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      sd (scalar_sfence_selected_sail rs1 rs2) sd trace) ->
  (fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (I_SFenceVMA rs1 rs2)) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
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
  intros board cfg irqs mtime rom ram s_irq sampled handle mem bus cs priv va asid filtered h_read
    retired h_final sys_final Hboundary Hwait Hnone Hallowed Hcanonical Hdecode
    Hfetch_opcode Htrace_success.
  destruct (scalar_exact_board_sfence_selected_from_fetch_with_controls ram_size sys h s step_no
    raw rs1 rs2 tlb' ic txns Hboundary Hwait Hnone Hallowed Hcanonical Hdecode
    Hfetch_opcode Htrace_success) as (final & trace & Hmain & Hrun & Hobserve & Hclock & Hnext & _).
  exists final, trace.
  exact (conj Hmain (conj Hrun (conj Hobserve (conj Hclock Hnext)))).
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_sfence_permitted s : Prop :=
  let priv := ST.register_lookup sail_priv_reg s in
  priv = ST.Machine \/ (priv = ST.Supervisor /\
    bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) mstatus_TVM_bit = false).

Local Lemma scalar_exact_board_sfence_permission_reflect h s :
  R_hart h s -> scalar_exact_board_sfence_permitted s -> scalar_sfence_allowed h.
Proof.
  intro Hrelated.
  pose proof (R_hart_privilege h s Hrelated) as Hpriv.
  change (ST.register_lookup sail_priv_reg s = sail_privilege_of (hart_priv h)) in Hpriv.
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs h s Hrelated)) as Hstatus.
  unfold scalar_exact_board_sfence_permitted, scalar_sfence_allowed.
  rewrite Hpriv, Hstatus. destruct (hart_priv h); cbn; intuition discriminate.
Qed.

Definition scalar_exact_board_sfence_all_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem)
      (ST.F_Base scalar_sfence_all_word) (fetched, mem) trace /\
    scalar_exact_board_sfence_permitted s).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_sfence_all_round i sys h s :
  related sys h s ->
  scalar_exact_board_sfence_all_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hdispatch & actual_fetched & actual_trace & Hactual & Hperm).
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hwait : hart_wait h = false).
  { exact (proj2 (proj2 (R_hart_wait h s Hhart)) Hactive). }
  pose proof (scalar_exact_board_sfence_permission_reflect h s Hhart Hperm) as Hallowed.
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
  destruct Hmatch as (Hsource & Hbus & Hagree & Hcanonical & _ & Hfetched_cache & Hframe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical Hactual) as (Hresult & _ & _).
  rewrite Hresult in Hagree, Hcanonical. inversion Hagree; subst.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 scalar_sfence_all_word _ tlb ic (sys_ram sys) ltac:(lia)
    Hcoherent Hsource Hbus) as [Hicache _].
  rewrite scalar_sfence_all_decode_source in Hsource.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  destruct (scalar_exact_board_sfence_selected_from_fetch 0x80000000 sys h s (input_step_no i)
    scalar_sfence_all_word scalar_sfence_all_zero scalar_sfence_all_zero tlb ic txns
    Hboundary Hwait Hnone Hallowed
    ltac:(intros addr Hselector; change (None = Some addr) in Hselector; discriminate)
    ltac:(intros sd Hsd; apply sail_scalar_sfence_all_decode_runs; now rewrite Hsd, Hmisa)
    ltac:(split; [exact Hsource|]; split; [exact Hbus|];
      exists fetched, canonical; exact (conj Hcanonical (conj Hfetched_cache Hframe)))
    Htrace) as (final & trace & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
  set (filtered := sfence_vma_filter (sfence_va_selector h scalar_sfence_all_zero)
    (sfence_asid_selector h scalar_sfence_all_zero) tlb).
  set (h' := set_sbuf (retire_to (set_icache (set_tlb h filtered) ic)
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - exact (conj Hicache Hexact).
Qed.

End Replay.
