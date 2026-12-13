(** * FENCE.I and checked FENCE encodings at the exact-PMA board boundary *)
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
  PmpEquiv PmpAddressPreservation ScalarAccessBoardInitialBare ICacheBoundary
  ScalarAccessBoardFenceI ScalarAccessBoardFenceRw ScalarAccessBoardDispatchFence
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardClockProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaDispatchStoreProtection.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import LrScEquiv WfiBoundary.

Import ListNotations.
Open Scope Z_scope.

Local Theorem scalar_exact_board_fence_retire_from_fetch `{FloatOps}
    (word : word32) (source_insn : Instr) (sail_insn : ST.instruction)
    (decode_sail : Sail.ext_decode word = ST.returnM sail_insn)
    (execute_fence : forall board s mem, exists trace,
      sail_run (sail_scalar_physical_effects board) (Sail.execute sail_insn)
        (s, mem) Sail.RETIRE_SUCCESS (s, mem) trace)
    sys h s step_no tlb' ic result_ic txns fetched tf :
  let board := sail_rva20s64_board_config 0x80000000 in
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
  let h_read := set_icache (set_tlb h tlb') result_ic in
  let retired := retire_to h_read (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h sampled rom ram txns
    (FetchOk 4 word (Some source_insn) tlb' ic) (ST.F_Base word) tlb' fetched tf ->
  (fetch_instr_direct cfg h txns (FetchOk 4 word (Some source_insn) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired) ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram s_irq sampled handle mem bus cs priv h_read
    retired h_final sys_final Hboundary Hwait Hnone Hmatch Hsource_step Htrace_success.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_value.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware
    Hwaiting Hreservation Hzero Hmisa Hmhartid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa_value; reflexivity).
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { unfold s_irq. destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq (ST.register_lookup sail_priv_reg s_irq)
    Hzero_irq) as [Hcy Hir].
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  destruct Hmatch as (Hsource_fetch & Hbus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  set (final := tick_clock_state (successful_try_step_state body)).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched body tlb' result_ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & Hnext & Hbody_frame).
  destruct (execute_fence board body mem) as (te & Hexecute).
  assert (Hdecode_misa : ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s).
  { rewrite (Hframe sail_r_misa) by discriminate. unfold sampled, s_irq.
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. }
  assert (Hdecode : forall sd,
    ST.register_lookup sail_r_misa sd = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode word)
      sd sail_insn sd trace).
  { intros sd _. rewrite decode_sail. eexists. constructor. }
  destruct (scalar_sail_base_write_active board mem s sampled fetched body step_no
    word sail_insn td tf te Hdecode Hdecode_misa Hlanding Hdispatch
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
    exact (scalar_sail_board_ram_trace_routes 0x80000000). }
  assert (Hdevices_final : R_sail_board_devices sys_final final).
  { apply (scalar_successful_postlude_ticks_board_devices sys).
    eapply scalar_fetch_data_preserves_board_devices with (s := s) (fetched := fetched);
      [exact Hframe | intros; reflexivity | exact Hdev]. }
  assert (Htlb_final : hart_tlb h_final = tlb') by reflexivity.
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. apply scalar_ram_store_clock_preserves_direct_cache.
    apply (scalar_direct_cache_lookup_frame tlb' fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin. unfold final. rewrite (scalar_board_controls_through_clock _ r Hin).
    eapply scalar_board_controls_through_translation; [exact Hframe | intros; reflexivity | exact Hin]. }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr h_final) final).
  { unfold h_final, retired, h_read, retire_to. cbn [set_sbuf set_pc set_csr hart_csr].
    eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [reflexivity|reflexivity| |].
    - unfold final, sail_mip_raw, r_mip, body, put_sail_nextpc.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite register_lookup_set_other, Hframe by (reflexivity || discriminate).
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final h_final final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s
      h_final final ram trace Hschedule Hmacro eq_refl Hrelated_final Hdevices_final Hfinal_cache
      Hfinal_controls Hfinal_mip). }
  assert (Hclocked : scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final).
  { now apply scalar_board_clocked_macro_from_controls. }
  assert (Hfinal_reservation : R_sail_reservation (hart_reservation h_final) final).
  { unfold R_sail_reservation in Hreservation |- *.
    change (hart_reservation h_final) with (hart_reservation h).
    unfold final, body, put_sail_nextpc.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other,
      register_lookup_set_other, Hframe by (reflexivity || discriminate).
    unfold sampled, s_irq.
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. }
  assert (Hfinal_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
  { unfold final, body, put_sail_nextpc.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other,
      register_lookup_set_other, Hframe by (reflexivity || discriminate).
    unfold sampled, s_irq.
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. }
  exists final, trace. split; [exact Hmain|]. split; [exact Hmacro|].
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
  - apply R_wfi_boundary_active. exact Hwait.
  - exact (scalar_board_clock_filters_preserved s final Hfinal_controls Hzero).
  - exact (scalar_board_silent_schedule_preserves_misa board sys sys_final Hschedule Hmisa).
Qed.

(** FENCE.I discards all cached instruction bytes. Ordinary fences keep
    the cache populated by their fetch. *)
Definition scalar_exact_fence_icache (raw : word32) (ic : ICacheState) : ICacheState :=
  match decode32 raw with
  | Some I_FenceI => ∅
  | _ => ic
  end.

Theorem scalar_exact_board_dispatch_base_fence_with_controls `{FloatOps}
    sys h s step_no raw tlb ic txns fetched t_fetch :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let result_ic := scalar_exact_fence_icache raw ic in
  let h_read := set_icache (set_tlb h tlb) result_ic in
  let h_final := set_sbuf (retire_to h_read (bv_add_Z (hart_pc h) 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_base_fence_encoding raw ->
  scalar_exact_board_fetch_match h sampled rom ram txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  icache_byte_matches_ram ram (hart_icache h) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final) /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram sampled handle mem bus result_ic h_read h_final sys_final
    Hboundary Hwait Hnone Hencoding Hfetch Htrace Hcoherent.
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  assert (Hcache : icache_byte_matches_ram ram result_ic).
  { unfold result_ic, scalar_exact_fence_icache.
    pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache
      0x80000000 h ram txns 4 raw (decode32 raw) tlb ic ram ltac:(lia)
      Hcoherent (proj1 Hfetch) (proj1 (proj2 Hfetch)))) as Hfetched_cache.
    destruct Hencoding.
    - rewrite scalar_fencei_decode_source. apply icache_byte_matches_ram_empty.
    - rewrite scalar_fence_rw_decode_source. exact Hfetched_cache.
    - rewrite scalar_fence_tso_decode_source. exact Hfetched_cache. }
  assert (Hresult :
    exists final trace,
      hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
        (mkHartMacroObservation HRetired txns) h_final ram /\
      sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
      sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
      scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
      R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
      scalar_board_controls_preserved s final).
  { destruct Hencoding.
    - rewrite scalar_fencei_decode_source in Hfetch.
      refine (scalar_exact_board_fence_retire_from_fetch scalar_fencei_word I_FenceI
        scalar_fencei_sail scalar_fencei_decode_sail _ sys h s step_no tlb ic result_ic
        txns fetched t_fetch Hboundary Hwait Hnone Hfetch _ Htrace).
      + intros. eexists. apply sail_scalar_execute_fencei.
      + intro Hsource. unfold result_ic, scalar_exact_fence_icache. rewrite scalar_fencei_decode_source.
        eapply StepUsing_FenceI; eassumption.
    - rewrite scalar_fence_rw_decode_source in Hfetch.
      refine (scalar_exact_board_fence_retire_from_fetch scalar_fence_rw_word scalar_fence_rw_source
        scalar_fence_rw_sail scalar_fence_rw_decode_sail _ sys h s step_no tlb ic result_ic
        txns fetched t_fetch Hboundary Hwait Hnone Hfetch _ Htrace).
      + intros b r m. destruct (sail_scalar_execute_fence_rw b r m) as (trace & Hrun & _).
        now exists trace.
      + intro Hsource. unfold result_ic, scalar_exact_fence_icache.
        rewrite scalar_fence_rw_decode_source.
        eapply StepUsing_Fence; [exact Hwait|exact Hnone|exact Hsource|now right].
    - rewrite scalar_fence_tso_decode_source in Hfetch.
      refine (scalar_exact_board_fence_retire_from_fetch scalar_fence_tso_word _
        (ST.FENCE_TSO tt) scalar_fence_tso_decode_sail _ sys h s step_no tlb ic result_ic
        txns fetched t_fetch Hboundary Hwait Hnone Hfetch _ Htrace).
      + intros. eexists. apply sail_scalar_execute_fence_tso.
      + intro Hsource. unfold result_ic, scalar_exact_fence_icache.
        rewrite scalar_fence_tso_decode_source.
        eapply StepUsing_Fence; [exact Hwait|exact Hnone|exact Hsource|now right]. }
  destruct Hresult as (final & trace & Hmain & Hrun & Houtcome & Hclocked & Hexact & Hcontrols).
  exists final, trace.
  exact (conj Hmain (conj Hrun (conj Houtcome (conj Hclocked (conj Hexact (conj Hcache Hcontrols)))))).
Qed.

Theorem scalar_exact_board_dispatch_base_fence `{FloatOps}
    sys h s step_no raw tlb ic txns fetched t_fetch :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let result_ic := scalar_exact_fence_icache raw ic in
  let h_read := set_icache (set_tlb h tlb) result_ic in
  let h_final := set_sbuf (retire_to h_read (bv_add_Z (hart_pc h) 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_base_fence_encoding raw ->
  scalar_exact_board_fetch_match h sampled rom ram txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  icache_byte_matches_ram ram (hart_icache h) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final).
Proof.
  intros board cfg irqs mtime rom ram sampled handle mem bus result_ic h_read h_final sys_final
    Hboundary Hwait Hnone Hencoding Hfetch Htrace Hcoherent.
  destruct (scalar_exact_board_dispatch_base_fence_with_controls sys h s step_no
    raw tlb ic txns fetched t_fetch Hboundary Hwait Hnone Hencoding Hfetch Htrace Hcoherent)
    as (final & trace & Hmain & Hrun & Houtcome & Hclocked & Hexact & Hcache & _).
  exists final, trace.
  exact (conj Hmain (conj Hrun (conj Houtcome (conj Hclocked (conj Hexact Hcache))))).
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_fence_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw fetched trace,
    scalar_base_fence_encoding raw /\
    sail_run handle (Sail.fetch tt)
      (sampled, mem) (ST.F_Base raw) (fetched, mem) trace).

Theorem scalar_exact_board_fence_round `{FloatOps} initial_ram disk sectors i sys h s :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_fence_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hdispatch & raw & fetched & fetch_trace & Hencoding & Hactual).
  assert (Hwait : hart_wait h = false).
  { exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive). }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched fetch_trace
    Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & _).
  destruct (scalar_exact_board_dispatch_base_fence sys h s (input_step_no i) raw tlb ic txns fetched fetch_trace
    Hboundary Hwait Hnone Hencoding Hmatch Htrace Hcoherent)
    as (final & trace & _ & Hrun & _ & Hclocked & Hexact & Hcache).
  set (h' := set_sbuf (retire_to (set_icache (set_tlb h tlb) (scalar_exact_fence_icache raw ic))
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  destruct Hclocked as [[Hsource _ _] _].
  exists sys', h', final, trace. split; [exact Hsource|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - exact (conj Hcache Hexact).
Qed.
