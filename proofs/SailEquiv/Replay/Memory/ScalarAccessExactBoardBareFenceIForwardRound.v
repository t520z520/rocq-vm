(** Exact forward FENCE.I round for a matched Bare fetch.

    Fetch totality/matching is a callback.  The round itself supplies the
    generated FENCE.I decoder/executor evidence and returns the exact source
    endpoint plus the fetch-fault invariant consumed by a linear RAM schedule.
*)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFencePair.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFenceEndpoint.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIGeneratedDecode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIDecodeCompleteFocused.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailRunDeterminism.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import PCBridge.
From RocqVMProofs.SailEquiv Require Import SailIrqUpdate.
From RocqVMProofs.SailEquiv Require Import IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require Import Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import TryStepSuccess.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace.
From RocqVMProofs.SailEquiv Require Import BareFetch.
From RocqVMProofs.SailEquiv Require Import RamChunks.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDirectTranslationCache.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetRegisterSuccessorFetch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchCoherence.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIFieldsDecode.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import FenceEquiv.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls.

Import ListNotations.
Open Scope Z_scope.

Local Definition aligned_fence_board := sail_rva20s64_board_config 0x80000000.
Local Definition aligned_fence_cfg := board_to_platform_cfg aligned_fence_board 0.
Local Definition aligned_fence_handle := sail_scalar_physical_effects aligned_fence_board.
Local Definition aligned_fence_mem sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition aligned_fence_bus :=
  ram_bus_step (vb_ram_base aligned_fence_board) (vb_ram_size aligned_fence_board).
Local Definition aligned_fence_txns sys h := fetch32_txns (sys_ram sys) (hart_pc h).
Local Definition aligned_fence_retired h tlb :=
  set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
    (bv_add_Z (hart_pc h) 4)) [].
Local Definition aligned_fence_tick h sys :=
  scalar_source_board_tick (scalar_source_board h sys (sys_ram sys)).

Definition scalar_bare_fencei_source_ready (h : HartState) : Prop :=
  hart_wait h = false /\ hart_priv h = PrivM /\
  csr_mie (hart_csr h) = sail_zero64 /\
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)).

Local Lemma scalar_bare_fencei_decode_execute raw :
  decode32 raw = Some I_FenceI ->
  exists sail_insn,
    Sail.ext_decode raw = ST.returnM sail_insn /\
    (forall b state memory, exists run_trace,
      sail_run (sail_scalar_physical_effects b) (Sail.execute sail_insn)
        (state, memory) Sail.RETIRE_SUCCESS (state, memory) run_trace).
Proof.
  intro Hsource.
  pose proof (proj1 (scalar_fencei_source_decode_iff_fields_focused raw) Hsource)
    as Hword.
  set (imm := bv_extract 20 12 raw).
  set (rs := bv_extract 15 5 raw).
  set (rd := bv_extract 7 5 raw).
  exists (scalar_fencei_fields_instruction imm rs rd). split.
  - change (raw = scalar_fencei_fields_word imm rs rd) in Hword.
    rewrite Hword. apply scalar_fencei_generated_fields_decode.
  - intros b state memory.
    exists [SI.IEvent (SI.Barrier ST.Barrier_RISCV_i) tt].
    change (Sail.execute (scalar_fencei_fields_instruction imm rs rd)) with
      (Sail.execute_FENCEI imm (ST.Regidx rs) (ST.Regidx rd)).
    unfold Sail.execute_FENCEI, ST.Defs.sail_barrier.
    econstructor; [reflexivity | constructor].
Qed.

Theorem scalar_exact_board_bare_fencei_forward_round `{FloatOps}
    initial_ram disk sectors sys h s step_no (tlb : TlbState) (ic : ICacheState) :
  let txns := aligned_fence_txns sys h in
  let retired := aligned_fence_retired h tlb in
  let sys' := aligned_fence_tick retired sys in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_bare_fencei_source_ready h ->
  decode32 (ram_word32 (sys_ram sys) (hart_pc h)) = Some I_FenceI ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_exact_board_sv39_controls 0x80000000 sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct aligned_fence_cfg h txns
      (FetchOk 4 (ram_word32 (sys_ram sys) (hart_pc h)) (Some I_FenceI) tlb ic) /\
    bus_txns_step aligned_fence_bus txns (sys_ram sys) (sys_ram sys) /\
    exists fetched ftrace,
      sail_run aligned_fence_handle (Sail.fetch tt)
        (sampled, aligned_fence_mem sys)
        (ST.F_Base (ram_word32 (sys_ram sys) (hart_pc h)))
        (fetched, aligned_fence_mem sys) ftrace /\
      R_scalar_direct_translation_cache tlb fetched /\
      (forall r, r <> sail_tlb_reg ->
        ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  exists fetched t_fetch paired_trace,
    let final := tick_clock_state (successful_try_step_state
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4))) in
    hart_pc retired = bv_add_Z (hart_pc h) 4 /\
    hart_labeled_macro_step translate_addr_direct aligned_fence_cfg
      (derive_irqs aligned_fence_board sys 0) (clint_mtime (sys_clint sys))
      aligned_fence_bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) retired (sys_ram sys) /\
    sail_run aligned_fence_handle (Sail.fetch tt)
      (sample_retirement_state (sail_mip_before_callback s), aligned_fence_mem sys)
      (ST.F_Base (ram_word32 (sys_ram sys) (hart_pc h)))
      (fetched, aligned_fence_mem sys) t_fetch /\
    sail_macro_step aligned_fence_handle step_no false (fun _ => true) s
      (aligned_fence_mem sys) false final (aligned_fence_mem sys) paired_trace /\
    sail_macro_observes_hart_outcome aligned_fence_handle step_no false s
      (aligned_fence_mem sys) false paired_trace HRetired /\
    R_hart retired final /\
    scalar_board_clocked_macro_execution aligned_fence_board step_no sys h s
      (aligned_fence_tick retired sys) retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors
      (aligned_fence_tick retired sys) retired final /\
    scalar_bare_fencei_source_ready retired /\
    scalar_board_controls_preserved s final /\
    board_mmio_trace aligned_fence_board txns = [] /\
    hart_icache retired = ∅ /\
    (forall waiting f fm tr,
      sail_macro_step aligned_fence_handle step_no false (fun _ => true) s
        (aligned_fence_mem sys) waiting f fm tr ->
      waiting = false /\ f = final /\ fm = aligned_fence_mem sys /\ tr = paired_trace /\
      sail_macro_observes_hart_outcome aligned_fence_handle step_no false s
        (aligned_fence_mem sys) waiting tr HRetired).
Proof.
  cbv zeta.
  intros Hinvariant Hready Hdecode Hfetch Htxns.
  set (txns := aligned_fence_txns sys h).
  set (retired := aligned_fence_retired h tlb).
  set (sys' := aligned_fence_tick retired sys).
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  destruct Hready as (Hwait & Hpriv & Hmie & Hlegal).
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs aligned_fence_board sys 0) (clint_mtime (sys_clint sys)) = None).
  { rewrite Hpriv. apply scalar_source_select_pending_none_mie_zero. exact Hmie. }
  set (raw := ram_word32 (sys_ram sys) (hart_pc h)).
  destruct (scalar_bare_fencei_decode_execute raw Hdecode)
    as (sail_insn & Hsail_decode & Hexecute).
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s step_no false
    Hboundary) as (_ & _ & _ & Hsample_rel & Hsample_cache & Hsample_controls & _ & Hmisa).
  assert (Hmisa_same : ST.register_lookup sail_r_misa
      (sample_retirement_state (sail_mip_before_callback s)) =
      ST.register_lookup sail_r_misa s).
  { rewrite Hmisa. symmetry.
    exact (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary). }
  destruct (Hfetch _ Hsample_rel Hsample_cache Hsample_controls Hmisa_same)
    as (Hsource_fetch & Hbus & [fetched [t_fetch [Hfetch_run [Hcache' Hframe']]]]).
  assert (Hsource_step :
    fetch_instr_direct aligned_fence_cfg h txns (FetchOk 4 raw (Some I_FenceI) tlb ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) aligned_fence_cfg
      (derive_irqs aligned_fence_board sys 0) (clint_mtime (sys_clint sys)) h
      (HRetired, HBus txns)
      (retire_to (set_icache (set_tlb h tlb) ∅) (bv_add_Z (hart_pc h) 4))).
  { intro Hf. eapply StepUsing_FenceI; [exact Hwait|exact Hnone|exact Hf|].
    exact (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary). }
  destruct (scalar_exact_board_fence_pair_from_fetch
    raw I_FenceI sail_insn Hsail_decode Hexecute
    sys h s step_no tlb ic ∅ txns fetched t_fetch
    Hboundary Hwait Hnone Hsource_fetch Hbus Hfetch_run Hframe' Hsource_step)
    as (paired_trace & Hsource & Hmacro & Houtcome & Hrelated).
  pose proof (scalar_exact_board_fence_endpoint_from_pair
    sys h s step_no tlb ∅ txns fetched paired_trace
    Hboundary Hwait Hbus Hcache' Hframe' Htxns
    Hsource Hmacro Hrelated) as (Hclock & Hexact & Hcontrols).
  assert (Hmmio : board_mmio_trace aligned_fence_board txns = []).
  { apply (sail_board_ram_traffic_projects_empty 0x80000000).
    pose proof (scalar_successful_ram_transactions_routable aligned_fence_board
      txns (sys_ram sys) (sys_ram sys) Htxns Hbus) as Hrequests.
    eapply Forall_impl; [|exact Hrequests].
    intros request Hrequest. exact (proj1 Hrequest). }
  assert (Hicache : hart_icache retired = ∅).
  { unfold retired, aligned_fence_retired. cbn [set_sbuf retire_to set_icache]. reflexivity. }
  assert (Hpc' : hart_pc retired = bv_add_Z (hart_pc h) 4).
  { unfold retired, aligned_fence_retired. cbn [set_sbuf retire_to set_csr set_pc]. reflexivity. }
  assert (Hreach' : clos_refl_trans SysState
      (fun before after => exists event, sys_step aligned_fence_board before event after)
      (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys').
  { eapply rt_trans; [exact Hreach|].
    destruct Hclock as [[Hschedule _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule). }
  assert (Hinv' : scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' retired
      (tick_clock_state (successful_try_step_state
        (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4))))).
  { unfold scalar_exact_board_fetch_fault_invariant.
    exact (conj Hreach' (conj (icache_byte_matches_ram_empty (sys_ram sys)) Hexact)). }
  assert (Hready' : scalar_bare_fencei_source_ready retired).
  { unfold scalar_bare_fencei_source_ready, retired, aligned_fence_retired.
    cbn [set_sbuf retire_to set_csr set_pc set_icache set_tlb
      bump_counters bump_counters_with set_counters].
    repeat split; assumption || reflexivity. }
  exists fetched, t_fetch, paired_trace.
  refine (conj Hpc' (conj Hsource (conj Hfetch_run
    (conj Hmacro (conj Houtcome (conj Hrelated
    (conj Hclock (conj Hinv' (conj Hready'
    (conj Hcontrols (conj Hmmio (conj Hicache _)))))))))))).
  intros waiting other_final other_mem other_trace Hrun.
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Hrun Hmacro) as (Hwaiting & Hfinal & Hmem & Htrace).
  split; [exact Hwaiting|]. split; [exact Hfinal|].
  split; [exact Hmem|]. split; [exact Htrace|].
  rewrite Hwaiting, Htrace. exact Houtcome.
Qed.
