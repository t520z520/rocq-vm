(** * Exact-PMA raw FENCE.I round from explicit matched fetch evidence *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailRunDeterminism.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import PCBridge.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import HartTranslationPolicy.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDirectTranslationCache.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFencePair.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFenceEndpoint.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import TryStepSuccess.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import FenceEquiv.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition raw_fence_board := sail_rva20s64_board_config 0x80000000.
Local Definition raw_fence_cfg := board_to_platform_cfg raw_fence_board 0.
Local Definition raw_fence_handle := sail_scalar_physical_effects raw_fence_board.
Local Definition raw_fence_mem sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition raw_fence_bus :=
  ram_bus_step (vb_ram_base raw_fence_board) (vb_ram_size raw_fence_board).

Theorem scalar_exact_board_fencei_raw_round_from_fetch `{FloatOps}
    sys h s step_no raw sail_insn tlb ic fetched t_fetch txns :
  let board := raw_fence_board in
  let cfg := raw_fence_cfg in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := raw_fence_mem sys in
  let handle := raw_fence_handle in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let source_retired :=
    retire_to (set_icache (set_tlb h tlb) ∅) (bv_add_Z (hart_pc h) 4) in
  let source_final := set_sbuf source_retired [] in
  let source_sys_final := scalar_source_board_tick (scalar_source_board source_final sys ram) in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let sail_final := tick_clock_state (successful_try_step_state body) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  Sail.ext_decode raw = ST.returnM sail_insn ->
  (forall b state memory, exists run_trace,
    sail_run (sail_scalar_physical_effects b) (Sail.execute sail_insn)
      (state, memory) Sail.RETIRE_SUCCESS (state, memory) run_trace) ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some I_FenceI) tlb ic) ->
  bus_txns_step raw_fence_bus txns ram ram ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  R_scalar_direct_translation_cache tlb fetched ->
  (forall r, r <> sail_tlb_reg ->
    ST.register_lookup r fetched = ST.register_lookup r sampled) ->
  Forall scalar_ram_load_store_success txns ->
  (fetch_instr_direct cfg h txns (FetchOk 4 raw (Some I_FenceI) tlb ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h
      (HRetired, HBus txns) source_retired) ->
  exists paired_trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime raw_fence_bus h ram
      (mkHartMacroObservation HRetired txns) source_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false sail_final mem paired_trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false paired_trace HRetired /\
    R_hart source_final sail_final /\
    scalar_board_clocked_macro_execution board step_no sys h s source_sys_final source_final sail_final /\
    R_scalar_exact_board_boundary 0x80000000 source_sys_final source_final sail_final /\
    scalar_board_controls_preserved s sail_final /\
    board_mmio_trace board txns = [] /\
    hart_icache source_final = ∅ /\
    (forall w f fm tr,
      sail_macro_step handle step_no false (fun _ => true) s mem w f fm tr ->
      w = false /\ f = sail_final /\ fm = mem /\ tr = paired_trace /\
      sail_macro_observes_hart_outcome handle step_no false s mem w tr HRetired).
Proof.
  intros board cfg irqs mtime ram mem handle sampled source_retired source_final
    source_sys_final body sail_final Hboundary Hwait Hnone Hsail_decode Hbody
    Hsource_fetch Hbus Hfetch Hfetched_cache Hframe Htrace_success Hsource_step.
  destruct (scalar_exact_board_fence_pair_from_fetch
    raw I_FenceI sail_insn Hsail_decode Hbody
    sys h s step_no tlb ic ∅ txns fetched t_fetch
    Hboundary Hwait Hnone Hsource_fetch Hbus Hfetch Hframe Hsource_step)
    as (paired_trace & Hsource & Hpaired & Hpaired_outcome & Hrelated).
  pose proof (scalar_exact_board_fence_endpoint_from_pair
    sys h s step_no tlb ∅ txns fetched paired_trace
    Hboundary Hwait Hbus Hfetched_cache Hframe Htrace_success
    Hsource Hpaired Hrelated) as (Hclocked & Hexact_final & Hcontrols).
  exists paired_trace.
  split; [exact Hsource|].
  split; [exact Hpaired|].
  split; [exact Hpaired_outcome|].
  split; [exact Hrelated|].
  split; [exact Hclocked|].
  split; [exact Hexact_final|].
  split; [exact Hcontrols|].
  split.
  { apply (sail_board_ram_traffic_projects_empty 0x80000000).
    pose proof (scalar_successful_ram_transactions_routable board txns ram ram
      Htrace_success Hbus) as Hrequests.
    eapply Forall_impl; [|exact Hrequests].
    intros request Hrequest. exact (proj1 Hrequest). }
  split.
  { unfold source_final, source_retired. cbn [set_sbuf retire_to set_icache set_tlb]. reflexivity. }
  intros w f fm tr Hrun.
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hpaired)
      as (Hw' & Hf' & Hm' & Htr').
    unfold sail_final, body in Hf'.
    split; [exact Hw'|]. split; [exact Hf'|]. split; [exact Hm'|].
    split; [exact Htr'|]. rewrite Hw', Htr'. exact Hpaired_outcome.
Qed.
