(** * Paired FENCE.I macro retirement from a concrete bare-RAM fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode FloatOps Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PCBridge ClockBridge TryStepSuccess BareFetch RamChunks
  BoundaryOutcomeAgreement SeqMacroOutcome ScalarAccessBootPma ScalarAccessPaging Sv39EquivPmpScan ScalarAccessBoardFenceIRawBareFetch
  ScalarAccessBoardFenceIRawPaired.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_fencei_raw_bare_paired_macro `{FloatOps}
    ram_size hid step_no exit_wait s s_irq reentrant ti t_dispatch t_reenter
    irqs mtime h rom ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let sampled := sample_retirement_state s_irq in
  let pc := hart_pc h in
  let high := bv_add_Z pc 2 in
  let raw := ram_word32 ram pc in
  let tlb := hart_tlb h in
  let ic1 := icache_insert_half (hart_icache h) pc (ram_half ram pc) in
  let ic := icache_insert_half ic1 high (ram_half ram high) in
  let txns := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (high, W2)] in
  let mem := mkSailPhysicalMemory rom ram in
  let effects := sail_scalar_physical_effects board in
  let body := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4) in
  let retired := retire_to (set_icache (set_tlb h tlb) ∅) (bv_add_Z pc 4) in
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  0 < ram_size <= 0x80000000 ->
  R_hart h sampled ->
  scalar_paging_registers (hart_csr h) (hart_priv h) sampled ->
  translation_active (hart_csr h) (hart_priv h) = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pc W4 AccFetch = true ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) sampled =
    sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) sampled = None ->
  decode32 raw = Some I_FenceI ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run effects (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) sampled = ('b"0") ->
  ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime
    (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
    (mkHartMacroObservation HRetired txns) (set_sbuf retired []) ram /\
  exists trace,
    sail_macro_step effects step_no exit_wait (fun _ => true) s mem false
      (tick_clock_state (successful_try_step_state body)) mem trace /\
    sail_macro_observes_hart_outcome effects step_no exit_wait s mem false trace HRetired /\
    sail_pc (tick_clock_state (successful_try_step_state body)) =
      hart_pc (set_sbuf retired []) /\
    forall waiting final final_mem actual_trace,
      sail_macro_step effects step_no exit_wait (fun _ => true) s mem
        waiting final final_mem actual_trace ->
      waiting = false /\ final_mem = mem /\ actual_trace = trace /\
      sail_pc final = hart_pc (set_sbuf retired []) /\
      sail_macro_observes_hart_outcome effects step_no exit_wait s mem
        waiting actual_trace HRetired.
Proof.
  intros board cfg sampled pc high raw tlb ic1 ic txns mem effects body retired
    Hempty Hwait Hnone Hsize Hrel Hprofile Hbare Halign Hrange Hpmp Hlegal
    Htable Hhtif Hdecode Hinitial Hupdate Hactive Hdispatch Hreenter Help
    Hbody_active Hno_trigger.
  destruct (scalar_fencei_raw_bare_focus_fetch_match ram_size hid h sampled rom ram
    Hsize Hrel Hprofile Hbare Halign Hrange Hpmp Hlegal Htable Hhtif Hdecode)
    as (Hsource_fetch & Hbus & t_fetch & Hfetch).
  assert (Hpaired : hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HRetired txns) (set_sbuf retired []) ram /\
    exists trace,
      sail_macro_step effects step_no exit_wait (fun _ => true) s mem false
        (tick_clock_state (successful_try_step_state body)) mem trace /\
      sail_macro_observes_hart_outcome effects step_no exit_wait s mem false trace HRetired).
  { eapply scalar_fencei_raw_paired_retirement_from_fetch with
      (board := board) (s := s) (s_irq := s_irq) (mem := mem)
      (raw := raw) (fetched := sampled) (reentrant := reentrant) (ti := ti)
      (t_dispatch := t_dispatch) (t_reenter := t_reenter) (t_fetch := t_fetch)
      (cfg := cfg) (irqs := irqs) (mtime := mtime) (h := h) (txns := txns)
      (tlb := tlb) (ic := ic) (ram := ram)
      (bus := ram_bus_step (vb_ram_base board) (vb_ram_size board));
    try assumption. }
  destruct Hpaired as (Hsource & trace & Hsail & Hobs).
  split; [exact Hsource |].
  exists trace. split; [exact Hsail |]. split; [exact Hobs |].
  assert (Hfinal_pc : sail_pc (tick_clock_state (successful_try_step_state body)) =
    hart_pc (set_sbuf retired [])).
  { pose proof (R_hart_pc h sampled Hrel) as Hpc.
    unfold R_pc in Hpc.
    assert (Hinc : @add_vec_int 64 (sail_pc sampled) 4 = bv_add_Z (sail_pc sampled) 4).
    { change (bv_add (sail_pc sampled) (Z_to_bv 64 4) = bv_add_Z (sail_pc sampled) 4).
      apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity. }
    change (ST.register_lookup sail_pc_reg
      (tick_clock_state (successful_try_step_state body)) = bv_add_Z pc 4).
    rewrite tick_clock_lookup_other by reflexivity.
    unfold successful_try_step_state.
    rewrite SailPostlude.sail_postlude_dispatch_preserves_pc.
    rewrite retire_counter_lookup_other by reflexivity.
    change (sail_pc (put_sail_pc body (sail_nextpc body)) = bv_add_Z pc 4).
    unfold body. rewrite sail_pc_put_pc, sail_nextpc_put_nextpc, Hinc.
    now rewrite <- Hpc. }
  split; [exact Hfinal_pc |].
  intros waiting final final_mem actual_trace Hactual.
  destruct (sail_macro_step_deterministic effects step_no exit_wait (fun _ => true)
    s mem false (tick_clock_state (successful_try_step_state body)) mem trace
    waiting final final_mem actual_trace Hsail Hactual)
    as (Hwaiting & Hend & Hmem & Htrace).
  subst waiting final final_mem actual_trace.
  exact (conj eq_refl (conj eq_refl (conj eq_refl (conj Hfinal_pc Hobs)))).
Qed.
