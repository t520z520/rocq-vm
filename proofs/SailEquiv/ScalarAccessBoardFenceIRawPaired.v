(** * Matching retirement labels after source and Sail FENCE.I fetches *)
From Stdlib Require Import List ZArith.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode FloatOps Hart Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus ClockBridge PCBridge TryStepSuccess BoundaryOutcomeAgreement
  SeqMacroOutcome ScalarAccessBoardFenceIRawSource ScalarAccessBoardFenceIRawMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_fencei_raw_paired_retirement_from_fetch `{FloatOps}
    board step_no exit_wait s s_irq mem
    raw fetched reentrant ti t_dispatch t_reenter t_fetch
    cfg irqs mtime h txns tlb ic (ram : RamState) (bus : BusSlaveRel RamState) :
  let effects := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let retired := retire_to (set_icache (set_tlb h tlb) ∅) (bv_add_Z (hart_pc h) 4) in
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some I_FenceI) tlb ic) ->
  bus_txns_step bus txns ram ram ->
  decode32 raw = Some I_FenceI ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run effects (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation HRetired txns) (set_sbuf retired []) ram /\
  exists trace,
    sail_macro_step effects step_no exit_wait (fun _ => true) s mem false
      (tick_clock_state (successful_try_step_state body)) mem trace /\
    sail_macro_observes_hart_outcome effects step_no exit_wait s mem false trace HRetired.
Proof.
  intros effects sampled body retired Hempty Hwait Hnone Hsource_fetch Hbus Hdecode
    Hinitial Hupdate Hactive Hdispatch Hreenter Hfetch Help Hbody_active Hno_trigger.
  split.
  - exact (scalar_fencei_labeled_source_retirement_from_fetch cfg irqs mtime bus h ram
      txns raw tlb ic ram Hempty Hwait Hnone Hsource_fetch Hbus).
  - exact (sail_scalar_macro_retired_fencei_raw board step_no exit_wait s s_irq mem
      raw fetched reentrant ti t_dispatch t_reenter t_fetch Hdecode Hinitial Hupdate
      Hactive Hdispatch Hreenter Hfetch Help Hbody_active Hno_trigger).
Qed.
