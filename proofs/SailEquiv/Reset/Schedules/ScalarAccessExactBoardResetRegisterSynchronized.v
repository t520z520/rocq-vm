(** Pair a cold-reset RAM register-writing step with its observed Sail retirement. *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast Hart Decode FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardClockSchedule
  ScalarAccessBoardControls ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessExactBoardResetRegisterSourceLabelled ScalarAccessExactBoardResetRegisterBoundary
  DirectRelaxedBoard SailBridge SailMacro BoundaryOutcomeAgreement SailPhysicalBus
  SailScalarPhysicalBus PCBridge ClockBridge PrivEquiv_MretSretMacro IrqEquivUpdateFull
  TryStepSuccess XRegBridge SeqMacroOutcome BoardMmioTrace.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_register_synchronized
    `{FloatOps} ram disk sectors (decoded : Instr) (rd : reg_id) (value : word64)
    fetched txns (length : Z) raw trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) length) in
  let final := tick_clock_state (successful_try_step_state
    (sail_xwrite entry rd value)) in
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    txns (sys_ram sys) (sys_ram sys) ->
  Forall scalar_ram_load_store_success txns ->
  fetch_instr_direct (board_to_platform_cfg board 0) h txns
    (FetchOk length raw (Some decoded) (hart_tlb h) fetched) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) (board_to_platform_cfg board 0)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
    h (HRetired, HBus txns)
    (retire_to (write_xreg (set_icache (set_tlb h (hart_tlb h)) fetched) rd value)
      (bv_add_Z (hart_pc h) length)) ->
  sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
    s mem false final mem trace ->
  sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
    0 false s mem false trace HRetired ->
  exists sys' h',
    hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      h (sys_ram sys) (mkHartMacroObservation HRetired txns)
      h' (sys_ram sys') /\
    clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after) sys sys' /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sys' /\
    board_mmio_trace board txns = [] /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sys' h' final /\
    scalar_board_clocked_macro_execution board 0 sys h s sys' h' final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board sys h s mem sampled entry final Hram Hsuccess Hfetch Hstep Hrun Hobs.
  pose proof (scalar_exact_board_reset_register_source_labelled_relaxed_round
    ram disk sectors decoded rd value fetched txns length raw
    Hram Hsuccess Hfetch Hstep) as Hsource.
  cbv zeta in Hsource.
  destruct Hsource as (sys' & h' & Hh' & Hsys' & Hlabelled & Hsilent
    & Hrelaxed & Hmmio & Hcache).
  rewrite Hsys', Hh' in Hsilent.
  pose proof (scalar_exact_board_reset_register_final_boundary
    ram disk sectors rd value length fetched trace Hsilent Hrun Hobs) as Hendpoint.
  cbv zeta in Hendpoint.
  destruct Hendpoint as (Hboundary_final & Hclocked & Hcontrols).
  assert (Hinvariant : scalar_exact_board_fetch_fault_invariant ram disk sectors sys' h' final).
  { unfold scalar_exact_board_fetch_fault_invariant.
    split.
    - apply scalar_exact_board_silent_steps_reachable. rewrite Hsys', Hh'. exact Hsilent.
    - split; [exact Hcache|]. rewrite Hsys', Hh'. exact Hboundary_final. }
  exists sys', h'.
  rewrite Hsys', Hh'.
  rewrite Hh' in Hlabelled.
  rewrite Hsys', Hh' in Hrelaxed, Hinvariant.
  refine (conj Hlabelled (conj Hsilent (conj Hrelaxed (conj Hmmio _)))).
  exact (conj Hinvariant (conj Hclocked Hcontrols)).
Qed.
