(** * Paired generic exact cold-reset C.ADDI retirement

    Connect the generic source C.ADDI step and the generated Sail macro through
    the synchronized-register bridge. *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast Hart IntArith Decode FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardClockSchedule
  ScalarAccessBoardControls ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessExactBoardResetRegisterSourceLabelled ScalarAccessExactBoardResetRegisterBoundary
  DirectRelaxedBoard SailBridge SailMacro BoundaryOutcomeAgreement SailPhysicalBus
  SailScalarPhysicalBus PCBridge ClockBridge PrivEquiv_MretSretMacro IrqEquivUpdateFull
  TryStepSuccess XRegBridge SeqMacroOutcome BoardMmioTrace
  DecodedBaseALU BareFetch RamChunks RvcDecode RvcAddiComposition ScalarAccessExactBoardResetCAddiSourceStep
  ScalarAccessExactBoardResetCAddiMacro ScalarAccessExactBoardResetRegisterSynchronized.

Import ListNotations.
Open Scope Z_scope.

Local Definition reset_board := sail_rva20s64_board_config 0x80000000.

Lemma scalar_exact_board_reset_caddi_value_agrees
    (h : HartState) (imm : bv 6) (rd : reg_id) :
  eval_alu64 AluADD (read_xreg h rd) (sext64 imm) =
  base_alu_value (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd) h.
Proof.
  cbn [base_alu_value].
  rewrite sext64_sign_extend12.
  reflexivity.
Qed.

Theorem scalar_exact_board_reset_c_addi_paired
    `{FloatOps} ram disk sectors (half : word16) (imm : bv 6)
    (rd : reg_id) :
  rvc_ci_fields half imm rd ->
  ST.Regidx rd <> ST.Regidx rvc_x0 ->
  ram_half ram (hart_pc scalar_board_reset_hart) = half ->
  let board := reset_board in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let txns := [ram_read_txn ram RFetch (hart_pc h, W2)] in
  let final := tick_clock_state (successful_try_step_state
    (sail_xwrite (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 2))
      rd (eval_alu64 AluADD (read_xreg h rd) (sext64 imm)))) in
  exists sys' h' trace,
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      0 false s mem false trace HRetired /\
    hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) h' (sys_ram sys') /\
    clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after) sys sys' /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sys' /\
    board_mmio_trace board txns = [] /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sys' h' final /\
    scalar_board_clocked_macro_execution board 0 sys h s sys' h' final /\
    scalar_board_controls_preserved s final.
Proof.
  intros Hfields Hnonzero Hhalf board sys h s mem sampled txns final.
  destruct (scalar_exact_board_reset_c_addi_source_step
      ram disk sectors half imm rd Hhalf Hfields) as (Hfetch & Hstep).
  destruct (scalar_exact_board_reset_c_addi_macro_observed
      ram disk sectors 0 half imm rd Hfields Hnonzero Hhalf)
    as (Hmacro_fetch & Hbus & trace & Hrun & Hobs).
  assert (Hfetch' : fetch_instr_direct (board_to_platform_cfg board 0) h txns
      (FetchOk 2 (BitOps.zext32 half)
        (Some (I_OpImm AluADD rd rd (sext64 imm)))
        (hart_tlb h) (icache_insert_half (hart_icache h) (hart_pc h) half))).
  { exact Hfetch. }
  assert (Hbus' : bus_txns_step
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) txns
      (sys_ram sys) (sys_ram sys)).
  { exact Hbus. }
  assert (Hsuccess : Forall scalar_ram_load_store_success txns).
  { unfold txns. constructor; [apply scalar_ram_read_txn_success|constructor]. }
  assert (Hbody : active_c_addi_body_state h sampled imm rd =
      sail_xwrite (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 2))
        rd (eval_alu64 AluADD (read_xreg h rd) (sext64 imm))).
  { unfold active_c_addi_body_state.
    rewrite scalar_exact_board_reset_caddi_value_agrees. reflexivity. }
  change (sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
    s mem false
    (tick_clock_state (successful_try_step_state
      (active_c_addi_body_state h sampled imm rd))) mem trace) in Hrun.
  rewrite Hbody in Hrun.
  pose proof (scalar_exact_board_reset_register_synchronized
      ram disk sectors (I_OpImm AluADD rd rd (sext64 imm)) rd
      (eval_alu64 AluADD (read_xreg h rd) (sext64 imm))
      (icache_insert_half (hart_icache h) (hart_pc h) half) txns 2
      (BitOps.zext32 half) trace Hbus' Hsuccess Hfetch' Hstep Hrun Hobs)
    as Hpaired.
  cbv zeta in Hpaired.
  destruct Hpaired as (sys' & h' & Hpaired).
  exists sys', h', trace.
  exact (conj Hrun (conj Hobs Hpaired)).
Qed.
