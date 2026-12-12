(** Focused AUIPC reset endpoint retaining the concrete source hart update. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39.
From RocqVMProofs.SailEquiv Require Import Bitfield.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessExactBoardResetUpperImmSourceLabelled
  ScalarAccessExactBoardResetUpperImmBoundary
  ScalarAccessExactBoardResetAuipcSourceStep
  ScalarAccessExactBoardResetAuipcMacroFocused
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessSourceBoardMacro DirectRelaxedBoard ScalarAccessBoardClockSchedule
  ScalarAccessBoardControls SailBridge SailMacro BoundaryOutcomeAgreement
  SailPhysicalBus SailScalarPhysicalBus PCBridge ClockBridge
  PrivEquiv_MretSretMacro IrqEquivUpdateFull TryStepSuccess XRegBridge
  SeqMacroOutcome BoardMmioTrace BareFetch DecodeEquiv_Upper ExecEquiv_Upper HartStateEquiv.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_auipc_endpoint_focused `{FloatOps}
    ram disk sectors (imm : bv 20) (rd : reg_id)
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) =
      encode_upper ST.AUIPC imm rd) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4) in
  let value := bv_add (sail_pc entry) (upper_imm imm) in
  let final := tick_clock_state (successful_try_step_state
    (sail_xwrite entry rd value)) in
  exists fetched sys' h' trace,
    h' = retire_to (write_xreg (set_icache (set_tlb h (hart_tlb h)) fetched)
      rd (bv_add (hart_pc h) (upper_imm imm))) (bv_add_Z (hart_pc h) 4) /\
    sys' = scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) /\
    hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      h (sys_ram sys) (mkHartMacroObservation HRetired (fetch32_txns ram (hart_pc h)))
      h' (sys_ram sys') /\
    clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after) sys sys' /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sys' /\
    board_mmio_trace board (fetch32_txns ram (hart_pc h)) = [] /\
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      0 false s mem false trace HRetired /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sys' h' final /\
    scalar_board_clocked_macro_execution board 0 sys h s sys' h' final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board sys h s mem sampled entry value final.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors
    ltac:(lia)) as Hboundary.
  cbv zeta in Hboundary.
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s 0 false Hboundary)
    as (_ & _ & _ & Hsample & _ & _ & _ & _).
  pose proof (R_hart_pc _ _ Hsample) as Hsample_pc.
  assert (Hentry_pc : sail_pc entry = hart_pc h).
  { unfold entry. rewrite sail_pc_put_nextpc. symmetry. exact Hsample_pc. }
  assert (Hvalue : value = bv_add (hart_pc h) (upper_imm imm)).
  { unfold value. now rewrite Hentry_pc. }

  destruct (scalar_exact_board_reset_auipc_source_fetch_step
      ram disk sectors imm rd Hword)
    as (fetched & tf & Hfetch & Hfetch_sail & Hstep).
  cbv zeta in Hfetch, Hfetch_sail, Hstep.
  set (decoded := I_AUIPC rd (upper_imm imm)).
  rewrite <- Hword in Hfetch.
  pose proof (scalar_exact_board_reset_upper_source_labelled_relaxed_round
      ram disk sectors decoded rd value fetched
      ltac:(rewrite Hword; unfold encode_upper;
        rewrite (Bitfield.extract_concat_low 20%N 12%N) by lia;
        rewrite (Bitfield.extract_concat_low 5%N 7%N) by lia;
        apply bv_eq; vm_compute; reflexivity)
      Hfetch ltac:(rewrite Hvalue; exact Hstep)) as Hsource.
  cbv zeta in Hsource.
  destruct Hsource as (sys' & h' & Hh' & Hsys' & Hlabelled & Hsilent
    & Hrelaxed & Hmmio & Hcache).
  rewrite Hsys', Hh' in Hsilent.

  destruct (scalar_exact_board_reset_auipc_macro_observed
      ram disk sectors imm rd Hword)
    as (trace & Hrun & Hobs).
  cbv zeta in Hrun, Hobs.
  pose proof (scalar_exact_board_reset_upper_imm_final_boundary
      ram disk sectors rd value fetched trace Hsilent Hrun Hobs) as Hendpoint.
  cbv zeta in Hendpoint.
  destruct Hendpoint as (Hboundary_final & Hclocked & Hcontrols).
  assert (Hinvariant : scalar_exact_board_fetch_fault_invariant ram disk sectors sys' h' final).
  { unfold scalar_exact_board_fetch_fault_invariant.
    split.
    - apply scalar_exact_board_silent_steps_reachable. rewrite Hsys', Hh'. exact Hsilent.
    - split; [exact Hcache|]. rewrite Hsys', Hh'. exact Hboundary_final. }
  exists fetched, sys', h', trace.
  split; [now rewrite Hvalue in Hh'|].
  split; [exact Hsys'|].
  rewrite Hsys', Hh'.
  rewrite Hh' in Hlabelled.
  rewrite Hsys', Hh' in Hrelaxed, Hinvariant.
  refine (conj Hlabelled (conj Hsilent (conj Hrelaxed (conj Hmmio _)))).
  exact (conj Hrun (conj Hobs (conj Hinvariant (conj Hclocked Hcontrols)))).
Qed.
