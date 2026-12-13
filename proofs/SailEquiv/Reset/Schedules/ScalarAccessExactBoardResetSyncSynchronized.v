(** Synchronized cold-reset Machine ECALL and EBREAK with one clock tick. *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessExactBoardResetSyncRound ScalarAccessExactBoardResetSyncBoundaryAfterCache
  ScalarAccessExactBoardResetSyncSourceLabelledRound ScalarAccessResetSyncEndpointFields
  ScalarAccessBoardInitialBare BareFetch ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPma ScalarAccessSourceBoardMacro DirectRelaxedBoard
  SailBridge SailMacro BoundaryOutcomeAgreement SailPhysicalBus SailScalarPhysicalBus SailBoardInputs
  PCBridge ClockBridge PrivEquiv_MretSretMacro IrqEquivUpdateFull EcallEbreakEquiv_ActiveMacro
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace SeqMacroOutcome BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_sync_synchronized
    `{FloatOps} ram disk sectors (k : MachineSyncInstruction)
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) = sync_instruction_word k) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let pc := sail_pc sampled in
  let body := put_sail_nextpc sampled (@add_vec_int 64 pc 4) in
  let final := scalar_reset_sync_sail_endpoint body pc k in
  let outcome := HTrap false (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h)) in
  exists sys' h' trace,
    hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      h (sys_ram sys) (mkHartMacroObservation outcome (fetch32_txns ram (hart_pc h)))
      h' (sys_ram sys') /\
    clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after) sys sys' /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sys' /\
    board_mmio_trace board (fetch32_txns ram (hart_pc h)) = [] /\
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      0 false s mem false trace outcome /\
    R_scalar_exact_board_boundary 0x80000000 sys' h' final /\
    Forall scalar_pmp_slot16_event_safe trace /\
    scalar_pmp_slot16_not_tor_locked final.
Proof.
  intros board sys h s mem sampled pc body final outcome.
  pose proof (scalar_exact_board_reset_sync_round_with_handler ram disk sectors k Hword) as Hround.
  cbv zeta in Hround.
  destruct Hround as (_ & _ & trace & Hmacro & Hsafe & Hguard & _ & Hobs).
  pose proof (scalar_exact_board_reset_sync_source_labelled_round ram disk sectors k Hword)
    as Hsource.
  cbv zeta in Hsource.
  destruct Hsource as (filled & sys' & h' & Hhart & Hsys & Hlabelled & Hsilent & Hschedule & Hempty).
  pose proof (scalar_exact_board_reset_sync_boundary_after_cache ram disk sectors k filled)
    as Hnext.
  cbv zeta in Hnext.
  exists sys', h', trace.
  rewrite Hsys, Hhart in *.
  exact (conj Hlabelled (conj Hsilent (conj Hschedule (conj Hempty (conj Hmacro
    (conj Hobs (conj Hnext (conj Hsafe Hguard)))))))).
Qed.
