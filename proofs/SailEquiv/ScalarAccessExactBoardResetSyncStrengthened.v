(** Source cache and clock witnesses at the synchronized Machine ECALL or EBREAK endpoint. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessExactBoardResetSyncRound ScalarAccessExactBoardResetSyncBoundaryAfterCache
  ScalarAccessExactBoardResetSyncSourceFetch ScalarAccessExactBoardResetSyncSourceLabelledRound
  ScalarAccessResetSyncEndpointFields
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessExactBoardResetAlignedFetch ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro DirectRelaxedBoard SailBridge ClockBridge BareFetch RamChunks ICacheBoundary
  BoardMmioTrace SailBoardInputs EcallEbreakEquiv_ActiveMacro PCBridge
  PrivEquiv_MretSretMacro IrqEquivUpdateFull SeqMacroOutcome
  SailMacro SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessResetSyncBoardFrame
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule ScalarAccessBoardControls.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_sync_source_actual_canonical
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
  let label := HTrap false (sync_instruction_cause k)
    (sync_instruction_tval k (hart_pc h)) in
  let txns := fetch32_txns ram (hart_pc h) in
  exists filled sys' h' trace,
    h' = apply_trap (set_icache (set_tlb h (hart_tlb h)) filled)
      false (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h)) /\
    sys' = scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) /\
    hart_labeled_macro_step translate_addr_direct
      (board_to_platform_cfg board 0) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      h (sys_ram sys) (mkHartMacroObservation label txns) h' (sys_ram sys) /\
    clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after) sys sys' /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sys' /\
    board_mmio_trace board (macro_bus_trace (mkHartMacroObservation label txns)) = [] /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sys' h' final /\
    R_scalar_exact_board_boundary 0x80000000 sys' h' final /\
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      0 false s mem false trace label /\
    Forall scalar_pmp_slot16_event_safe trace /\
    scalar_pmp_slot16_not_tor_locked final /\
    scalar_board_clocked_macro_execution board 0 sys h s sys' h' final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board sys h s mem sampled pc body final label txns.
  destruct (scalar_exact_board_reset_sync_source_fetch_step
      ram disk sectors k Hword)
    as (filled & tf & Hfetch & _Hsail_fetch & Hsource_step).
  assert (Hword_bits : bv_extract 0 2 (ram_word32 ram (hart_pc h)) = Z_to_bv 2 3).
  { change (bv_extract 0 2 (ram_word32 ram (hart_pc scalar_board_reset_hart)) = Z_to_bv 2 3). rewrite Hword. destruct k; apply bv_eq; vm_compute; reflexivity. }
  destruct (scalar_exact_board_reset_fencei_lean_fetch ram disk sectors Hword_bits)
    as (_filled_raw & _tf_raw & _Hfetch_raw & Hram & _Hcache_raw
      & _Hsail_raw & _Hhart_raw & _Htranslation_cache).
  assert (Hinitial_cache : icache_byte_matches_ram (sys_ram sys) (hart_icache h)).
  { apply icache_byte_matches_ram_empty. }
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000
    h (sys_ram sys) txns 4 (sync_instruction_word k)
    (Some (match k with MachineEcall => I_ECall | MachineEbreak => I_EBreak end))
    (hart_tlb h) filled (sys_ram sys) Hsize Hinitial_cache Hfetch Hram)
    as (Hfilled_cache & _Hram_preserved).
  assert (Hsuccess : Forall scalar_ram_load_store_success txns).
  { unfold txns, fetch32_txns. constructor.
    - apply scalar_ram_read_txn_success.
    - constructor.
      + apply scalar_ram_read_txn_success.
      + constructor. }
  pose proof (scalar_successful_ram_transactions_routable board txns
      (sys_ram sys) (sys_ram sys) Hsuccess Hram) as Hrequests.
  assert (Hmmio : board_mmio_trace board txns = []).
  { apply sail_board_ram_traffic_projects_empty.
    unfold scalar_ram_macro_requests in Hrequests.
    eapply Forall_impl; [|exact Hrequests].
    intros [req resp] [Hrange _]. exact Hrange. }
  assert (Hempty : hart_sbuf h = []).
  { exact (proj1 (proj2 scalar_board_reset_hart_quiescent)). }
  set (h1 := apply_trap (set_icache (set_tlb h (hart_tlb h)) filled)
    false (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h))).
  assert (Hdrain : hart_sbuf h1 = []).
  { unfold h1. cbn [apply_trap set_icache set_tlb]. exact Hempty. }
  assert (Htrap_cache : hart_icache h1 = filled).
  { unfold h1, apply_trap. destruct (take_trap _ _ _ _ _ _) as [[mode target] cs]. reflexivity. }
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000
    ram disk sectors ltac:(lia)) as Hreset.
  pose proof (scalar_reset_source_labelled_round_from_step
      sys h label txns h1
      (scalar_exact_boundary_single_hart _ _ _ _ Hreset)
      (scalar_exact_boundary_hart0 _ _ _ _ Hreset)
      Hrequests Hempty Hsource_step Hram Hdrain Hmmio) as Hschedule.
  destruct Hschedule as (Hlabelled & Hsilent & Hrelaxed & Hmmio_macro).
  pose proof (scalar_exact_board_reset_sync_boundary_after_cache
      ram disk sectors k filled) as Hboundary.
  cbv zeta in Hboundary.
  set (sys1 := scalar_source_board_tick (scalar_source_board h1 sys (sys_ram sys))).
  assert (Hinv : scalar_exact_board_fetch_fault_invariant ram disk sectors sys1 h1 final).
  { unfold scalar_exact_board_fetch_fault_invariant. split.
    - apply scalar_exact_board_silent_steps_reachable. exact Hsilent.
    - split.
      + change (icache_byte_matches_ram (sys_ram sys1) (hart_icache h1)).
        unfold sys1. change (icache_byte_matches_ram (sys_ram sys) (hart_icache h1)).
        rewrite Htrap_cache. exact Hfilled_cache.
      + exact Hboundary. }
  pose proof (scalar_exact_board_reset_sync_round_with_handler ram disk sectors k Hword)
    as Hround.
  cbv zeta in Hround.
  destruct Hround as (_ & _ & trace & Hmacro & Hsafe & Hguard & _ & Hobs).
  destruct (scalar_reset_sync_board_frame sys h1 s k
    (scalar_exact_boundary_devices _ _ _ _ Hreset)) as (_ & Hcontrols & _).
  cbv zeta in Hcontrols.
  assert (Hclocked : scalar_board_clocked_macro_execution board 0 sys h s sys1 h1 final).
  { apply scalar_board_clocked_macro_from_controls; [|exact Hcontrols].
    eapply (scalar_board_macro_execution_from_ram_postlude board 0 sys h s h1 final
      (sys_ram sys) trace).
    - exact Hsilent.
    - exact Hmacro.
    - exact Hdrain.
    - exact (scalar_exact_boundary_hart _ _ _ _ Hboundary).
    - exact (scalar_exact_boundary_devices _ _ _ _ Hboundary).
    - exact (scalar_exact_boundary_cache _ _ _ _ Hboundary).
    - exact Hcontrols.
    - exact (scalar_exact_boundary_software_mip _ _ _ _ Hboundary). }
  exists filled, sys1, h1, trace.
  split; [reflexivity|].
  split; [reflexivity|].
  split; [exact Hlabelled|].
  split; [exact Hsilent|].
  split; [exact Hrelaxed|].
  split; [exact Hmmio_macro|].
  split; [exact Hinv|].
  split; [exact Hboundary|].
  split; [exact Hmacro|].
  split; [exact Hobs|].
  exact (conj Hsafe (conj Hguard (conj Hclocked Hcontrols))).
Qed.
