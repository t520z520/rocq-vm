(** Canonical fetch-fault invariant at the end of the actual cold-reset
    ECALL/EBREAK round.  Cache coherence is proved for the filled cache from
    the concrete source fetch and routed RAM transactions. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaFetchCoherence
  ICacheBoundary DirectRelaxedBoard ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro
  ScalarAccessExactBoardResetAlignedFetch ScalarAccessExactBoardResetSyncSourceFetch
  ScalarAccessExactBoardResetSyncSourceLabelledRound
  ScalarAccessExactBoardResetSyncBoundaryAfterCache ScalarAccessResetSyncEndpointFields
  ScalarAccessBoardExactPma ClockBridge BareFetch BoardMmioTrace
  EcallEbreakEquiv_ActiveMacro PCBridge PrivEquiv_MretSretMacro IrqEquivUpdateFull
  SeqMacroOutcome.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_sync_canonical_invariant `{FloatOps}
    ram disk sectors (k : MachineSyncInstruction)
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) = sync_instruction_word k) :
  let sys0 := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let pc := sail_pc sampled in
  let body := put_sail_nextpc sampled (@add_vec_int 64 pc 4) in
  let final := scalar_reset_sync_sail_endpoint body pc k in
  exists sys' h',
    scalar_exact_board_fetch_fault_invariant ram disk sectors sys' h' final.
Proof.
  intros sys0 h0 s sampled pc body final.
  destruct (scalar_exact_board_reset_sync_source_fetch_step
      ram disk sectors k Hword)
    as (filled & tf & Hfetch & _Hsail_fetch & Hstep).
  set (board := sail_rva20s64_board_config 0x80000000).
  set (txns := fetch32_txns ram (hart_pc h0)).
  assert (Hword_bits : bv_extract 0 2 (ram_word32 ram (hart_pc h0)) = Z_to_bv 2 3).
  { change (bv_extract 0 2 (ram_word32 ram (hart_pc scalar_board_reset_hart)) = Z_to_bv 2 3).
    rewrite Hword. destruct k; apply bv_eq; vm_compute; reflexivity. }
  destruct (scalar_exact_board_reset_fencei_lean_fetch ram disk sectors Hword_bits)
    as (_filled_raw & _tf_raw & _Hfetch_raw & Hram & _Hcache_raw
      & _Hsail_raw & _Hhart_raw & _Htranslation_cache).
  assert (Hinitial_cache : icache_byte_matches_ram (sys_ram sys0) (hart_icache h0)).
  { apply icache_byte_matches_ram_empty. }
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000
    h0 (sys_ram sys0) txns 4 (sync_instruction_word k)
    (Some (match k with MachineEcall => I_ECall | MachineEbreak => I_EBreak end))
    (hart_tlb h0) filled (sys_ram sys0) Hsize Hinitial_cache Hfetch Hram)
    as (Hfilled_cache & _Hram_preserved).

  assert (Hsuccess : Forall scalar_ram_load_store_success txns).
  { unfold txns, fetch32_txns. constructor.
    - apply scalar_ram_read_txn_success.
    - constructor.
      + apply scalar_ram_read_txn_success.
      + constructor. }
  pose proof (scalar_successful_ram_transactions_routable board txns
      (sys_ram sys0) (sys_ram sys0) Hsuccess Hram) as Hrequests.
  assert (Hmmio : board_mmio_trace board txns = []).
  { apply sail_board_ram_traffic_projects_empty.
    unfold scalar_ram_macro_requests in Hrequests.
    eapply Forall_impl; [|exact Hrequests].
    intros [req resp] [Hrange _]. exact Hrange. }
  assert (Hempty : hart_sbuf h0 = []).
  { exact (proj1 (proj2 scalar_board_reset_hart_quiescent)). }
  set (h1 := apply_trap (set_icache (set_tlb h0 (hart_tlb h0)) filled)
    false (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h0))).
  assert (Hdrain : hart_sbuf h1 = []).
  { unfold h1. cbn [apply_trap set_icache set_tlb]. exact Hempty. }
  assert (Htrap_cache : hart_icache h1 = filled).
  { unfold h1, apply_trap.
    destruct (take_trap _ _ _ _ _ _) as [[mode target] cs].
    reflexivity. }
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000
    ram disk sectors ltac:(lia)) as Hreset.
  pose proof (scalar_reset_source_labelled_round_from_step
      sys0 h0 (HTrap false (sync_instruction_cause k)
        (sync_instruction_tval k (hart_pc h0))) txns h1
      (scalar_exact_boundary_single_hart _ _ _ _ Hreset)
      (scalar_exact_boundary_hart0 _ _ _ _ Hreset)
      Hrequests Hempty Hstep Hram Hdrain Hmmio) as Hschedule.
  destruct Hschedule as (_Hmacro & Hsilent & _Hrelaxed & _Hmmio_round).
  pose proof (scalar_exact_board_reset_sync_boundary_after_cache
      ram disk sectors k filled) as Hboundary.
  cbv zeta in Hboundary.
  assert (Hinv : scalar_exact_board_fetch_fault_invariant
      ram disk sectors
      (scalar_source_board_tick (scalar_source_board h1 sys0 (sys_ram sys0)))
      h1 final).
  { unfold scalar_exact_board_fetch_fault_invariant. split.
    - apply scalar_exact_board_silent_steps_reachable. exact Hsilent.
    - split.
      + change (icache_byte_matches_ram
          (sys_ram (scalar_source_board_tick
            (scalar_source_board h1 sys0 (sys_ram sys0))))
          (hart_icache h1)).
        change (icache_byte_matches_ram (sys_ram sys0) (hart_icache h1)).
        rewrite Htrap_cache. exact Hfilled_cache.
      + exact Hboundary. }
  exists (scalar_source_board_tick (scalar_source_board h1 sys0 (sys_ram sys0))), h1.
  exact Hinv.
Qed.
