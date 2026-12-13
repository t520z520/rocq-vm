(** Label a cold-reset register-writing source round with either instruction length. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ClockBridge
  ScalarAccessBoardExactPmaBoundary
  ScalarAccessExactBoardResetSyncSourceLabelledRound
  ICacheBoundary ScalarAccessBoardExactPmaFetchCoherence
  BareFetch BoardMmioTrace ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro
  DirectRelaxedBoard SeqMacroOutcome.

Import ListNotations.
Open Scope Z_scope.

Local Definition reset_register_board := sail_rva20s64_board_config 0x80000000.
Local Definition reset_register_cfg := board_to_platform_cfg reset_register_board 0.

Theorem scalar_exact_board_reset_register_source_labelled_relaxed_round `{FloatOps}
    ram disk sectors (decoded : Instr) (rd : reg_id) (value : word64) fetched txns length raw :
  let board := reset_register_board in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let retired := retire_to
    (write_xreg (set_icache (set_tlb h (hart_tlb h)) fetched) rd value)
    (bv_add_Z (hart_pc h) length) in
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    txns (sys_ram sys) (sys_ram sys) ->
  Forall scalar_ram_load_store_success txns ->
  fetch_instr_direct reset_register_cfg h txns
    (FetchOk length raw (Some decoded) (hart_tlb h) fetched) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) reset_register_cfg
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
    h (HRetired, HBus txns) retired ->
  exists source_sys_final source_hart_final,
    source_hart_final = retire_to
      (write_xreg (set_icache (set_tlb h (hart_tlb h)) fetched)
        rd value) (bv_add_Z (hart_pc h) length) /\
    source_sys_final = scalar_source_board_tick
      (scalar_source_board source_hart_final sys (sys_ram sys)) /\
    hart_labeled_macro_step translate_addr_direct reset_register_cfg
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      h (sys_ram sys) (mkHartMacroObservation HRetired txns)
      source_hart_final (sys_ram sys) /\
    clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after)
      sys source_sys_final /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys source_sys_final /\
    board_mmio_trace board (macro_bus_trace (mkHartMacroObservation HRetired txns)) = [] /\
    icache_byte_matches_ram (sys_ram source_sys_final) (hart_icache source_hart_final).
Proof.
  intros board sys h retired Hram Hsuccess Hfetch Hstep.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache
    0x80000000 h (sys_ram sys) txns length raw
    (Some decoded) (hart_tlb h) fetched (sys_ram sys)
    ltac:(lia) (icache_byte_matches_ram_empty _) Hfetch Hram)) as Hcoherent.
  pose proof (scalar_successful_ram_transactions_routable board txns
      (sys_ram sys) (sys_ram sys) Hsuccess Hram) as Hrequests.
  assert (Hmmio : board_mmio_trace board txns = []).
  { apply sail_board_ram_traffic_projects_empty.
    unfold scalar_ram_macro_requests in Hrequests.
    eapply Forall_impl; [|exact Hrequests].
    intros [req resp] [Hrange _]. exact Hrange. }
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000
      ram disk sectors ltac:(lia)) as Hreset.
  assert (Hempty : hart_sbuf h = []).
  { exact (proj1 (proj2 scalar_board_reset_hart_quiescent)). }
  assert (Hdrain : hart_sbuf
      (retire_to (write_xreg (set_icache (set_tlb h (hart_tlb h)) fetched)
        rd value) (bv_add_Z (hart_pc h) length)) = []).
  { unfold retire_to, set_csr, set_pc, write_xreg, set_icache, set_tlb.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hempty. }
  pose proof (scalar_reset_source_labelled_round_from_step
      sys h HRetired txns
      (retire_to (write_xreg (set_icache (set_tlb h (hart_tlb h)) fetched)
        rd value) (bv_add_Z (hart_pc h) length))
      (scalar_exact_boundary_single_hart _ _ _ _ Hreset)
      (scalar_exact_boundary_hart0 _ _ _ _ Hreset) Hrequests Hempty
      Hstep Hram Hdrain Hmmio) as Hround.
  destruct Hround as (Hmacro & Hsilent & Hrelaxed & Hround_mmio).
  exists (scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys))), retired.
  split; [reflexivity|].
  split; [reflexivity|].
  refine (conj Hmacro (conj Hsilent (conj Hrelaxed (conj Hround_mmio _)))).
  unfold retired, retire_to, set_csr, set_pc, write_xreg, set_icache, set_tlb.
  destruct (bool_decide (bv_unsigned rd = 0)); exact Hcoherent.
Qed.
