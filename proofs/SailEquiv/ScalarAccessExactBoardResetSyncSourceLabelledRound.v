(** The labelled source round for cold-reset Machine ECALL and EBREAK. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ClockBridge
  ScalarAccessExactBoardResetSyncSourceFetch
  BareFetch
  ScalarAccessExactBoardResetAlignedFetch SeqMacro SeqMacroOutcome BoardMmioTrace
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace DirectRelaxedBoard
  ScalarAccessBoardExactPmaBoundary SailBoardInputs IrqEquivActive EcallEbreakEquiv_ActiveMacro.

Import ListNotations.
Open Scope Z_scope.

Local Definition reset_sync_label (k : MachineSyncInstruction) : HartOutcome :=
  HTrap false (sync_instruction_cause k)
    (sync_instruction_tval k (hart_pc scalar_board_reset_hart)).

Local Definition reset_sync_board := sail_rva20s64_board_config 0x80000000.
Local Definition reset_sync_cfg := board_to_platform_cfg reset_sync_board 0.

(** Generic seam: one exact source hart step, its RAM replay, and a quiet
    source buffer yield one labelled round followed by the single CLINT tick. *)
Lemma scalar_reset_source_labelled_round_from_step
    `{FloatOps} sys h label txns h1
    (Hsingle : scalar_source_single_hart sys)
    (Hhart : sys_harts sys !! 0%nat = Some h)
    (Hrequests : scalar_ram_macro_requests reset_sync_board txns)
    (Hempty : hart_sbuf h = [])
    (Hstep : hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome,event)) reset_sync_cfg
      (derive_irqs reset_sync_board sys 0) (clint_mtime (sys_clint sys)) h
      (label, HBus txns) h1)
    (Hram : bus_txns_step
      (ram_bus_step (vb_ram_base reset_sync_board) (vb_ram_size reset_sync_board))
      txns (sys_ram sys) (sys_ram sys))
    (Hdrain : hart_sbuf h1 = [])
    (Hmmio : board_mmio_trace reset_sync_board txns = []) :
  let sysfinal := scalar_source_board_tick
    (scalar_source_board h1 sys (sys_ram sys)) in
  hart_labeled_macro_step translate_addr_direct reset_sync_cfg
      (derive_irqs reset_sync_board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base reset_sync_board) (vb_ram_size reset_sync_board))
      h (sys_ram sys) (mkHartMacroObservation label txns) h1 (sys_ram sys) /\
  clos_refl_trans SysState
    (fun before after => sys_step reset_sync_board before EvSilent after) sys sysfinal /\
  clos_refl_trans SysState (relaxed_sail_board_step reset_sync_board) sys sysfinal /\
  board_mmio_trace reset_sync_board
      (macro_bus_trace (mkHartMacroObservation label txns)) = [].
Proof.
  intros sysfinal.
  assert (Hmacro : hart_labeled_macro_step translate_addr_direct reset_sync_cfg
      (derive_irqs reset_sync_board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base reset_sync_board) (vb_ram_size reset_sync_board))
      h (sys_ram sys) (mkHartMacroObservation label txns) h1 (sys_ram sys)).
  { assert (Hboundary : hart_labeled_boundary_action translate_addr_direct reset_sync_cfg
        (derive_irqs reset_sync_board sys 0) (clint_mtime (sys_clint sys)) h label
        (HBus txns) h1).
    { apply LabeledBoundaryBus. exact Hstep. }
    pose proof (LabeledMacro translate_addr_direct reset_sync_cfg
      (derive_irqs reset_sync_board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base reset_sync_board) (vb_ram_size reset_sync_board))
      h (sys_ram sys) label (HBus txns) h1 (sys_ram sys) (sys_ram sys)
      Hempty Hboundary Hram) as Hconstructed.
    rewrite Hdrain in Hconstructed.
    cbn [map hart_event_txns] in Hconstructed.
    rewrite app_nil_r, (set_sbuf_nil_of_empty h1 Hdrain) in Hconstructed.
    apply Hconstructed. constructor. }
  assert (Hsilent : clos_refl_trans SysState
      (fun before after => sys_step reset_sync_board before EvSilent after)
      sys sysfinal).
  { unfold sysfinal.
    exact (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000
      (scalar_sail_board_ram_trace_routes _) sys h h1
      (mkHartMacroObservation label txns) (sys_ram sys)
      Hsingle Hhart Hrequests Hmacro). }
  split; [exact Hmacro|].
  split; [exact Hsilent|].
  split.
  - eapply sail_board_silent_schedule_in_relaxed_board.
    + reflexivity.
    + exact Hsilent.
  - exact Hmmio.
Qed.

(** Concrete cold-reset instance.  The endpoint is the exact [apply_trap]
    result from the source fetch-step theorem.  The raw fetch's RAM replay is
    obtained from the same checked bare 32-bit fetch provider. *)
Theorem scalar_exact_board_reset_sync_source_labelled_round `{FloatOps}
    ram disk sectors (k : MachineSyncInstruction)
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) = sync_instruction_word k) :
  let board := reset_sync_board in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let txns := fetch32_txns ram (hart_pc h) in
  exists filled source_sys_final source_hart_final,
    source_hart_final = apply_trap (set_icache (set_tlb h (hart_tlb h)) filled)
      false (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h)) /\
    source_sys_final = scalar_source_board_tick
      (scalar_source_board source_hart_final sys (sys_ram sys)) /\
    hart_labeled_macro_step translate_addr_direct reset_sync_cfg
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      h (sys_ram sys) (mkHartMacroObservation (reset_sync_label k) txns)
      source_hart_final (sys_ram sys) /\
    clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after) sys source_sys_final /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys source_sys_final /\
    board_mmio_trace board (macro_bus_trace
      (mkHartMacroObservation (reset_sync_label k) txns)) = [].
Proof.
  intros board sys h txns.
  destruct (scalar_exact_board_reset_sync_source_fetch_step ram disk sectors k Hword)
    as (filled & _tf & Hfetch & _Hsail_fetch & Hstep).
  assert (Hbits : bv_extract 0 2
      (ram_word32 ram (hart_pc scalar_board_reset_hart)) = Z_to_bv 2 3).
  { rewrite Hword. destruct k; apply bv_eq; vm_compute; reflexivity. }
  destruct (scalar_exact_board_reset_fencei_lean_fetch ram disk sectors Hbits)
    as (_filled_raw & _tf_raw & _Hfetch_raw & Hram & _Hcoherent & _Hsail & _Hhart & _Hcache).
  assert (Hdrain : hart_sbuf
      (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled) false
        (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h))) = []).
  { cbn [apply_trap set_icache set_tlb].
    exact (proj1 (proj2 scalar_board_reset_hart_quiescent)). }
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
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors
    ltac:(lia)) as Hreset.
  pose proof (scalar_reset_source_labelled_round_from_step sys h
    (reset_sync_label k) txns
    (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled) false
      (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h)))
    (scalar_exact_boundary_single_hart _ _ _ _ Hreset)
    (scalar_exact_boundary_hart0 _ _ _ _ Hreset) Hrequests
    (proj1 (proj2 scalar_board_reset_hart_quiescent)) Hstep Hram Hdrain Hmmio)
    as Hschedule.
  exists filled,
    (scalar_source_board_tick (scalar_source_board
      (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled) false
        (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h)))
      sys (sys_ram sys))),
    (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled) false
      (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h))).
  split; [reflexivity|].
  split; [reflexivity|].
  exact Hschedule.
Qed.
