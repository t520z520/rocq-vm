(** * Routed source labels for a matched board macro *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacro StoreBuffer
  SeqMacroOutcome BoundaryOutcomeAgreement SailPhysicalBus SailScalarPhysicalBus BoardMmioTrace
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardBoundary
  ScalarAccessBoardBoundaryComposition.

Open Scope Z_scope.

Section LabeledBoard.
Context `{FloatOps}.

(** The source device state visible to a hart step is committed only after
    both the instruction's transactions and its store-buffer drains. *)
Record scalar_board_labeled_macro_execution (board : VirtBoardConfig) step_no
    (sys : SysState) h s observation (sys' : SysState) h' s' : Prop := {
  scalar_labeled_board_macro : scalar_board_macro_execution board step_no sys h s sys' h' s';
  scalar_labeled_source_macro : exists bus_after,
    hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      (bus_route_step board (MasterHart 0)) h sys observation h' bus_after /\
    sys' = scalar_source_board_tick (scalar_source_board h' bus_after (sys_ram bus_after));
  scalar_labeled_generated_macro : exists waiting trace,
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting s'
      (mkSailPhysicalMemory (sys_rom sys') (sys_ram sys')) trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) step_no false
      s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting trace
      (macro_boundary_outcome observation)
}.

Theorem scalar_ram_labeled_macro_routes ram_size sys h h' observation next_ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  scalar_source_single_hart sys ->
  scalar_ram_macro_requests board (macro_bus_trace observation) ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus
    h (sys_ram sys) observation h' next_ram ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime
    (bus_route_step board (MasterHart 0)) h sys observation h'
    (scalar_source_board_ram sys next_ram).
Proof.
  intros board cfg irqs mtime bus Hsingle Hrequests Hmacro.
  inversion Hmacro as [initial initial_ram outcome event h1 ram1 ram2 Hempty Hboundary Hbus Hdrain].
  subst initial initial_ram observation h' next_ram.
  cbn in Hrequests. apply Forall_app in Hrequests as [Hfetch Hdrains].
  pose proof (scalar_sail_board_ram_trace_routes ram_size) as Hroute.
  pose proof (Hroute _ sys ram1 Hsingle Hfetch Hbus) as Hbus'.
  assert (Hsingle' : scalar_source_single_hart (scalar_source_board_ram sys ram1)) by exact Hsingle.
  pose proof (Hroute _ (scalar_source_board_ram sys ram1) ram2 Hsingle' Hdrains Hdrain) as Hdrain'.
  eapply LabeledMacro with (b1 := scalar_source_board_ram sys ram1); eassumption.
Qed.

Theorem scalar_sail_board_labeled_macro_from_ram ram_size step_no sys h s observation h' s'
    next_ram waiting trace :
  let board := sail_rva20s64_board_config ram_size in
  let sys' := scalar_source_board_tick (scalar_source_board h' sys next_ram) in
  let before := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let after := mkSailPhysicalMemory (sys_rom sys) next_ram in
  R_scalar_board_boundary sys h s ->
  scalar_board_macro_execution board step_no sys h s sys' h' s' ->
  Forall scalar_ram_load_store_success (macro_bus_trace observation) ->
  hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    h (sys_ram sys) observation h' next_ram ->
  sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
    s before waiting s' after trace ->
  sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) step_no false s before waiting trace
    (macro_boundary_outcome observation) ->
  scalar_board_labeled_macro_execution board step_no sys h s observation sys' h' s' /\
  board_mmio_trace board (macro_bus_trace observation) = nil.
Proof.
  intros board sys' before after Hboundary Hmatched Hordinary Hsource Hsail Hobs.
  pose proof (scalar_hart_ram_macro_trace_routable board _ _ _ _ _ _ _ _ Hordinary Hsource)
    as Hroutes.
  split.
  - constructor; [exact Hmatched| |now exists waiting, trace].
    exists (scalar_source_board_ram sys next_ram). split; [|reflexivity].
    eapply scalar_ram_labeled_macro_routes; [exact (scalar_boundary_single_hart _ _ _ Hboundary)|eassumption|exact Hsource].
  - apply sail_board_ram_traffic_projects_empty.
    eapply Forall_impl; [|exact Hroutes]. intros [req resp] [Hrange _]. exact Hrange.
Qed.
End LabeledBoard.
