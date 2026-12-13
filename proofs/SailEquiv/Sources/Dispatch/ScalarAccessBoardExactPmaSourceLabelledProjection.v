(** * Erase generated runs from exact-board labelled replay *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import CLINT Interface RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome BoardMmioTrace
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaDataOutcomeSchedule ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_exact_board_source_fetch_projects_empty h ram txns result :
  let board := sail_rva20s64_board_config 0x80000000 in
  fetch_instr_direct (board_to_platform_cfg board 0) h txns result ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) txns ram ram ->
  board_mmio_trace board txns = [].
Proof.
  intros board Hfetch Hbus.
  pose proof (scalar_exact_board_fetch_trace_success h ram txns result Hfetch Hbus) as Hsuccess.
  pose proof (scalar_successful_ram_transactions_routable board txns ram ram Hsuccess Hbus)
    as Hrequests.
  apply sail_board_ram_traffic_projects_empty.
  clear Hfetch Hbus Hsuccess.
  unfold ScalarAccessSourceBoardMacro.scalar_ram_macro_requests in Hrequests.
  induction Hrequests as [|txn tail [Haddress _] Htail IH].
  - constructor.
  - constructor; assumption.
Qed.

Section SourceLabels.
Context `{FloatOps}.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Definition scalar_exact_board_source_labelled_round sys h observation sys' h' : Prop :=
  (hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
     (clint_mtime (sys_clint sys)) (ram_bus_step (vb_ram_base board) (vb_ram_size board))
     h (sys_ram sys) observation h' (sys_ram sys') \/
   exists after_bus,
     hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
       (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0))
       h sys observation h' after_bus) /\
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys'.

Inductive scalar_exact_board_source_labelled_schedule :
    SysState -> HartState -> list (HartMacroObservation * list BusTxn) -> SysState -> HartState -> Prop :=
| ScalarSourceLabelledDone sys h :
    scalar_exact_board_source_labelled_schedule sys h [] sys h
| ScalarSourceLabelledNext sys h observation sys' h' tail sysf hf :
    scalar_exact_board_source_labelled_round sys h observation sys' h' ->
    scalar_exact_board_source_labelled_schedule sys' h' tail sysf hf ->
    scalar_exact_board_source_labelled_schedule sys h
      ((observation, board_mmio_trace board (macro_bus_trace observation)) :: tail) sysf hf.

Theorem scalar_exact_board_mmio_trace_schedule_projects_source initial_ram disk sectors
    sys h s inputs boundaries observations sysf hf :
  scalar_exact_board_mmio_trace_schedule initial_ram disk sectors sys h s
    inputs boundaries observations sysf hf ->
  scalar_exact_board_source_labelled_schedule sys h observations sysf hf.
Proof.
  induction 1 as [sys h s | sys h s i waiting sys1 h1 s1 trace observation
    inputs boundaries observations sysf hf _ Hround _ IH].
  - constructor.
  - econstructor; [|exact IH].
    destruct Hround as [obs device Hlegacy |
      obs prefix fault width tval Hsource _ _ _ _ Hclock |
      obs prefix fault width value tval after_store Hsource _ _ _ _ Hclock |
      obs prefix fault Hsource _ _ _ _ Hclock |
      obs fault Hsource _ _ _ Hclock].
    + destruct Hlegacy as [legacy_obs [Hsource _ Hclock _ _] |
        data legacy_obs txn [Hsource _ _ _ _ Hclock _] | legacy_obs Hsource _ Hclock].
      * split; [now left|].
        destruct Hclock as [[Hschedule _ _] _]. exact Hschedule.
      * split; [right; now exists data|].
        destruct Hclock as [[Hschedule _ _] _]. exact Hschedule.
      * split; [now left|].
        destruct Hclock as [[Hschedule _ _] _]. exact Hschedule.
    + split; [right; now exists sys|].
      destruct Hclock as [[Hschedule _ _] _]. exact Hschedule.
    + split; [right; now exists after_store|].
      destruct Hclock as [[Hschedule _ _] _]. exact Hschedule.
    + split; [right; now exists sys|].
      destruct Hclock as [[Hschedule _ _] _]. exact Hschedule.
    + split; [right; now exists sys|].
      destruct Hclock as [[Hschedule _ _] _]. exact Hschedule.
Qed.
End SourceLabels.
