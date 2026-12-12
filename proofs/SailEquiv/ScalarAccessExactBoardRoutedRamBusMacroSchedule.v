(** Combine the exact-board router trace frame with the checked direct-RAM
    macro and source-board drain schedule. *)
From Stdlib Require Import List ZArith Lia Relations.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacro SeqMacroOutcome StoreBuffer
  ScalarAccessBoardRamRoute ScalarAccessSourceRoutedRamBusMacro
  ScalarAccessSourceBoardMacro ScalarAccessExactBoardRamRouteTraceFrame.

Import ListNotations.
Open Scope Z_scope.

Section ExactBoardRoutedMacro.
Context `{FloatOps}.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition route := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.

Local Lemma scalar_route_agrees_for_no_amo : scalar_source_ram_route_agrees board.
Proof.
  unfold scalar_source_ram_route_agrees.
  intros txns sys ram Hsingle Hrequests Hram.
  unfold scalar_ram_macro_requests in Hrequests.
  assert (Htyped : Forall (scalar_board_ram_txn board) txns).
  { rewrite Forall_forall in Hrequests |- *.
    intros [req resp] Hin.
    specialize (Hrequests (req, resp) Hin).
    destruct Hrequests as [Hrange Hnotamo]. simpl in *.
    split.
    - destruct req; simpl in Hnotamo |- *; try contradiction; exact I.
    - exact Hrange. }
  exact (scalar_sail_board_ram_txns_route 0x80000000 txns sys ram
    Hsingle Htyped Hram).
Qed.

Local Lemma scalar_drain_range_implies_ram_requests entries :
  Forall (fun t => req_in_range 0x80000000 0x80000000 (fst t) = true)
    (map drain_txn entries) ->
  scalar_ram_macro_requests board (map drain_txn entries).
Proof.
  unfold scalar_ram_macro_requests.
  induction entries as [|entry rest IH]; simpl; intro Hrange.
  - constructor.
  - inversion Hrange; subst. constructor.
    + split; [assumption|exact I].
    + now apply IH.
Qed.

Theorem scalar_exact_board_routed_ram_bus_macro_schedule
    sys h body route_body route_drain txns :
  (forall hid, hid <> 0%nat -> sys_harts sys !! hid = None) ->
  sys_harts sys !! 0%nat = Some h ->
  hart_sbuf h = [] ->
  board_hart_step board 0%nat sys h (HBus txns) body ->
  Forall (fun t => req_in_range 0x80000000 0x80000000 (fst t) = true) txns ->
  bus_txns_step route txns sys route_body ->
  Forall (fun t => req_in_range 0x80000000 0x80000000 (fst t) = true)
    (map drain_txn (hart_sbuf body)) ->
  bus_txns_step route (map drain_txn (hart_sbuf body))
    (BuildSysState (<[0%nat := body]> (sys_harts route_body))
      (sys_rom route_body) (sys_ram route_body) (sys_clint route_body)
      (sys_plic route_body) (sys_uart route_body) (sys_blk route_body) (sys_sig route_body))
    route_drain ->
  exists outcome,
    hart_labeled_macro_step translate_addr_direct
      (board_to_platform_cfg board 0%nat) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) ram_bus h (sys_ram sys)
      (mkHartMacroObservation outcome
        (txns ++ map drain_txn (hart_sbuf body)))
      (set_sbuf body []) (sys_ram route_drain) /\
    clos_refl_trans SysState
      (fun s s' => sys_step board s EvSilent s') sys
      (scalar_source_board_tick (scalar_source_board (set_sbuf body []) sys (sys_ram route_drain))).
Proof.
  intros Hsingle Hhart Hempty Hbody Hbody_range Hbody_route Hdrain_range Hdrain_route.
  destruct (scalar_exact_board_ram_hartbus_replacement_frame
    0x80000000 sys route_body body txns ltac:(lia) Hsingle Hbody_range Hbody_route)
    as (ram_body & Hbody_direct & Hfields).
  set (after_body := BuildSysState (<[0%nat := body]> (sys_harts route_body))
    (sys_rom route_body) (sys_ram route_body) (sys_clint route_body)
    (sys_plic route_body) (sys_uart route_body) (sys_blk route_body) (sys_sig route_body))
    in *.
  change (sys_rom after_body = sys_rom sys /\
    sys_ram after_body = ram_body /\ sys_clint after_body = sys_clint sys /\
    sys_plic after_body = sys_plic sys /\ sys_uart after_body = sys_uart sys /\
    sys_blk after_body = sys_blk sys /\ sys_sig after_body = sys_sig sys /\
    sys_harts after_body = <[0%nat := body]> (sys_harts sys) /\
    scalar_source_single_hart after_body) in Hfields.
  destruct Hfields as (Hrom & Hram & Hclint & Hplic & Huart & Hblk & Hsig & Hharts & Hsingle').
  assert (Hafter : after_body = scalar_source_board body sys ram_body).
  { unfold scalar_source_board.
    destruct after_body. cbn in *. subst. reflexivity. }
  destruct (scalar_exact_board_ram_routed_trace_frame 0x80000000
    after_body route_drain (map drain_txn (hart_sbuf body)) ltac:(lia)
    Hsingle' Hdrain_range Hdrain_route) as (ram_final & Hdrain & Hfinal & _).
  pose proof (scalar_drain_range_implies_ram_requests _ Hdrain_range)
    as Hdrain_requests.
  pose proof Hdrain as Hdrain_direct.
  rewrite Hram, <- Hfinal in Hdrain_direct.
  destruct (scalar_source_routed_ram_bus_macro sys h body
    (scalar_source_board_ram sys ram_body) route_drain txns Hempty Hbody
    Hbody_direct Hdrain_direct) as (outcome & Hmacro).
  exists outcome. split; [exact Hmacro|].
  eapply rt_trans with (y := after_body).
  - apply rt_step. unfold after_body. eapply Sys_HartBus; eassumption.
  - eapply rt_trans.
    + exact (ScalarAccessSourceBoardMacro.scalar_sail_board_store_buffer_schedule
        0x80000000 scalar_route_agrees_for_no_amo after_body body
        (hart_sbuf body) (sys_ram route_drain) Hsingle'
        ltac:(rewrite Hafter; apply lookup_insert_eq) eq_refl Hdrain_requests
        ltac:(rewrite Hfinal; exact Hdrain)).
    + rewrite Hafter.
      rewrite ScalarAccessSourceBoardMacro.scalar_source_board_overwrite.
      apply rt_step. apply Sys_ClintTick.
Qed.

End ExactBoardRoutedMacro.
