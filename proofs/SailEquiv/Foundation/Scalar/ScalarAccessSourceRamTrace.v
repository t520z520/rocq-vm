(** * Routing premises for successful scalar RAM traces *)
From Stdlib Require Import List.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SeqMacro SeqMacroOutcome StoreBuffer RamChunks
  ScalarAccessSourceBoardMacro ScalarAccessBoardRamRoute.

Import ListNotations.

Definition scalar_ram_load_store_success (t : BusTxn) : Prop :=
  (match fst t with BusAMO _ _ _ _ => False | _ => True end) /\
  exists value, snd t = BusOk value.

Lemma scalar_successful_ram_transactions_routable board ts ram ram' :
  Forall scalar_ram_load_store_success ts ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) ts ram ram' ->
  scalar_ram_macro_requests board ts.
Proof.
  intros Hsuccess Hbus. revert Hsuccess.
  induction Hbus as [s|req response ts s s1 s2 Hroute Hnext IH]; intro Hsuccess.
  - constructor.
  - inversion Hsuccess as [|t rest Haccess Hsuffix]; subst t rest.
    destruct Haccess as (Hordinary & payload & Hvalue).
    cbn in Hvalue. subst response. constructor; [|now apply IH].
    split; [|exact Hordinary]. inversion Hroute; subst; assumption.
Qed.

Lemma scalar_sv39_success_walk_load_store_trace cfg cs eff acc va level table trace leaf :
  sv39_ptw cfg cs eff acc va level table trace (Some leaf) None ->
  Forall scalar_ram_load_store_success trace.
Proof.
  intros Hwalk. remember (Some leaf) as result eqn:Hresult.
  remember (@None Exception) as fault eqn:Hfault.
  induction Hwalk; try discriminate.
  - constructor; [split; [exact I|eexists; reflexivity]|constructor].
  - constructor; [split; [exact I|eexists; reflexivity]|]. auto.
Qed.

Lemma scalar_direct_success_translation_load_store_trace cfg cs tlb priv acc va trace pa tlb' :
  translate_addr_direct cfg cs tlb priv acc va trace (TransOk pa tlb') ->
  Forall scalar_ram_load_store_success trace.
Proof.
  inversion 1; subst; try constructor.
  eapply scalar_sv39_success_walk_load_store_trace. eassumption.
Qed.

Lemma scalar_hart_ram_macro_trace_routable `{FloatOps} board cfg irqs mtime h h' obs ram ram' :
  Forall scalar_ram_load_store_success (macro_bus_trace obs) ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime
    (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram obs h' ram' ->
  scalar_ram_macro_requests board (macro_bus_trace obs).
Proof.
  intros Hsuccess Hmacro.
  eapply scalar_successful_ram_transactions_routable; [exact Hsuccess|].
  destruct Hmacro. cbn. eapply bus_txns_step_append; eassumption.
Qed.

Lemma scalar_ram_read_txn_success ram kind chunk :
  scalar_ram_load_store_success (ram_read_txn ram kind chunk).
Proof. destruct chunk. split; [exact I|eexists; reflexivity]. Qed.

Lemma scalar_drain_trace_succeeds entries :
  Forall scalar_ram_load_store_success (map drain_txn entries).
Proof.
  induction entries as [|entry rest IH]; [constructor|].
  constructor; [split; [exact I|eexists; reflexivity]|exact IH].
Qed.

Lemma scalar_sail_board_ram_trace_routes ram_size :
  scalar_source_ram_route_agrees (sail_rva20s64_board_config ram_size).
Proof.
  intros ts sys ram Hsingle Hrequests Hbus.
  apply scalar_sail_board_ram_txns_route; [exact Hsingle| |exact Hbus].
  eapply Forall_impl; [|exact Hrequests].
  intros [req resp] [Hrange Hordinary]. now split.
Qed.
