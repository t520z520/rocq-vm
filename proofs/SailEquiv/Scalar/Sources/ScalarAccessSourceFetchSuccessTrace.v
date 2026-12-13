(** Successful source instruction fetches have no failed bus responses. *)
From Stdlib Require Import List.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.

Import ListNotations.

(** The relation itself records BusOk for a physical halfword hit.  Successful
    translation traces also consist entirely of successful page-table reads. *)
Lemma scalar_source_successful_half_fetch_trace cfg cs tlb ic priv va txns half tlb' ic' :
  fetch_half_using translate_addr_direct cfg cs tlb ic priv va txns
    (HalfOk half tlb' ic') ->
  Forall scalar_ram_load_store_success txns.
Proof.
  intro Hfetch.
  inversion Hfetch; subst; try discriminate.
  - eapply scalar_direct_success_translation_load_store_trace; eassumption.
  - apply Forall_app. split.
    + eapply scalar_direct_success_translation_load_store_trace; eassumption.
    + constructor.
      * split; [exact I|]. eexists. reflexivity.
      * constructor.
Qed.

(** This is independent of a particular RAM aperture: successful source fetch
    constructors rule out BusFault, while successful Sv39 walks are BusOk. *)
Theorem scalar_source_successful_fetch_trace cfg h txns len raw decoded tlb' ic' :
  fetch_instr_direct cfg h txns (FetchOk len raw decoded tlb' ic') ->
  Forall scalar_ram_load_store_success txns.
Proof.
  intro Hfetch.
  inversion Hfetch; subst; try discriminate.
  - eapply scalar_source_successful_half_fetch_trace; eassumption.
  - apply Forall_app. split.
    + eapply scalar_source_successful_half_fetch_trace; eassumption.
    + eapply scalar_source_successful_half_fetch_trace; eassumption.
Qed.
