From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Platform Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps Sv39 Ast Decode.
From RocqVMProofs.SailEquiv Require Import DecodedBaseALU ICacheBoundary SeqMacro SeqMacroOutcome
  StepEquiv_RHartPres
  ScalarAccessSourceFetchReadPrefix ScalarAccessSourceRamTrace
  ScalarAccessSourceRamWriteDeterminism
  ScalarAccessSourceRetiredStepFetchPrefix
  ScalarAccessSourceLabeledMacroRetiredComponents
  ScalarAccessSourceBaseAluStepClassifier.

Import ListNotations.

Local Lemma scalar_basealu_half_fetch_success cfg cs tlb ic priv va txns half tlb' ic' :
  fetch_half_using translate_addr_direct cfg cs tlb ic priv va txns
    (HalfOk half tlb' ic') ->
  Forall scalar_ram_load_store_success txns.
Proof.
  inversion 1; subst.
  - eapply scalar_direct_success_translation_load_store_trace. eassumption.
  - apply Forall_app. split.
    + eapply scalar_direct_success_translation_load_store_trace. eassumption.
    + constructor; [split; [exact I|eexists; reflexivity]|constructor].
Qed.

Local Lemma scalar_basealu_fetch_success cfg h txns len raw instr tlb ic :
  fetch_instr_direct cfg h txns (FetchOk len raw instr tlb ic) ->
  Forall scalar_ram_load_store_success txns.
Proof.
  inversion 1; subst.
  - eapply scalar_basealu_half_fetch_success. eassumption.
  - apply Forall_app. split; eapply scalar_basealu_half_fetch_success; eassumption.
Qed.

(** A coherent canonical BaseALU fetch classifies the retired boundary step
    inside an observed macro.  Consequently the observed trace is just the
    successful RAM-backed instruction fetch, its RAM is unchanged, and the
    source endpoint is the classified BaseALU retirement endpoint. *)
Theorem scalar_source_basealu_macro_classified_certificate
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (h : HartState) (ram : RamState)
    (h' : HartState) (final : RamState) (macro_txns canonical_txns : list BusTxn)
    (raw : word32) (tlb : TlbState) (canonical_ic : ICacheState)
    (c : BaseALU) (rd : reg_id) :
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains base size pa W2 = true) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct cfg h canonical_txns
    (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb canonical_ic) ->
  bus_txns_step (ram_bus_step base size) canonical_txns ram ram ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime
    (ram_bus_step base size) h ram
    (mkHartMacroObservation HRetired macro_txns) h' final ->
  exists fetch_txns actual_tlb actual_ic,
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 4 raw (Some (vm_base_alu c rd)) actual_tlb actual_ic) /\
    macro_txns = fetch_txns /\
    h' = set_sbuf (retire_base_alu h c rd actual_tlb actual_ic 4) [] /\
    final = ram /\
    bus_txns_step (ram_bus_step base size) fetch_txns ram ram /\
    Forall ScalarAccessSourceFetchReadPrefix.ram_load_transaction macro_txns /\
    Forall scalar_ram_load_store_success macro_txns.
Proof.
  intros Hrange Hcoherent Hcanonical Hcanonical_bus Hmacro.
  destruct (scalar_source_labeled_macro_retired_components
      cfg irqs mtime base size h ram h' final macro_txns Hmacro)
    as (events & boundary & drains & middle & Hstep & Hbus & Hdrain &
      Hboundary & Hdrains & Hconcat).
  destruct (scalar_source_basealu_retired_step_classified
      cfg irqs mtime base size h ram middle canonical_txns events raw c rd
      tlb canonical_ic boundary Hrange Hcoherent Hcanonical Hcanonical_bus
      Hstep Hbus)
    as (fetch_txns & actual_tlb & actual_ic & Hfetch & Hevents & Hendpoint).
  assert (Hfetch_loads : Forall
      ScalarAccessSourceFetchReadPrefix.ram_load_transaction fetch_txns).
  { eapply ScalarAccessSourceRetiredStepFetchPrefix.scalar_retired_step_fetch_only_loads. exact Hfetch. }
  rewrite Hevents in Hbus.
  assert (Hfetch_bus : bus_txns_step (ram_bus_step base size) fetch_txns ram ram).
  {
    rewrite <- (app_nil_r fetch_txns) in Hbus.
    destruct (ScalarAccessSourceFetchReadPrefix.scalar_ram_read_prefix
      base size fetch_txns [] ram middle Hfetch_loads Hbus)
      as [Hprefix Hsuffix].
    inversion Hsuffix; subst. exact Hprefix.
  }
  assert (Hmiddle : middle = ram).
  { exact (scalar_ram_bus_txns_deterministic base size fetch_txns ram
      middle ram Hbus Hfetch_bus). }
  assert (Hinitial_empty : hart_sbuf h = []).
  { inversion Hmacro; subst; assumption. }
  assert (Hboundary_empty : hart_sbuf boundary = []).
  { rewrite Hendpoint, retire_base_alu_sbuf. exact Hinitial_empty. }
  assert (Hdrains_nil : drains = []).
  { rewrite Hboundary_empty in Hdrains. cbn in Hdrains. exact Hdrains. }
  assert (Hfinal : final = ram).
  { rewrite Hdrains_nil in Hdrain. cbn in Hdrain.
    rewrite Hmiddle in Hdrain. inversion Hdrain; reflexivity. }
  assert (Htrace : macro_txns = fetch_txns).
  { rewrite Hevents, Hdrains_nil in Hconcat. rewrite app_nil_r in Hconcat. exact Hconcat. }
  exists fetch_txns, actual_tlb, actual_ic.
  split; [exact Hfetch|].
  split; [exact Htrace|].
  split; [now rewrite Hboundary, Hendpoint|].
  split; [exact Hfinal|].
  split; [exact Hfetch_bus|].
  split; [now rewrite Htrace|].
  rewrite Htrace. eapply scalar_basealu_fetch_success;
    eassumption.
Qed.
