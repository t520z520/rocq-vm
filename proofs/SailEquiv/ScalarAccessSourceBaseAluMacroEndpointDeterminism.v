From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Platform Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart Decode FloatOps Sv39.
From RocqVMProofs.SailEquiv Require Import DecodedBaseALU ICacheBoundary SeqMacroOutcome
  ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessSourceFetchObservationDeterminism
  ScalarAccessSourceBaseAluMacroClassifiedCertificate.

(** Independently supplied successful BaseALU macros from the same coherent
    entry boundary have the same source hart endpoint.  The classified macro
    result identifies each actual instruction fetch; fetch observation
    determinism fixes its TLB, and the checked cache determinism theorem fixes
    its updated I-cache. *)
Theorem scalar_source_basealu_macro_endpoint_deterministic
    `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    (base size : Z) (h : HartState) (ram : RamState)
    (h1 h2 : HartState) (final1 final2 : RamState)
    (macro_txns1 macro_txns2 canonical_txns : list BusTxn)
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
    (mkHartMacroObservation HRetired macro_txns1) h1 final1 ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime
    (ram_bus_step base size) h ram
    (mkHartMacroObservation HRetired macro_txns2) h2 final2 ->
  h1 = h2 /\ final1 = final2.
Proof.
  intros Hrange Hcoherent Hcanonical Hcanonical_bus Hmacro1 Hmacro2.
  destruct (scalar_source_basealu_macro_classified_certificate
      cfg irqs mtime base size h ram h1 final1 macro_txns1 canonical_txns
      raw tlb canonical_ic c rd Hrange Hcoherent Hcanonical Hcanonical_bus Hmacro1)
    as (fetch1 & tlb1 & ic1 & Hfetch1 & _ & Hendpoint1 & Hfinal1 & Hbus1 & _ & _).
  destruct (scalar_source_basealu_macro_classified_certificate
      cfg irqs mtime base size h ram h2 final2 macro_txns2 canonical_txns
      raw tlb canonical_ic c rd Hrange Hcoherent Hcanonical Hcanonical_bus Hmacro2)
    as (fetch2 & tlb2 & ic2 & Hfetch2 & _ & Hendpoint2 & Hfinal2 & Hbus2 & _ & _).
  assert (Hdecode : decode32 raw = Some (vm_base_alu c rd)).
  { inversion Hcanonical; subst. reflexivity. }
  assert (Htlb : tlb1 = tlb2).
  {
    pose proof (scalar_source_coherent_fetch_observation_deterministic
      cfg h base size ram fetch1 fetch2
      (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb1 ic1)
      (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb2 ic2)
      ram ram Hrange Hcoherent Hfetch1 Hfetch2 Hbus1 Hbus2) as Hobs.
    cbn [scalar_source_fetch_observation] in Hobs.
    now inversion Hobs.
  }
  assert (Hic : ic1 = ic2).
  {
    assert (Hfetch1' : fetch_instr_direct cfg h fetch1
        (FetchOk 4 raw (decode32 raw) tlb1 ic1))
      by (rewrite Hdecode; exact Hfetch1).
    assert (Hfetch2' : fetch_instr_direct cfg h fetch2
        (FetchOk 4 raw (decode32 raw) tlb2 ic2))
      by (rewrite Hdecode; exact Hfetch2).
    exact (scalar_source_coherent_base_fetch_cache_deterministic
      cfg h base size ram fetch1 raw tlb1 ic1 fetch2 raw tlb2 ic2 ram ram
      Hrange Hcoherent Hfetch1' Hfetch2' Hbus1 Hbus2).
  }
  split.
  - rewrite Hendpoint1, Hendpoint2, Htlb, Hic. reflexivity.
  - now rewrite Hfinal1, Hfinal2.
Qed.
