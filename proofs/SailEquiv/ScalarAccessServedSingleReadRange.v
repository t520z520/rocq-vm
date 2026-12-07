(** * Recover a served direct walk and physical checks from a successful read *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessReadRangePolicyTrace
  ScalarAccessSourceFetchReadPrefix.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_served_singleton_read_route base size cfg cs priv tlb va len
    txns bytes final_tlb ram :
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)] txns
    (LoadOk bytes final_tlb) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  exists pa attrs walk reads,
    txns = walk ++ reads /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa final_tlb) /\
    pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some attrs /\
    scalar_first_denied
      (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa len attrs) = None /\
    scalar_read_chunks []
      (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa len attrs)
      reads (inl bytes) /\
    bus_txns_step (ram_bus_step base size) walk ram ram /\
    bus_txns_step (ram_bus_step base size) reads ram ram.
Proof.
  intros Hsource Hbus.
  inversion Hsource as
    [tlb0
    | tlb0 va0 len0 rest walk exc Hwalk
    | tlb0 va0 len0 rest walk pa mid_tlb Hwalk Hpma
    | tlb0 va0 len0 rest walk pa mid_tlb attrs reads fault Hwalk Hpma Hmode Hchunks
    | tlb0 va0 len0 rest walk pa mid_tlb attrs reads loaded tail result
      Hwalk Hpma Hmode Hchunks Htail];
    subst; try discriminate.
  destruct result as [later tlb_later|exc fault tlb_fault]; try discriminate.
  inversion Htail; subst.
  repeat match goal with
    | H : LoadOk _ _ = LoadOk _ _ |- _ => inversion H; clear H; subst
  end.
  rewrite !app_nil_r in Hbus |- *.
  destruct (scalar_ram_read_prefix base size walk reads ram ram
    (scalar_source_translation_only_loads cfg cs tlb priv AccLoad va walk (TransOk pa final_tlb) Hwalk)
    Hbus)
    as (Hwalk_bus & Hreads_bus).
  exists pa, attrs, walk, reads.
  rewrite (app_nil_r loaded).
  exact (conj eq_refl (conj Hwalk (conj Hpma
    (conj (scalar_read_chunks_success_first_denied_none _ _ _ _ Hchunks)
          (conj Hchunks (conj Hwalk_bus Hreads_bus)))))).
Qed.
