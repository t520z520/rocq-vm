(** * Decompose two successful served scalar read ranges *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceFetchReadPrefix.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_read_chunks_only_loads sbuf checks reads result :
  scalar_read_chunks sbuf checks reads result ->
  Forall ram_load_transaction reads.
Proof. induction 1; repeat constructor; assumption. Qed.

Theorem scalar_served_two_read_ranges base size cfg cs priv tlb va_low len_low va_high len_high
    txns bytes final_tlb ram :
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    [(va_low, len_low); (va_high, len_high)] txns (LoadOk bytes final_tlb) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  exists mid_tlb prefix suffix low high,
    txns = prefix ++ suffix /\ bytes = low ++ high /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      [(va_low, len_low)] prefix (LoadOk low mid_tlb) /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] mid_tlb
      [(va_high, len_high)] suffix (LoadOk high final_tlb) /\
    bus_txns_step (ram_bus_step base size) prefix ram ram /\
    bus_txns_step (ram_bus_step base size) suffix ram ram.
Proof.
  intros Hsource Hbus.
  inversion Hsource as
    [tlb0
    | tlb0 va0 len0 rest walk exc Hwalk
    | tlb0 va0 len0 rest walk pa mid_tlb Hwalk Hpma
    | tlb0 va0 len0 rest walk pa mid_tlb attrs reads fault Hwalk Hpma Hmode Hchunks
    | tlb0 va0 len0 rest walk pa mid_tlb attrs reads low suffix result
      Hwalk Hpma Hmode Hchunks Htail];
    subst; try discriminate.
  destruct result as [high tlb_high|exc fault tlb_fault]; cbn beta iota zeta in *; try discriminate.
  repeat match goal with
  | H : LoadOk _ _ = LoadOk _ _ |- _ => inversion H; clear H; subst
  end.
  rewrite app_assoc in Hbus |- *.
  assert (Hprefix_loads : Forall ram_load_transaction (walk ++ reads)).
  { apply Forall_app. split.
    - eapply scalar_source_translation_only_loads; exact Hwalk.
    - eapply scalar_read_chunks_only_loads; exact Hchunks. }
  destruct (scalar_ram_read_prefix base size (walk ++ reads) suffix ram ram Hprefix_loads Hbus)
    as (Hprefix & Hsuffix).
  exists mid_tlb, (walk ++ reads), suffix, low, high.
  refine (conj eq_refl (conj eq_refl (conj _ (conj Htail (conj Hprefix Hsuffix))))).
  replace (walk ++ reads) with (walk ++ reads ++ []) by now rewrite app_nil_r.
  replace (LoadOk low mid_tlb) with (LoadOk (low ++ []) mid_tlb) by now rewrite app_nil_r.
  eapply ScalarReadRangesNext with (result := LoadOk [] mid_tlb); try eassumption.
  constructor.
Qed.
