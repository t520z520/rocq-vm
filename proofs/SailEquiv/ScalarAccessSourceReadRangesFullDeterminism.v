(** * Determinism of every RAM-served direct read-range outcome *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceTranslationDeterminism
  ScalarAccessSourceFetchReadPrefix ScalarAccessSourceReadRangesOutcomeDeterminism
  ScalarAccessSourceReadRangesReadOnly.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_direct_read_ranges_head_view cfg cs priv sbuf tlb va len rest txns outcome :
  scalar_read_ranges translate_addr_direct cfg cs priv sbuf tlb ((va, len) :: rest) txns outcome ->
  exists walk result suffix,
    translate_addr_direct cfg cs tlb priv AccLoad va walk result /\
    txns = walk ++ suffix /\
    match result with
    | TransFault exc => suffix = [] /\ outcome = LoadFault exc va tlb
    | TransOk pa tlb' =>
      match pma_check_range cfg pa (Z.of_nat len) AccLoad false false with
      | None => suffix = [] /\ outcome = LoadFault ExcLoadAccessFault va tlb'
      | Some attrs =>
        exists reads remainder chunk,
          suffix = reads ++ remainder /\
          scalar_read_chunks sbuf
            (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa len attrs)
            reads chunk /\
          match chunk with
          | inr fault =>
              remainder = [] /\ outcome = LoadFault ExcLoadAccessFault
                (scalar_fault_address va pa fault) tlb'
          | inl bytes =>
              exists next, scalar_read_ranges translate_addr_direct cfg cs priv sbuf tlb'
                rest remainder next /\
              outcome =
                match next with
                | LoadOk later tlb'' => LoadOk (bytes ++ later) tlb''
                | LoadFault exc fault tlb'' => LoadFault exc fault tlb''
                end
          end
      end
    end.
Proof.
  intro Hrange.
  inversion Hrange as [cache
    | cache addr width tail walk exc Hwalk
    | cache addr width tail walk pa tlb' Hwalk Hpma
    | cache addr width tail walk pa tlb' attrs reads fault Hwalk Hpma Hmode Hchunk
    | cache addr width tail walk pa tlb' attrs reads bytes suffix result Hwalk Hpma Hmode Hchunk Hnext]; subst.
  - exists txns, (TransFault exc), [].
    split; [exact Hwalk|]. rewrite app_nil_r. repeat split; reflexivity.
  - exists txns, (TransOk pa tlb'), [].
    split; [exact Hwalk|]. rewrite app_nil_r. split; [reflexivity|].
    rewrite Hpma. exact (conj eq_refl eq_refl).
  - exists walk, (TransOk pa tlb'), reads.
    split; [exact Hwalk|]. split; [reflexivity|].
    rewrite Hpma. exists reads, [], (inr fault).
    rewrite app_nil_r. exact (conj eq_refl (conj Hchunk (conj eq_refl eq_refl))).
  - exists walk, (TransOk pa tlb'), (reads ++ suffix).
    split; [exact Hwalk|]. split; [reflexivity|].
    rewrite Hpma. exists reads, suffix, (inl bytes).
    split; [reflexivity|]. split; [exact Hchunk|].
    exists result. exact (conj Hnext eq_refl).
Qed.

Theorem scalar_direct_read_ranges_ram_outcome_deterministic base size ram cfg cs priv sbuf tlb ranges
    txns1 txns2 outcome1 outcome2 :
  scalar_read_ranges translate_addr_direct cfg cs priv sbuf tlb ranges txns1 outcome1 ->
  scalar_read_ranges translate_addr_direct cfg cs priv sbuf tlb ranges txns2 outcome2 ->
  bus_txns_step (ram_bus_step base size) txns1 ram ram ->
  bus_txns_step (ram_bus_step base size) txns2 ram ram ->
  txns1 = txns2 /\ outcome1 = outcome2.
Proof.
  revert tlb txns1 txns2 outcome1 outcome2.
  induction ranges as [|[va len] rest IH]; intros tlb txns1 txns2 outcome1 outcome2 Hleft Hright Hbus1 Hbus2.
  - inversion Hleft; inversion Hright; subst. now split.
  - destruct (scalar_direct_read_ranges_head_view cfg cs priv sbuf tlb va len rest txns1 outcome1 Hleft)
      as (walk1 & result1 & suffix1 & Hwalk1 & Htxns1 & Hview1).
    destruct (scalar_direct_read_ranges_head_view cfg cs priv sbuf tlb va len rest txns2 outcome2 Hright)
      as (walk2 & result2 & suffix2 & Hwalk2 & Htxns2 & Hview2).
    subst txns1 txns2.
    pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccLoad va walk1 result1 Hwalk1)
      as Hload1.
    pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccLoad va walk2 result2 Hwalk2)
      as Hload2.
    destruct (scalar_ram_read_prefix base size walk1 suffix1 ram ram Hload1 Hbus1)
      as (Hwalk_bus1 & Hsuffix_bus1).
    destruct (scalar_ram_read_prefix base size walk2 suffix2 ram ram Hload2 Hbus2)
      as (Hwalk_bus2 & Hsuffix_bus2).
    destruct (scalar_source_direct_translation_ram_deterministic base size ram cfg cs tlb priv AccLoad va
      walk1 result1 walk2 result2 Hwalk1 Hwalk2 Hwalk_bus1 Hwalk_bus2) as (Hwalk & Hresult).
    subst walk2 result2.
    destruct result1 as [pa tlb'|exc].
    2: { destruct Hview1 as [-> ->]. destruct Hview2 as [-> ->]. now split. }
    destruct (pma_check_range cfg pa (Z.of_nat len) AccLoad false false) as [attrs|] eqn:Hpma.
    2: { destruct Hview1 as [-> ->]. destruct Hview2 as [-> ->]. now split. }
    destruct Hview1 as (reads1 & remainder1 & chunk1 & -> & Hchunks1 & Htail1).
    destruct Hview2 as (reads2 & remainder2 & chunk2 & -> & Hchunks2 & Htail2).
    set (checks := scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa len attrs) in *.
    pose proof (scalar_read_chunks_trace_loads sbuf checks reads1 chunk1 Hchunks1) as Hread1.
    pose proof (scalar_read_chunks_trace_loads sbuf checks reads2 chunk2 Hchunks2) as Hread2.
    destruct (scalar_ram_read_prefix base size reads1 remainder1 ram ram Hread1 Hsuffix_bus1)
      as (Hread_bus1 & Htail_bus1).
    destruct (scalar_ram_read_prefix base size reads2 remainder2 ram ram Hread2 Hsuffix_bus2)
      as (Hread_bus2 & Htail_bus2).
    destruct (scalar_read_chunks_ram_result_deterministic base size sbuf checks reads1 reads2
      chunk1 chunk2 ram Hchunks1 Hchunks2 Hread_bus1 Hread_bus2) as (Hreads & Hchunk).
    subst reads2 chunk2.
    destruct chunk1 as [bytes|fault].
    + destruct Htail1 as (next1 & Hnext1 & ->).
      destruct Htail2 as (next2 & Hnext2 & ->).
      destruct (IH tlb' remainder1 remainder2 next1 next2 Hnext1 Hnext2 Htail_bus1 Htail_bus2)
        as (Hremainder & Hnext).
      now subst remainder2 next2.
    + destruct Htail1 as [-> ->]. destruct Htail2 as [-> ->]. now split.
Qed.
