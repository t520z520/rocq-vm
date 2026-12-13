(** * Source trace decomposition for a page fault in a two-fragment read *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Sv39 Hart.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_single_read_range_page_fault cfg cs priv tlb va len trace fault_va final_tlb :
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)] trace
    (LoadFault ExcLoadPageFault fault_va final_tlb) ->
  translate_addr_direct cfg cs tlb priv AccLoad va trace (TransFault ExcLoadPageFault) /\
  fault_va = va /\ final_tlb = tlb.
Proof.
  intro Hsource.
  inversion Hsource as
    [tlb0
    | tlb0 va0 len0 rest walk exc Hwalk
    | tlb0 va0 len0 rest walk pa mid_tlb Hwalk Hpma
    | tlb0 va0 len0 rest walk pa mid_tlb attrs reads fault Hwalk Hpma Hmode Hchunks
    | tlb0 va0 len0 rest walk pa mid_tlb attrs reads loaded tail result
      Hwalk Hpma Hmode Hchunks Htail];
    subst; try discriminate.
  - exact (conj Hwalk (conj eq_refl eq_refl)).
  - destruct result; try discriminate.
    inversion Htail; subst; discriminate.
Qed.

Theorem scalar_two_read_ranges_page_fault_trace cfg cs priv tlb va lo va_high hi
    trace fault_va final_tlb :
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    [(va, lo); (va_high, hi)] trace (LoadFault ExcLoadPageFault fault_va final_tlb) ->
  (exists walk_low,
    trace = walk_low /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransFault ExcLoadPageFault) /\
    fault_va = va /\ final_tlb = tlb) \/
  (exists pa_low attrs mid_tlb walk_low reads_low loaded_low walk_high,
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
    pma_check_range cfg pa_low (Z.of_nat lo) AccLoad false false = Some attrs /\
    scalar_read_chunks []
      (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa_low lo attrs)
      reads_low (inl loaded_low) /\
    translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high
      (TransFault ExcLoadPageFault) /\
    trace = (walk_low ++ reads_low) ++ walk_high /\
    fault_va = va_high /\ final_tlb = mid_tlb).
Proof.
  intro Hsource.
  inversion Hsource as
    [tlb0
    | tlb0 va0 len0 rest walk exc Hwalk
    | tlb0 va0 len0 rest walk pa mid_tlb Hwalk Hpma
    | tlb0 va0 len0 rest walk pa mid_tlb attrs reads fault Hwalk Hpma Hmode Hchunks
    | tlb0 va0 len0 rest walk pa mid_tlb attrs reads loaded tail result
      Hwalk Hpma Hmode Hchunks Htail];
    subst; try discriminate.
  - left. eexists. exact (conj eq_refl (conj Hwalk (conj eq_refl eq_refl))).
  - destruct result as [later tlb_later|exc fault tlb_fault];
      cbn beta iota zeta in *; try discriminate.
    repeat match goal with
    | H : LoadFault _ _ _ = LoadFault _ _ _ |- _ => inversion H; clear H; subst
    end.
    destruct (scalar_single_read_range_page_fault _ _ _ _ _ _ _ _ _ Htail)
      as (Hhigh & Hfault & Hlast).
    right. exists pa, attrs, mid_tlb, walk, reads, loaded, tail.
    refine (conj Hwalk (conj Hpma (conj Hchunks (conj Hhigh (conj _ (conj Hfault Hlast)))))).
    first [apply app_assoc | symmetry; apply app_assoc].
Qed.
