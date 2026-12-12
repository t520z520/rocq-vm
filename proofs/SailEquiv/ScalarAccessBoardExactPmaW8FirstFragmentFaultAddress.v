(** Address of a failure in the low word of a page-split W8 store. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessWriteRangeAccessFaultTrace
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaTranslatedFirstWordGeometry
  ScalarAccessSourceIoWriteDeterminism.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Lemma scalar_w8_first_split_physical_offset cfg' cs priv tlb va second walk pa tlb' :
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg' cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bv_unsigned pa mod 4 = 0.
Proof.
  intros Hplan Hwalk.
  pose proof (scalar_exact_board_translated_first_word_page_offset
    cfg' cs priv AccStore tlb va W8 second walk pa tlb' Hplan Hwalk) as Hoffset.
  rewrite (Znumtheory.Zmod_div_mod 4 4096)
    by (try lia; exists 1024; reflexivity).
  now rewrite Hoffset.
Qed.

(** In a four-byte low fragment at a W8 page split, the source reports a
    failure at the low virtual address. The physical checks contain exactly
    one W4 chunk because translation preserves the page offset (4092). *)
Lemma scalar_w8_first_split_checks cs priv pa attrs :
  bv_unsigned pa mod 4 = 0 ->
  scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa 4 attrs =
    [(pa, W4, pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa W4 AccStore)].
Proof.
  intro Hpa4.
  assert (Hwidth : scalar_uniform_width pa 4 = W4).
  { unfold scalar_uniform_width.
    assert (Hlen8 : (Z.of_nat 4 mod 8 =? 0) = false) by (vm_compute; reflexivity).
    assert (Hlen4 : (Z.of_nat 4 mod 4 =? 0) = true) by (vm_compute; reflexivity).
    assert (Hpa4eq : (bv_unsigned pa mod 4 =? 0) = true).
    { apply Z.eqb_eq. exact Hpa4. }
    rewrite Hlen8, Hpa4eq, Hlen4. rewrite andb_false_r. reflexivity. }
  assert (Hnative : scalar_aligned_odd_range pa 4 = false).
  { unfold scalar_aligned_odd_range. apply Bool.andb_false_r. }
  unfold scalar_physical_checks. rewrite Hnative, Hwidth. cbn.
  now rewrite bv_add_Z_0.
Qed.

Lemma scalar_w8_first_split_store_fault_address
    cfg' cs priv sbuf tlb va second bytes trace fault_va result_sbuf final_tlb pa mid_tlb walk :
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg' cs tlb priv AccStore va walk (TransOk pa mid_tlb) ->
  scalar_store_range_access_fault cfg' cs priv sbuf tlb va 4%nat bytes trace
    fault_va result_sbuf final_tlb ->
  fault_va = va.
Proof.
  intros Hplan Hwalk Hfault.
  inversion Hfault as
    [walk' Htranslation
    | walk' pa' tlb' Htranslation Hpma
    | walk' pa' tlb' attrs fault Htranslation Hpma Hdenied
    | walk' pa' tlb' attrs fault writes Htranslation Hpma Hio Hallow Hwrite];
    subst.
  - reflexivity.
  - reflexivity.
  - match goal with
    | Ht : translate_addr_direct cfg' cs tlb priv AccStore va ?walk0 (TransOk pa' ?tlb0) |- _ =>
        pose proof (scalar_exact_board_translated_first_word_page_offset
          cfg' cs priv AccStore tlb va W8 second walk0 pa' tlb0 Hplan Ht) as Hoffset
    end.
    assert (Hpa4 : bv_unsigned pa' mod 4 = 0).
    { rewrite (Znumtheory.Zmod_div_mod 4 4096)
        by (try lia; exists 1024; reflexivity).
      rewrite Hoffset. vm_compute; reflexivity. }
    assert (Hchecks := scalar_w8_first_split_checks cs priv pa' attrs Hpa4).
    rewrite Hchecks in Hdenied. cbn [scalar_first_denied] in Hdenied.
    destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa' W4 AccStore)
      eqn:Hpmp; cbn in Hdenied; try discriminate.
    inversion Hdenied; subst fault. unfold scalar_fault_address.
    rewrite Z.sub_diag, bv_add_Z_0. reflexivity.
  - match goal with
    | Ht : translate_addr_direct cfg' cs tlb priv AccStore va ?walk0 (TransOk pa' ?tlb0) |- _ =>
        pose proof (scalar_exact_board_translated_first_word_page_offset
          cfg' cs priv AccStore tlb va W8 second walk0 pa' tlb0 Hplan Ht) as Hoffset
    end.
    assert (Hpa4 : bv_unsigned pa' mod 4 = 0).
    { rewrite (Znumtheory.Zmod_div_mod 4 4096)
        by (try lia; exists 1024; reflexivity).
      rewrite Hoffset. vm_compute; reflexivity. }
    assert (Hchecks := scalar_w8_first_split_checks cs priv pa' attrs Hpa4).
    rewrite Hchecks in Hallow. cbn [scalar_first_denied] in Hallow.
    destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa' W4 AccStore)
      eqn:Hpmp; cbn in Hallow; try discriminate.
    inversion Hallow; subst.
    rewrite Hchecks in Hwrite.
    destruct (scalar_write_io_chunks_head pa' W4 true [] (firstn 4 bytes)
      writes (Some fault) Hwrite) as [reply [tail [Htx Hreply]]].
    destruct reply as [response|].
    + simpl in Hreply. inversion Hreply.
    + simpl in Hreply. destruct Hreply as [_ Hfault']. inversion Hfault'; subst fault.
      unfold scalar_fault_address. rewrite Z.sub_diag, bv_add_Z_0. reflexivity.
Qed.

(** If the low W4 fragment passed the exact physical-check list, its PMP
    permission is true. This is the useful accepted-prefix consequence. *)
Lemma scalar_w8_first_split_store_pmp_allowed cs priv pa attrs :
  bv_unsigned pa mod 4 = 0 ->
  scalar_first_denied
    (scalar_physical_checks cs (effective_priv cs priv AccStore)
      AccStore pa 4 attrs) = None ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccStore)
    pa W4 AccStore = true.
Proof.
  intros Hpa Hallowed.
  rewrite scalar_w8_first_split_checks in Hallowed by exact Hpa.
  cbn [scalar_first_denied] in Hallowed.
  destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccStore)
    pa W4 AccStore); [reflexivity|discriminate].
Qed.

(** In a W8 split, a fault reported at the upper virtual fragment cannot
    have come from the low fragment. Hence the standard two-range inversion
    exposes the successful low-fragment execution and the high fault. *)
Theorem scalar_w8_upper_fault_implies_first_fragment_success
    cfg' cs priv sbuf tlb va va_high bytes trace fault_va result_sbuf final_tlb :
  scalar_virtual_ranges true va W8 = [(va, 4%nat); (va_high, 4%nat)] ->
  va <> va_high ->
  scalar_write_ranges translate_addr_direct cfg' cs priv sbuf tlb
    [(va, 4%nat); (va_high, 4%nat)] bytes trace
    (StoreFault ExcStoreAccessFault fault_va result_sbuf final_tlb) ->
  fault_va = va_high ->
  exists pa_low attrs mid_tlb walk_low writes_low sbuf_low high_trace,
    translate_addr_direct cfg' cs tlb priv AccStore va walk_low
      (TransOk pa_low mid_tlb) /\
    pma_check_range cfg' pa_low 4 AccStore false false = Some attrs /\
    scalar_first_denied
      (scalar_physical_checks cs (effective_priv cs priv AccStore)
        AccStore pa_low 4 attrs) = None /\
    scalar_write_range attrs
      (scalar_physical_checks cs (effective_priv cs priv AccStore)
        AccStore pa_low 4 attrs)
      sbuf pa_low 4 bytes writes_low (None, sbuf_low) /\
    trace = walk_low ++ writes_low ++ scalar_drain_txns sbuf_low ++ high_trace /\
    scalar_store_range_access_fault cfg' cs priv [] mid_tlb va_high 4%nat
      (skipn 4 bytes) high_trace fault_va result_sbuf final_tlb.
Proof.
  intros Hplan Hneq Hsource Hreported.
  destruct (scalar_two_write_ranges_access_fault_trace
    cfg' cs priv sbuf tlb va 4%nat va_high 4%nat bytes trace fault_va
    result_sbuf final_tlb Hsource) as [Hlow | Hhigh].
  - pose proof Hlow as Hlow_original.
    remember fault_va as reported_va eqn:Hreported_eq.
    inversion Hlow as
      [walk Htranslation
      | walk pa tlb' Htranslation Hpma
      | walk pa tlb' attrs fault Htranslation Hpma Hchecks Hdenied
      | walk pa tlb' attrs fault writes Htranslation Hpma Hio Hallow Hwrite];
      subst fault_va.
    + congruence.
    + congruence.
    + pose proof (scalar_w8_first_split_store_fault_address
        cfg' cs priv sbuf tlb va (va_high, 4%nat) bytes _ reported_va
        _ final_tlb pa final_tlb _ Hplan Htranslation Hlow_original)
      as Haddress.
      congruence.
    + pose proof (scalar_w8_first_split_store_fault_address
        cfg' cs priv sbuf tlb va (va_high, 4%nat) bytes _ reported_va
        _ final_tlb pa final_tlb _ Hplan Htranslation Hlow_original)
      as Haddress.
      congruence.
  - destruct Hhigh as
      (pa_low & attrs & mid_tlb & walk_low & writes_low & sbuf_low & high_trace &
       Htranslation & Hpma & Hallow & Hwrite & Htrace & Hhighfault & _).
    exists pa_low, attrs, mid_tlb, walk_low, writes_low, sbuf_low, high_trace.
    exact (conj Htranslation (conj Hpma (conj Hallow
      (conj Hwrite (conj Htrace Hhighfault))))) .
Qed.
