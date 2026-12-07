(** * Classify an actual served source LOAD access fault by its read trace *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceFetchReadPrefix
  ScalarAccessServedTwoReadRanges.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_served_read_chunks_access_fault_reason base size sbuf checks reads fault ram :
  scalar_read_chunks sbuf checks reads (inr fault) ->
  bus_txns_step (ram_bus_step base size) reads ram ram ->
  scalar_first_denied checks = Some fault \/
  exists w, In (BusLoad fault w RData, BusFault) reads /\
    range_contains base size fault w = false.
Proof.
  intro Hchunks.
  remember (inr fault) as result eqn:Hresult in Hchunks.
  revert fault Hresult.
  induction Hchunks as [|pa w rest|pa w rest|pa w rest value txns result Hchunks IH];
    intros fault Hresult Hbus; try discriminate.
  - left. now injection Hresult as <-.
  - injection Hresult as <-.
    inversion Hbus as [|req resp suffix initial middle final Hhead Htail]; subst.
    inversion Hhead; subst.
    right. exists w. split; [now left|assumption].
  - destruct result as [bytes|failure]; cbn in Hresult; try discriminate.
    injection Hresult as <-.
    inversion Hbus as [|req resp suffix initial middle final Hhead Htail]; subst.
    assert (Hsame : middle = ram) by (inversion Hhead; reflexivity).
    subst middle. destruct (IH failure eq_refl Htail) as [Hdenied | (denied_width & Hread & Hrange)].
    + left. exact Hdenied.
    + right. exists denied_width. split; [now right|exact Hrange].
Qed.

Theorem scalar_served_read_ranges_access_fault_head base size cfg cs priv tlb va len rest
    trace fault_va final_tlb ram :
  let bus := ram_bus_step base size in
  let eff := effective_priv cs priv AccLoad in
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb ((va, len) :: rest)
    trace (LoadFault ExcLoadAccessFault fault_va final_tlb) ->
  bus_txns_step bus trace ram ram ->
  (translate_addr_direct cfg cs tlb priv AccLoad va trace (TransFault ExcLoadAccessFault) /\
    fault_va = va /\ final_tlb = tlb) \/
  (exists pa,
    translate_addr_direct cfg cs tlb priv AccLoad va trace (TransOk pa final_tlb) /\
    pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None /\ fault_va = va) \/
  (exists pa attrs walk reads fault,
    trace = walk ++ reads /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa final_tlb) /\
    pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some attrs /\
    scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa len attrs) reads (inr fault) /\
    (scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len attrs) = Some fault \/
      exists w, In (BusLoad fault w RData, BusFault) reads /\ range_contains base size fault w = false) /\
    bus_txns_step bus walk ram ram /\ bus_txns_step bus reads ram ram /\
    fault_va = scalar_fault_address va pa fault) \/
  (exists pa attrs mid_tlb walk reads loaded tail,
    trace = (walk ++ reads) ++ tail /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa mid_tlb) /\
    pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some attrs /\
    scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa len attrs) reads (inl loaded) /\
    bus_txns_step bus walk ram ram /\ bus_txns_step bus reads ram ram /\ bus_txns_step bus tail ram ram /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] mid_tlb rest tail
      (LoadFault ExcLoadAccessFault fault_va final_tlb)).
Proof.
  intros bus eff Hsource Hbus.
  inversion Hsource as
    [tlb0
    | tlb0 va0 len0 rest0 walk exc Hwalk
    | tlb0 va0 len0 rest0 walk pa mid_tlb Hwalk Hpma
    | tlb0 va0 len0 rest0 walk pa mid_tlb attrs reads fault Hwalk Hpma Hmode Hchunks
    | tlb0 va0 len0 rest0 walk pa mid_tlb attrs reads loaded tail result
      Hwalk Hpma Hmode Hchunks Htail];
    subst; try discriminate.
  - left. exact (conj Hwalk (conj eq_refl eq_refl)).
  - right. left. exists pa. exact (conj Hwalk (conj Hpma eq_refl)).
  - right. right. left.
    pose proof (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Hwalk) as Hwalk_loads.
    destruct (scalar_ram_read_prefix base size walk reads ram ram Hwalk_loads Hbus)
      as (Hwalk_bus & Hreads_bus).
    pose proof (scalar_served_read_chunks_access_fault_reason _ _ _ _ _ _ _ Hchunks Hreads_bus) as Hdenied.
    exists pa, attrs, walk, reads, fault.
    exact (conj eq_refl (conj Hwalk (conj Hpma (conj Hchunks
      (conj Hdenied (conj Hwalk_bus (conj Hreads_bus eq_refl))))))).
  - right. right. right.
    destruct result as [later tlb_later|exc fault tlb_fault]; cbn beta iota zeta in *; try discriminate.
    repeat match goal with
    | H : LoadFault _ _ _ = LoadFault _ _ _ |- _ => inversion H; clear H; subst
    end.
    rewrite app_assoc in Hbus |- *.
    pose proof (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Hwalk) as Hwalk_loads.
    pose proof (scalar_read_chunks_only_loads _ _ _ _ Hchunks) as Hreads_loads.
    assert (Hprefix_loads : Forall ram_load_transaction (walk ++ reads)).
    { now apply Forall_app. }
    destruct (scalar_ram_read_prefix base size (walk ++ reads) tail ram ram Hprefix_loads Hbus)
      as (Hprefix_bus & Htail_bus).
    destruct (scalar_ram_read_prefix base size walk reads ram ram Hwalk_loads Hprefix_bus)
      as (Hwalk_bus & Hreads_bus).
    exists pa, attrs, mid_tlb, walk, reads, loaded, tail.
    exact (conj eq_refl (conj Hwalk (conj Hpma (conj Hchunks (conj Hwalk_bus
      (conj Hreads_bus (conj Htail_bus Htail))))))).
Qed.
