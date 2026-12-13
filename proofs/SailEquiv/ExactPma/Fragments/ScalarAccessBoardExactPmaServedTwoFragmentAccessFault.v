(** * Classify served source access faults on a split LOAD *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailScalarPhysicalBus
  ScalarAccessMisalignedRam ScalarAccessServedReadRangeAccessFault
  ScalarAccessReadRangePolicyTrace ScalarAccessServedReadChunkRange
  ScalarAccessBoardExactPmaServedTwoFragmentLoad ScalarAccessBoardExactPmaRamRange
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect.

Import ListNotations.
Open Scope Z_scope.

(** The trace, fault address, and TLB distinguish a failing translation,
    a successful translation with a PMA denial, and a physical chunk fault. *)
Inductive scalar_served_read_fragment_access_fault base size cfg cs priv tlb va len ram :
    list BusTxn -> vaddr -> TlbState -> Prop :=
| ScalarServedFragmentTranslationFault walk :
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransFault ExcLoadAccessFault) ->
    bus_txns_step (ram_bus_step base size) walk ram ram ->
    scalar_served_read_fragment_access_fault base size cfg cs priv tlb va len ram walk va tlb
| ScalarServedFragmentPmaFault pa walk final_tlb :
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa final_tlb) ->
    pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None ->
    bus_txns_step (ram_bus_step base size) walk ram ram ->
    scalar_served_read_fragment_access_fault base size cfg cs priv tlb va len ram walk va final_tlb
| ScalarServedFragmentPhysicalFault pa attrs walk reads fault final_tlb :
    let checks := scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa len attrs in
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa final_tlb) ->
    pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some attrs ->
    scalar_read_chunks [] checks reads (inr fault) ->
    (scalar_first_denied checks = Some fault \/
      exists w, In (BusLoad fault w RData, BusFault) reads /\ range_contains base size fault w = false) ->
    bus_txns_step (ram_bus_step base size) walk ram ram ->
    bus_txns_step (ram_bus_step base size) reads ram ram ->
    scalar_served_read_fragment_access_fault base size cfg cs priv tlb va len ram
      (walk ++ reads) (scalar_fault_address va pa fault) final_tlb.

Lemma scalar_served_singleton_access_fault base size cfg cs priv tlb va len
    trace fault_va final_tlb ram :
  scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)] trace
    (LoadFault ExcLoadAccessFault fault_va final_tlb) ->
  bus_txns_step (ram_bus_step base size) trace ram ram ->
  scalar_served_read_fragment_access_fault base size cfg cs priv tlb va len ram trace fault_va final_tlb.
Proof.
  intros Hread Hbus.
  destruct (scalar_served_read_ranges_access_fault_head base size cfg cs priv tlb va len []
    trace fault_va final_tlb ram Hread Hbus) as
    [(Hwalk & Hfault & Htlb) |
      [(pa & Hwalk & Hpma & Hfault) |
        [(pa & attrs & walk & reads & fault & Htrace & Hwalk & Hpma & Hchunks & Hreason &
          Hwalk_bus & Hreads_bus & Hfault) |
         (pa & attrs & mid_tlb & walk & reads & loaded & tail & _ & _ & _ & _ & _ & _ & _ & Htail)]]].
  - subst fault_va final_tlb. now apply ScalarServedFragmentTranslationFault.
  - subst fault_va. eapply ScalarServedFragmentPmaFault; eassumption.
  - subst trace fault_va. eapply ScalarServedFragmentPhysicalFault; eassumption.
  - inversion Htail; discriminate.
Qed.

Theorem scalar_exact_board_served_split_load_access_fault_policy
    sys h s tlb va w data_bus fault_va final_tlb :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let ram := sys_ram sys in
  let bus := ram_bus_step base size in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let room := 4096 - bv_unsigned va mod 4096 in
  let va_high := @add_vec_int 64 va room in
  let len_low := Z.to_nat room in
  let len_high := Z.to_nat (width_bytes_Z w - room) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  translation_active cs eff = true ->
  room < width_bytes_Z w ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_bus
    (LoadFault ExcLoadAccessFault fault_va final_tlb) ->
  bus_txns_step bus data_bus ram ram ->
  scalar_served_read_fragment_access_fault base size cfg cs priv tlb va len_low ram
    data_bus fault_va final_tlb \/
  (exists pa_low mid_tlb walk_low reads_low loaded_low high_bus,
    data_bus = (walk_low ++ reads_low) ++ high_bus /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
    bus_txns_step bus walk_low ram ram /\
    pma_check_range cfg pa_low (Z.of_nat len_low) AccLoad false false = Some pma_ram_attrs /\
    scalar_read_chunks []
      (scalar_physical_checks cs eff AccLoad pa_low len_low pma_ram_attrs)
      reads_low (inl loaded_low) /\
    bus_txns_step bus reads_low ram ram /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_low len_low pma_ram_attrs) = None /\
    sail_physical_byte_range base size pa_low len_low = true /\
    scalar_served_read_fragment_access_fault base size cfg cs priv mid_tlb va_high len_high ram
      high_bus fault_va final_tlb).
Proof.
  intros board cfg base size ram bus cs priv eff room va_high len_low len_high
    Hboundary Hpaged Hcross Hsource Hbus.
  destruct (scalar_paged_cross_page_load_plan (translation_active cs eff) va w Hpaged Hcross)
    as (Hmisalign & Hranges & Hlow_len & Hhigh_len).
  pose proof (proj1 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
    tlb va w data_bus (LoadFault ExcLoadAccessFault fault_va final_tlb) eq_refl Hmisalign)
    Hsource) as Hread.
  change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w) data_bus
    (LoadFault ExcLoadAccessFault fault_va final_tlb)) in Hread.
  rewrite Hranges in Hread.
  destruct (scalar_served_read_ranges_access_fault_head base size cfg cs priv tlb va len_low
    [(va_high, len_high)] data_bus fault_va final_tlb ram Hread Hbus) as
    [(Hwalk & Hfault & Htlb) |
      [(pa & Hwalk & Hpma & Hfault) |
        [(pa & attrs & walk & reads & fault & Htrace & Hwalk & Hpma & Hchunks & Hreason &
          Hwalk_bus & Hreads_bus & Hfault) |
         (pa_low & attrs & mid_tlb & walk_low & reads_low & loaded_low & high_bus & Htrace &
          Hwalk & Hpma & Hchunks & Hwalk_bus & Hreads_bus & Hhigh_bus & Hhigh_read)]]].
  - left. subst fault_va final_tlb. now apply ScalarServedFragmentTranslationFault.
  - left. subst fault_va. eapply ScalarServedFragmentPmaFault; eassumption.
  - left. subst data_bus fault_va. eapply ScalarServedFragmentPhysicalFault; eassumption.
  - assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
    assert (Hrange : sail_physical_byte_range base size pa_low len_low = true).
    { eapply scalar_served_physical_read_in_board_ram; eassumption. }
    pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hcontrols.
    pose proof (scalar_exact_board_sv39_pma _ _ Hcontrols) as Htable.
    destruct (scalar_exact_board_ram_range_permissions 0x80000000 s pa_low len_low false
      Hsize Hlow_len Hrange Htable) as (Hram_pma & _).
    change (pma_check_range cfg pa_low (Z.of_nat len_low) AccLoad false false =
      Some pma_ram_attrs) in Hram_pma.
    rewrite Hram_pma in Hpma. inversion Hpma. subst attrs.
    pose proof (scalar_read_chunks_success_first_denied_none _ _ _ _ Hchunks) as Hallow.
    pose proof (scalar_served_singleton_access_fault base size cfg cs priv mid_tlb va_high len_high
      high_bus fault_va final_tlb ram Hhigh_read Hhigh_bus) as Hhigh.
    right. exists pa_low, mid_tlb, walk_low, reads_low, loaded_low, high_bus.
    exact (conj Htrace (conj Hwalk (conj Hwalk_bus (conj Hram_pma (conj Hchunks
      (conj Hreads_bus (conj Hallow (conj Hrange Hhigh)))))))).
Qed.
