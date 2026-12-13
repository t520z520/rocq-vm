(** * Reflect an errored STORE fragment after successful RAM translation *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv PCBridge ClockBridge
  Sv39EquivPmpScan ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange
  ScalarAccessPaging ScalarAccessPmpRangeFault ScalarAccessTranslatedRamWrite
  ScalarAccessVirtualPmaDenial ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaStoreFragmentPmpDenial.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_translated_ram_write_error_reflects
    ram_size cs priv tlb tlb' s translated rom ram va pa (len : nat) ai
    (data : mword (8 * Z.of_nat len)) walk translate_trace paging_trace error final trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory rom ram in
  let bytes := bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned data) in
  0 < ram_size <= 0x80000000 ->
  (1 <= len <= 8)%nat ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) translate_trace ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) (translation_active cs eff) (translated, mem) paging_trace ->
  sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) (Z.of_nat len) data
      (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Err error) final trace ->
  exists fault,
    let target := scalar_fault_address va pa fault in
    let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target in
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = Some fault /\
    scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)] bytes walk
      (StoreFault ExcStoreAccessFault target [] tlb') /\
    error = ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) /\
    final = (translated, mem).
Proof.
  intros board cfg handle eff mem bytes Hsize Hlen Htable Hhtif Hpriv Hgva Hpmp Hlegal
    Hrange Hsource Htranslate Hpaging Hactual.
  assert (Hwidth : 0 < Z.of_nat len <= 8) by lia.
  destruct (scalar_exact_board_ram_range_permissions ram_size translated pa len true
    Hsize Hlen Hrange Htable) as (Hpma & Hsail_pma & Hnowrap & Hclint & Hsig).
  destruct (scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs))
    as [fault|] eqn:Hdenied.
  - assert (Hvalid : paddr_valid pa = true).
    { pose proof Hrange as Hbounds. unfold sail_physical_byte_range in Hbounds.
      apply bool_decide_eq_true_1 in Hbounds as [_ Htop].
      unfold paddr_valid. apply bool_decide_true.
      change (bv_unsigned pa + Z.of_nat len <= 0x80000000 + ram_size) in Htop.
      change (bv_unsigned pa < 72057594037927936). lia. }
    pose proof (proj1 (scalar_exact_board_pma_tables_agree ram_size Hsize)) as Hregions.
    rewrite <- Htable in Hregions.
    destruct (scalar_store_pmp_range_fault_agrees board cfg translate_addr_direct cs priv tlb tlb'
      translated rom ram va pa fault len pma_ram_attrs bytes walk Hlen Hsource Hpma eq_refl
      Hdenied Hregions Hpmp Hlegal Hvalid Hnowrap Hhtif Hclint Hsig)
      as (_ & Hfault & _).
    assert (Hrange_int : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board)
      pa (Z.to_nat (Z.of_nat len)) = true) by now rewrite Nat2Z.id.
    assert (Hdenied_int : scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa (Z.to_nat (Z.of_nat len)) pma_ram_attrs) = Some fault)
      by now rewrite Nat2Z.id.
    destruct (scalar_exact_board_translated_store_fragment_pmp_denied ram_size cs priv tlb tlb'
      s translated rom ram va pa fault (Z.of_nat len) ai data walk translate_trace paging_trace
      Hsize Hwidth Htable Hhtif Hpriv Hgva Hpmp Hlegal Hrange_int Hdenied_int Hsource Htranslate Hpaging)
      as (expected_trace & _ & Hexpected).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hexpected)
      as (Hresult & Hfinal & _).
    injection Hresult as Herror.
    exists fault. exact (conj eq_refl (conj Hfault (conj Herror Hfinal))).
  - destruct (scalar_translated_ram_store_range_agrees board cfg translate_addr_direct cs priv tlb tlb'
      s translated rom ram va pa len data ai pma_ram_attrs walk translate_trace
      Hlen Hpriv Hsource Htranslate Hsail_pma Hpma eq_refl Hpmp Hlegal Hdenied Hrange Hnowrap
      Hhtif Hclint Hsig) as (expected_trace & _ & _ & Hexpected).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hexpected) as (Hresult & _ & _).
    discriminate Hresult.
Qed.
