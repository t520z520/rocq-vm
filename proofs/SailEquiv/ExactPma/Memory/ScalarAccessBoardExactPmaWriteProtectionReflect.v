(** * Reflect an actual STORE protection error after address translation *)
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
  ScalarAccessBoardExactPmaStoreFragmentDenial ScalarAccessBoardExactPmaRamWriteErrorReflect.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_translated_write_protection_error_reflects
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
  (pma_check_range cfg pa (Z.of_nat len) AccStore false false = None \/
   sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true) ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) translate_trace ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) (translation_active cs eff) (translated, mem) paging_trace ->
  sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) (Z.of_nat len) data
      (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Err error) final trace ->
  exists target,
    let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target in
    scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)] bytes walk
      (StoreFault ExcStoreAccessFault target [] tlb') /\
    error = ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) /\
    final = (translated, mem) /\
    ((pma_check_range cfg pa (Z.of_nat len) AccStore false false = None /\ target = va) \/
     exists fault,
       scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = Some fault /\
       target = scalar_fault_address va pa fault /\
       sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true).
Proof.
  intros board cfg handle eff mem bytes Hsize Hlen Htable Hhtif Hpriv Hgva Hpmp Hlegal
    [Hpma|Hrange] Hsource Htranslate Hpaging Hactual.
  - assert (Hwidth : 0 < Z.of_nat len <= 8) by lia.
    destruct (scalar_exact_board_translated_store_fragment_pma_denied ram_size cs priv tlb tlb'
      s translated rom ram va pa (Z.of_nat len) ai data walk translate_trace paging_trace
      Hsize Hwidth Htable Hpriv Hgva Hpmp Hlegal Hpma Hsource Htranslate Hpaging)
      as (expected_trace & Hexpected).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hexpected)
      as (Hresult & Hfinal & _).
    injection Hresult as Herror.
    exists va. split.
    + eapply ScalarWriteRangesPmaFault; [exact Hsource|exact Hpma].
    + exact (conj Herror (conj Hfinal (or_introl (conj Hpma eq_refl)))).
  - destruct (scalar_exact_board_translated_ram_write_error_reflects ram_size cs priv tlb tlb'
      s translated rom ram va pa len ai data walk translate_trace paging_trace error final trace
      Hsize Hlen Htable Hhtif Hpriv Hgva Hpmp Hlegal Hrange Hsource Htranslate Hpaging Hactual)
      as (fault & Hdenied & Hfault & Herror & Hfinal).
    exists (scalar_fault_address va pa fault).
    split; [exact Hfault|]. split; [exact Herror|]. split; [exact Hfinal|].
    right. exists fault. exact (conj Hdenied (conj eq_refl Hrange)).
Qed.
