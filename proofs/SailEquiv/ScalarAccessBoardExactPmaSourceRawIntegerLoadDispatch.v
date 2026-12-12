(** * Dispatch a fetched integer LOAD using its address and source translation *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From Stdlib.Logic Require Import FunctionalExtensionality.
From stdpp Require Import decidable bitvector.definitions gmap.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessSourceTranslationTotal
  ScalarAccessBoardExactPmaSourceRawIntegerAlignedLoadDispatch
  ScalarAccessBoardExactPmaSourceRawIntegerMisalignedLoadFirstTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowHighLoadTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerPagedLoadLowPmaFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerPagedLoadLowPmpFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowHighLoadPmaFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowHighLoadPmpFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareMisalignedLoadPmaFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareMisalignedLoadPmpFaultSchedule
  ScalarAccessSourceTranslationDeterminism ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaSourceRawIntegerFirstClintLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerClintLowHighLoadTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerClintLowHighLoadProtectionFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedMisalignedClintSingletonLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareMisalignedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedW2MisalignedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedW4MisalignedClintLoadFaultSchedule
  ScalarAccessBoardExactPmaTranslatedW8LoadAccessFaultBody
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighAnyProtectionFaultBody
  ScalarAccessBoardExactPmaSourceRawIntegerClintLowHighLoadAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerClintLowHighLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowClintHighLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRamLowClintHighLoadAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerMemoryLowHighLoadTranslationFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerMemoryLowHighLoadProtectionFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedSingletonRomPmpLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedFirstRangeRomPmpLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareMisalignedSigLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerBareMisalignedRomLoadPmpFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerTranslatedMisalignedSigLoadTotalSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerMemoryLowSigHighLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerMemoryLowSigHighLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerSplitMemoryLoadSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerMemoryLowClintHighLoadFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRomLowClintHighLoadAccessFaultSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerRomLowClintHighLoadSuccessSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerSingletonRomLoadSchedule
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultFromWalk ScalarAccessFaultAddress
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedBootRomLoadSource
  RamChunks
  ScalarAccessBoardExactPmaTranslatedFirstFpLoadRoute
  ScalarAccessBoardExactPmaTranslatedHighIntegerLoadRoute
  ScalarAccessBoardExactPmaTranslatedW8LoadRouteCases
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaSingletonLoadRoute ScalarAccessBoardExactPmaBootRomReadPermissions
  ScalarAccessBoardExactPmaSourceRawIntegerSingletonRamLoadSchedule
  ScalarAccessBoardExactPmaSourceRawIntegerSplitRamLoadSchedule
  ScalarAccessGeometry ScalarAccessRawLoadStoreEncoding MemComposition.
From SailStdpp Require Import Operators_mwords.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_raw_integer_misaligned_load_route sys h tlb w va : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  (exists exc walk,
      translate_addr_direct cfg cs tlb priv AccLoad va walk (TransFault exc) /\
      bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys)) \/
  (exists first pa_low tlb_mid exc walk_low walk_high,
    0 < first < width_bytes_Z w /\
    first = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w) /\
    translation_active cs eff = true /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) /\
    translate_addr_direct cfg cs tlb_mid priv AccLoad (@add_vec_int 64 va first) walk_high (TransFault exc) /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys) /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_low
      (Z.to_nat first) pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low (Z.to_nat first) = true) \/
  (exists first pa tlb_data walk,
    ((0 < first < width_bytes_Z w /\
      first = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w)) \/
     (first = width_bytes_Z w /\ is_aligned va w = false /\
      scalar_virtual_ranges true va w = [(va, width_bytes w)])) /\
    translation_active cs eff = true /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
    pma_check_range cfg pa first AccLoad false false = None /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys)) \/
  (exists first pa tlb_data fault walk,
    ((0 < first < width_bytes_Z w /\
      first = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w)) \/
     (first = width_bytes_Z w /\ is_aligned va w = false /\
      scalar_virtual_ranges true va w = [(va, width_bytes w)])) /\
    translation_active cs eff = true /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat first) = true /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa
      (Z.to_nat first) pma_ram_attrs) = Some fault /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys)) \/
  (exists first pa_low tlb_mid pa_high tlb_data walk_low walk_high,
    0 < first < width_bytes_Z w /\
    first = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w) /\
    translation_active cs eff = true /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) /\
    translate_addr_direct cfg cs tlb_mid priv AccLoad (@add_vec_int 64 va first) walk_high (TransOk pa_high tlb_data) /\
    pma_check_range cfg pa_high (width_bytes_Z w - first) AccLoad false false = None /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys) /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_low
      (Z.to_nat first) pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low (Z.to_nat first) = true) \/
  (exists first pa_low tlb_mid pa_high tlb_data fault walk_low walk_high,
    0 < first < width_bytes_Z w /\
    first = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w) /\
    translation_active cs eff = true /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) /\
    translate_addr_direct cfg cs tlb_mid priv AccLoad (@add_vec_int 64 va first) walk_high (TransOk pa_high tlb_data) /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high
      (Z.to_nat (width_bytes_Z w - first)) = true /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_high
      (Z.to_nat (width_bytes_Z w - first)) pma_ram_attrs) = Some fault /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys) /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_low
      (Z.to_nat first) pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low (Z.to_nat first) = true) \/
  (translation_active cs eff = false /\
   pma_check_range cfg va (width_bytes_Z w) AccLoad false false = None) \/
  (exists fault, translation_active cs eff = false /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) va (width_bytes w) = true /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad va
      (width_bytes w) pma_ram_attrs) = Some fault) \/
  (exists pa tlb_data walk len second,
    translation_active cs eff = true /\
    scalar_virtual_ranges true va w = [(va, len); second] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    exists fault, scalar_exact_board_memory_range_pmp_denied true cs eff pa len fault) \/
  (translation_active cs eff = false /\
   range_contains sail_sig_base sail_sig_size va w = true) \/
  (exists fault, translation_active cs eff = false /\
    scalar_exact_board_memory_range_pmp_denied true cs eff va (width_bytes w) fault) \/
  (exists pa tlb_data walk,
    translation_active cs eff = true /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
    range_contains sail_sig_base sail_sig_size pa w = true /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys)) \/
  (exists pa tlb_data walk len second,
    scalar_virtual_ranges true va w = [(va, len); second] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    translation_active cs eff = true /\
    scalar_clint_window pa (Z.of_nat len) /\
    let chunk := scalar_uniform_width pa len in
    (negb (scalar_aligned_odd_range pa len) = true ->
     pmp_check (csr_pmp cs) eff pa chunk AccLoad = true ->
     scalar_clint_native_register_rejected pa chunk)) \/
  (w = W8 /\ exists pa tlb_mid walk_low walk_high second,
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa tlb_mid) /\
    scalar_uniform_width pa 4%nat = W4 /\
    scalar_clint_window pa 4 /\
    ~ scalar_clint_native_register_rejected pa W4 /\
    pmp_check (csr_pmp cs) eff pa W4 AccLoad = true /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys) /\
    ((exists exc,
       translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high (TransFault exc)) \/
     (exists pa_high tlb_data,
       translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high (TransOk pa_high tlb_data) /\
       ((scalar_clint_window pa_high 4 /\
         (pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true ->
          scalar_clint_native_register_rejected pa_high W4)) \/
        (pa_high = scalar_sig_version_load_pa /\
         pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true) \/
        (pa_high = scalar_boot_rom_load_pa /\
         pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true) \/
        (scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_high 4 pma_ram_attrs) = None /\
         sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high 4 = true) \/
        (scalar_clint_window pa_high 4 /\ ~ scalar_clint_native_register_rejected pa_high W4 /\
         pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true))))) \/
  (w = W8 /\ exists pa pa_high tlb_mid tlb_data walk_low walk_high second,
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa tlb_mid) /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa 4 pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 4 = true /\
    translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high (TransOk pa_high tlb_data) /\
    scalar_clint_window pa_high 4 /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys) /\
    ((pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true ->
      scalar_clint_native_register_rejected pa_high W4) \/
     (~ scalar_clint_native_register_rejected pa_high W4 /\
      pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true))) \/
  (exists from_rom pa_low tlb_mid walk_low walk_high len second exc,
    translation_active cs eff = true /\
    scalar_virtual_ranges true va w = [(va, len); second] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low
      (TransOk pa_low tlb_mid) /\
    scalar_exact_board_memory_read_range from_rom cs eff pa_low len /\
    translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high
      (TransFault exc) /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys)) \/
  (exists from_rom pa_low pa_high tlb_mid tlb_data walk_low walk_high len second fault_va,
    translation_active cs eff = true /\
    scalar_virtual_ranges true va w = [(va, len); second] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low
      (TransOk pa_low tlb_mid) /\
    scalar_exact_board_memory_read_range from_rom cs eff pa_low len /\
    translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high
      (TransOk pa_high tlb_data) /\
    ((fault_va = fst second /\
      pma_check_range cfg pa_high (Z.of_nat (snd second)) AccLoad false false = None) \/
     (exists high_rom fault,
       fault_va = scalar_fault_address (fst second) pa_high fault /\
       scalar_exact_board_memory_range_pmp_denied high_rom cs eff pa_high (snd second) fault)) /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys)) \/
  (exists from_rom pa_low tlb_mid walk_low walk_high len second tlb_data,
    translation_active cs eff = true /\
    scalar_virtual_ranges true va w = [(va, len); second] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) /\
    scalar_exact_board_memory_read_range from_rom cs eff pa_low len /\
    translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high
      (TransOk scalar_sig_version_load_pa tlb_data) /\
    (snd second = 4%nat ->
     pmp_check (csr_pmp cs) eff scalar_sig_version_load_pa W4 AccLoad = false) /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys)) \/
  (w = W8 /\ exists from_rom pa_low tlb_mid walk_low walk_high second tlb_data,
    scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
    translation_active cs eff = true /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) /\
    scalar_exact_board_memory_read_range from_rom cs eff pa_low 4 /\
    translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high
      (TransOk scalar_sig_version_load_pa tlb_data) /\
    pmp_check (csr_pmp cs) eff scalar_sig_version_load_pa W4 AccLoad = true /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys)) \/
  (exists from_rom pa_low pa_high tlb_mid tlb_data walk_low walk_high len second,
    translation_active cs eff = true /\
    scalar_virtual_ranges true va w = [(va, len); second] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low
      (TransOk pa_low tlb_mid) /\
    scalar_exact_board_memory_read_range from_rom cs eff pa_low len /\
    translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high
      (TransOk pa_high tlb_data) /\
    scalar_clint_window pa_high (Z.of_nat (snd second)) /\
    (let chunk := scalar_uniform_width pa_high (snd second) in
     (negb (scalar_aligned_odd_range pa_high (snd second)) &&
      pmp_check (csr_pmp cs) eff pa_high chunk AccLoad)%bool = true ->
     scalar_clint_native_register_rejected pa_high chunk) /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys)) \/
  (w = W8 /\ exists pa pa_high tlb_mid tlb_data walk_low walk_high second,
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa tlb_mid) /\
    pmp_check (csr_pmp cs) eff pa W4 AccLoad = true /\
    0x1000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x2000 /\
    translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high (TransOk pa_high tlb_data) /\
    scalar_clint_window pa_high 4 /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys) /\
    ((pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true ->
      scalar_clint_native_register_rejected pa_high W4) \/
     (~ scalar_clint_native_register_rejected pa_high W4 /\
      pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true))) \/
  (exists len second from_rom_low from_rom_high pa_low pa_high tlb_mid tlb_data walk_low walk_high,
    translation_active cs eff = true /\
    scalar_virtual_ranges true va w = [(va, len); second] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) /\
    translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high (TransOk pa_high tlb_data) /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys) /\
    scalar_exact_board_memory_read_range from_rom_low cs eff pa_low len /\
    scalar_exact_board_memory_read_range from_rom_high cs eff pa_high (snd second)) \/
  (exists pa fault walk tlb_mid,
    translation_active cs eff = true /\
    scalar_virtual_ranges true va w = [(va, width_bytes w)] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_mid) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = Some pma_rom_attrs /\
    sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa (width_bytes w) = true /\
    bv_unsigned pa + width_bytes_Z w < bv_modulus 64 /\
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa
      (width_bytes w) pma_rom_attrs) = Some fault) \/
  (exists pa tlb_data walk,
    scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    scalar_exact_board_memory_read_range true cs eff pa (width_bytes w)) \/
  (exists pa tlb_data walk,
      scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] /\
      translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
      bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
      scalar_first_denied (scalar_physical_checks cs eff AccLoad pa
        (width_bytes w) pma_ram_attrs) = None /\
      range_contains (vb_ram_base board) (vb_ram_size board) pa w = true) \/
  (exists first pa_low pa_high tlb_mid tlb_data walk_low walk_high,
      0 < first < width_bytes_Z w /\
      first = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w) /\
      translation_active cs eff = true /\
      translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) /\
      translate_addr_direct cfg cs tlb_mid priv AccLoad (@add_vec_int 64 va first)
        walk_high (TransOk pa_high tlb_data) /\
      bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
      bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys) /\
      scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_low
        (Z.to_nat first) pma_ram_attrs) = None /\
      scalar_first_denied (scalar_physical_checks cs eff AccLoad pa_high
        (Z.to_nat (width_bytes_Z w - first)) pma_ram_attrs) = None /\
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low (Z.to_nat first) = true /\
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high
        (Z.to_nat (width_bytes_Z w - first)) = true) \/
  (w = W8 /\ exists pa_low pa_high second walk_low walk_high tlb_mid tlb_data,
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) /\
    scalar_uniform_width pa_low 4%nat = W4 /\
    scalar_clint_window pa_low 4 /\
    ~ scalar_clint_native_register_rejected pa_low W4 /\
    pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true /\
    translate_addr_direct cfg cs tlb_mid priv AccLoad (fst second) walk_high
      (TransOk pa_high tlb_data) /\
    scalar_exact_board_translated_high_load_any_protection_denied cs priv pa_high /\
    bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
    bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys)) \/
  (w = W8 /\ exists pa tlb_data walk,
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W8 = [(va, width_bytes W8)] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    scalar_clint_window pa 8) \/
  (w = W2 /\ exists pa tlb_data walk,
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W2 = [(va, width_bytes W2)] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    scalar_clint_window pa 2) \/
  (w = W4 /\ exists pa tlb_data walk,
    translation_active cs eff = true /\
    scalar_virtual_ranges true va W4 = [(va, width_bytes W4)] /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    scalar_clint_window pa 4) \/
  (translation_active cs eff = false /\ scalar_clint_window va (width_bytes_Z w)).

Lemma scalar_exact_board_raw_integer_singleton_load_route_total sys h tlb w va :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  scalar_exact_board_raw_integer_misaligned_load_route sys h tlb w va.
Proof.
  intros cs priv eff Halign Hplan.
  unfold scalar_exact_board_raw_integer_misaligned_load_route. cbn zeta.
  destruct (scalar_sail_board_direct_translation_total 0x80000000 0 cs tlb priv
    AccLoad va (sys_ram sys) ltac:(split; [reflexivity | apply Z.le_refl]))
    as (walk & result & Hwalk & Hbus & _).
  destruct result as [pa tlb_data | exc].
  2: { left. exists exc, walk. now split. }
  destruct (scalar_exact_board_singleton_load_route cs eff pa w)
    as [Hpma | [Hsig | [Hclint | [[from_rom [fault Hdenied]] | [from_rom Hread]]]]].
  - destruct (translation_active cs eff) eqn:Hactive.
    + do 2 right. left. exists (width_bytes_Z w), pa, tlb_data, walk.
      split; [right; exact (conj eq_refl (conj Halign Hplan))|].
      exact (conj Hactive (conj Hwalk (conj Hpma Hbus))).
    + assert (Hpa : pa = va).
      { assert (Hbare : translate_addr_direct cfg cs tlb priv AccLoad va [] (TransOk va tlb)).
        { apply TransDirect_Bare. exact Hactive. }
        destruct (scalar_source_direct_translation_ram_deterministic
          (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg cs tlb priv
          AccLoad va walk (TransOk pa tlb_data) [] (TransOk va tlb)
          Hwalk Hbare Hbus ltac:(constructor)) as (_ & Hresult).
        now injection Hresult. }
      subst pa. do 6 right. left. now split.
  - destruct (translation_active cs eff) eqn:Hactive.
    + do 11 right. left. exists pa, tlb_data, walk.
      exact (conj Hactive (conj Hwalk (conj Hsig Hbus))).
    + assert (Hpa : pa = va).
      { assert (Hbare : translate_addr_direct cfg cs tlb priv AccLoad va [] (TransOk va tlb)).
        { apply TransDirect_Bare. exact Hactive. }
        destruct (scalar_source_direct_translation_ram_deterministic
          (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg cs tlb priv
          AccLoad va walk (TransOk pa tlb_data) [] (TransOk va tlb)
          Hwalk Hbare Hbus ltac:(constructor)) as (_ & Hresult).
        now injection Hresult. }
      subst pa. do 9 right. left. now split.
  - destruct (translation_active cs eff) eqn:Hactive.
    + destruct w.
      * exfalso. unfold is_aligned, width_bytes_Z, width_bytes in Halign.
        rewrite Z.mod_1_r in Halign. discriminate.
      * do 27 right. right. left.
        split; [reflexivity|]. exists pa, tlb_data, walk.
        exact (conj Hactive (conj Hplan (conj Hwalk (conj Hbus Hclint)))).
      * do 27 right. right. right. left.
        split; [reflexivity|]. exists pa, tlb_data, walk.
        exact (conj Hactive (conj Hplan (conj Hwalk (conj Hbus Hclint)))).
      * do 27 right. left. split; [reflexivity|]. exists pa, tlb_data, walk.
        exact (conj Hactive (conj Hplan (conj Hwalk (conj Hbus Hclint)))).
    + assert (Hpa : pa = va).
      { assert (Hbare : translate_addr_direct cfg cs tlb priv AccLoad va [] (TransOk va tlb)).
        { apply TransDirect_Bare. exact Hactive. }
        destruct (scalar_source_direct_translation_ram_deterministic
          (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg cs tlb priv
          AccLoad va walk (TransOk pa tlb_data) [] (TransOk va tlb)
          Hwalk Hbare Hbus ltac:(constructor)) as (_ & Hresult).
        now injection Hresult. }
      subst pa. do 27 right. right. right. right. split; [exact Hactive|exact Hclint].
  - destruct (translation_active cs eff) eqn:Hactive.
    + destruct from_rom.
      * do 22 right. left. exists pa, fault, walk, tlb_data.
        destruct Hdenied as [Hrange Hdenied].
        destruct (scalar_exact_board_boot_rom_read_permissions pa (width_bytes w) Hrange)
          as (Hpma & _ & Hnowrap).
        exact (conj Hactive (conj Hplan (conj Hwalk (conj Hbus
          (conj Hpma (conj Hrange (conj Hnowrap Hdenied))))))).
      * do 3 right. left. exists (width_bytes_Z w), pa, tlb_data, fault, walk.
        split; [right; exact (conj eq_refl (conj Halign Hplan))|].
        assert (Hsize : Z.to_nat (width_bytes_Z w) = width_bytes w) by (destruct w; reflexivity).
        rewrite Hsize. exact (conj Hactive (conj Hwalk (conj (proj1 Hdenied)
          (conj (proj2 Hdenied) Hbus)))).
    + assert (Hpa : pa = va).
      { assert (Hbare : translate_addr_direct cfg cs tlb priv AccLoad va [] (TransOk va tlb)).
        { apply TransDirect_Bare. exact Hactive. }
        destruct (scalar_source_direct_translation_ram_deterministic
          (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg cs tlb priv
          AccLoad va walk (TransOk pa tlb_data) [] (TransOk va tlb)
          Hwalk Hbare Hbus ltac:(constructor)) as (_ & Hresult).
        now injection Hresult. }
      subst pa. destruct from_rom.
      * do 10 right. left. exists fault. now split.
      * do 7 right. left. exists fault.
        exact (conj Hactive (conj (proj1 Hdenied) (proj2 Hdenied))).
  - destruct from_rom.
    + do 23 right. left. exists pa, tlb_data, walk. exact (conj Hplan (conj Hwalk (conj Hbus Hread))).
    + do 24 right. left. exists pa, tlb_data, walk. exact (conj Hplan (conj Hwalk (conj Hbus Hread))).
Qed.

Local Lemma memory_first_word_pmp cs priv tlb va second walk pa tlb' from_rom :
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  scalar_exact_board_memory_read_range from_rom cs (effective_priv cs priv AccLoad) pa 4 ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa W4 AccLoad = true.
Proof.
  intros Hplan Hwalk Hrange.
  pose proof (scalar_direct_translation_page_offset cfg cs priv AccLoad tlb va walk pa tlb' Hwalk) as Hoff.
  assert (Hoffset : bv_unsigned va mod 4096 = 4092).
  { unfold scalar_virtual_ranges in Hplan. cbn [andb] in Hplan.
    destruct (4096 - bv_unsigned va mod 4096 <? Z.of_nat (width_bytes W8))
      eqn:Hspill; [|discriminate].
    apply Z.ltb_lt in Hspill.
    assert (Hlen : Z.to_nat (4096 - bv_unsigned va mod 4096) = 4%nat) by congruence.
    apply (f_equal Z.of_nat) in Hlen. rewrite Z2Nat.id in Hlen by lia. lia. }
  assert (Hpa : bv_unsigned pa mod 4 = 0).
  { rewrite (Znumtheory.Zmod_div_mod 4 4096) by (try lia; exists 1024; reflexivity).
    now rewrite Hoff, Hoffset. }
  assert (Hwidth : scalar_uniform_width pa 4 = W4).
  { unfold scalar_uniform_width. change (Z.of_nat 4 mod 8 =? 0) with false.
    rewrite Bool.andb_false_r, Hpa. reflexivity. }
  assert (Hnatural : scalar_aligned_odd_range pa 4 = false).
  { unfold scalar_aligned_odd_range. apply Bool.andb_false_r. }
  destruct from_rom; destruct Hrange as (Hchecks & _);
    unfold scalar_physical_checks in Hchecks; rewrite Hnatural, Hwidth in Hchecks;
    change (scalar_first_denied
      [(bv_add_Z pa 0, W4,
        pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) (bv_add_Z pa 0) W4 AccLoad)] = None) in Hchecks;
    rewrite bv_add_Z_0 in Hchecks;
    destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa W4 AccLoad);
    try discriminate; reflexivity.
Qed.

Local Lemma scalar_exact_board_raw_integer_split_load_route_total sys h tlb w va len second :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  scalar_exact_board_raw_integer_misaligned_load_route sys h tlb w va.
Proof.
  intros cs priv eff Hactive Hplan.
  destruct (scalar_paged_two_range_split va w len second Hplan) as (Hlen & _ & Hsecond).
  assert (Hfirst : Z.of_nat len = scalar_first_page_bytes (bv_unsigned va) (width_bytes_Z w)).
  { unfold scalar_virtual_ranges in Hplan. cbn [andb] in Hplan.
    set (room := 4096 - bv_unsigned va mod 4096) in Hplan.
    destruct (room <? Z.of_nat (width_bytes w)) eqn:Hspill; [|discriminate].
    apply Z.ltb_lt in Hspill.
    assert (Hroom : 0 < room).
    { unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
    assert (Hsize : Z.to_nat room = len) by congruence.
    unfold scalar_first_page_bytes. fold room.
    change (Z.of_nat len = Z.min (Z.of_nat (width_bytes w)) room).
    rewrite Z.min_r by lia. rewrite <- Hsize, Z2Nat.id by lia. reflexivity. }
  assert (Hhigh_word : snd second = 4%nat -> w = W8 /\ len = 4%nat).
  { intros Hfour. rewrite Hsecond in Hfour.
    change (0 < Z.of_nat len < Z.of_nat (width_bytes w)) in Hlen.
    destruct w; cbn [snd width_bytes] in Hfour, Hlen; try lia.
    split; [reflexivity|lia]. }
  destruct (scalar_exact_board_translated_first_fp_load_route_total cs priv tlb
    va w len second (sys_ram sys) Hplan)
    as (walk_low & result_low & Hwalk_low & Hbus_low & Hroute_low).
  destruct result_low as [pa_low tlb_low | exc_low].
  2: { left. exists exc_low, walk_low. now split. }
  destruct (scalar_exact_board_first_w8_load_ok_cases cs eff len pa_low tlb_low Hroute_low)
    as [Hfault_low | [(rom_low & Hmemory_low) | Hclint_low]].
  - destruct Hfault_low as [Hpma | [[rom_low [fault Hfault]] | [Hwindow Hreject]]].
    + do 2 right. left. exists (Z.of_nat len), pa_low, tlb_low, walk_low.
      split; [left; now split|]. repeat first [assumption | split].
    + destruct rom_low.
      * do 8 right. left. exists pa_low, tlb_low, walk_low, len, second.
        repeat first [assumption | split]. now exists fault.
      * do 3 right. left. exists (Z.of_nat len), pa_low, tlb_low, fault, walk_low.
        rewrite Nat2Z.id. split; [left; now split|].
        destruct Hfault as [Hrange Hchecks]. repeat first [assumption | split].
    + do 12 right. left. exists pa_low, tlb_low, walk_low, len, second.
      repeat first [assumption | split].
      intros chunk Hodd Hpmp. apply Hreject. rewrite Hodd. exact Hpmp.
  - destruct (scalar_exact_board_translated_high_integer_load_route_total
      cs priv tlb_low va w len second (sys_ram sys) Hplan)
      as (walk_high & result_high & Hwalk_high & Hbus_high & Hroute_high).
    destruct result_high as [pa_high tlb_high | exc_high].
    2: { do 15 right. left.
         exists rom_low, pa_low, tlb_low, walk_low, walk_high, len, second, exc_high.
         repeat first [assumption | split]. }
    destruct (scalar_exact_board_high_w8_load_ok_cases cs eff (snd second) pa_high tlb_high Hroute_high)
      as [Hfault_high | [(rom_high & Hmemory_high & _) | [Hclint_high | Hsig_high]]].
    + destruct Hfault_high as [Hpma | [[rom_high [fault Hfault]] | [[Hwindow Hreject] | [-> Hpmp]]]].
      * do 16 right. left.
        exists rom_low, pa_low, pa_high, tlb_low, tlb_high, walk_low, walk_high,
          len, second, (fst second).
        repeat first [assumption | split]. left. now split.
      * do 16 right. left.
        exists rom_low, pa_low, pa_high, tlb_low, tlb_high, walk_low, walk_high,
          len, second, (scalar_fault_address (fst second) pa_high fault).
        repeat first [assumption | split].
        right. exists rom_high, fault. now split.
      * do 19 right. left.
        exists rom_low, pa_low, pa_high, tlb_low, tlb_high, walk_low, walk_high, len, second.
        repeat first [assumption | split].
      * do 17 right. left.
        exists rom_low, pa_low, tlb_low, walk_low, walk_high, len, second, tlb_high.
        repeat first [assumption | split].
    + do 21 right. left.
      exists len, second, rom_low, rom_high, pa_low, pa_high, tlb_low, tlb_high, walk_low, walk_high.
      repeat first [assumption | split].
    + destruct Hclint_high as (Hfour & Hwindow & Haccept & Hpmp).
      destruct (Hhigh_word Hfour) as [-> ->].
      destruct rom_low.
      * pose proof (memory_first_word_pmp cs priv tlb va second walk_low pa_low tlb_low
          true Hplan Hwalk_low Hmemory_low) as Hallow_low.
        destruct Hmemory_low as (_ & Hrange).
        unfold sail_physical_byte_range in Hrange. apply bool_decide_eq_true_1 in Hrange.
        destruct Hrange as [Hrom_lo Hrom_hi].
        do 20 right. left. split; [reflexivity|].
        exists pa_low, pa_high, tlb_low, tlb_high, walk_low, walk_high, second.
        repeat first [assumption | split]. right. exact (conj Haccept Hpmp).
      * destruct Hmemory_low as [Hchecks Hrange].
        do 14 right. left. split; [reflexivity|].
        exists pa_low, pa_high, tlb_low, tlb_high, walk_low, walk_high, second.
        repeat first [assumption | split]. right. exact (conj Haccept Hpmp).
    + destruct Hsig_high as (-> & Hfour & Hpmp).
      destruct (Hhigh_word Hfour) as [-> ->].
      do 18 right. left. split; [reflexivity|].
      exists rom_low, pa_low, tlb_low, walk_low, walk_high, second, tlb_high.
      repeat first [assumption | split].
  - destruct Hclint_low as (Hlen4 & Huniform & Hwindow & Haccept & Hallow).
    subst len.
    assert (Hw : w = W8).
    { change (0 < Z.of_nat 4 < Z.of_nat (width_bytes w)) in Hlen.
      destruct w; cbn [width_bytes] in Hlen; try lia; reflexivity. }
    subst w.
    assert (Hfour : snd second = 4%nat) by now rewrite Hsecond.
    destruct (scalar_exact_board_translated_high_integer_load_route_total
      cs priv tlb_low va W8 4%nat second (sys_ram sys) Hplan)
      as (walk_high & result_high & Hwalk_high & Hbus_high & Hroute_high).
    destruct result_high as [pa_high tlb_high | exc_high].
    2: { do 13 right. left. split; [reflexivity|].
         exists pa_low, tlb_low, walk_low, walk_high, second.
         repeat first [assumption | split]. left. now exists exc_high. }
    destruct (scalar_exact_board_high_w8_load_ok_cases cs eff (snd second) pa_high tlb_high Hroute_high)
      as [Hfault_high | [(rom_high & Hmemory_high & Hrom_addr) | [Hclint_high | Hsig_high]]].
    + destruct (scalar_exact_board_high_w8_word_access_fault_route
        cs priv tlb_low va second walk_high pa_high tlb_high Hplan Hwalk_high Hfault_high)
        as [Hprotected | (Hwindow_high & Hpmp_high & Hreject)].
      * do 26 right. left. split; [reflexivity|].
        exists pa_low, pa_high, second, walk_low, walk_high, tlb_low, tlb_high.
        repeat first [assumption | split].
      * do 13 right. left. split; [reflexivity|].
        exists pa_low, tlb_low, walk_low, walk_high, second.
        refine (conj Hactive (conj Hplan (conj Hwalk_low (conj Huniform (conj Hwindow
          (conj Haccept (conj Hallow (conj Hbus_low (conj Hbus_high _))))))))).
        right. exists pa_high, tlb_high.
        split; [exact Hwalk_high|]. left. split; [exact Hwindow_high|]. intros _. exact Hreject.
    + rewrite Hfour in Hmemory_high.
      assert (Hmemory :
        (pa_high = scalar_boot_rom_load_pa /\ pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true) \/
        scalar_exact_board_memory_read_range false cs eff pa_high 4).
      { destruct rom_high; [left | now right].
        specialize (Hrom_addr eq_refl). subst pa_high.
        destruct Hmemory_high as (Hchecks & _).
        pose proof (scalar_paged_second_range_translated_word_width cfg cs tlb_low priv
          va 4%nat second walk_high scalar_boot_rom_load_pa tlb_high Hplan Hwalk_high) as Hword.
        split; [reflexivity|].
        unfold scalar_physical_checks in Hchecks.
        assert (Hnatural : scalar_aligned_odd_range scalar_boot_rom_load_pa 4 = false) by reflexivity.
        rewrite Hnatural, Hword in Hchecks.
        change (scalar_first_denied
          [(bv_add_Z scalar_boot_rom_load_pa 0, W4,
            pmp_check (csr_pmp cs) eff (bv_add_Z scalar_boot_rom_load_pa 0) W4 AccLoad)] = None) in Hchecks.
        rewrite bv_add_Z_0 in Hchecks.
        destruct (pmp_check (csr_pmp cs) eff scalar_boot_rom_load_pa W4 AccLoad);
          [reflexivity | discriminate]. }
      do 13 right. left. split; [reflexivity|].
      exists pa_low, tlb_low, walk_low, walk_high, second.
      refine (conj Hactive (conj Hplan (conj Hwalk_low (conj Huniform (conj Hwindow
          (conj Haccept (conj Hallow (conj Hbus_low (conj Hbus_high _))))))))).
        right. exists pa_high, tlb_high.
      split; [exact Hwalk_high|]. do 2 right.
      destruct Hmemory as [Hrom | Hram]; [now left | right; now left].
    + destruct Hclint_high as (_ & Hwindow_high & Haccept_high & Hpmp).
      do 13 right. left. split; [reflexivity|].
      exists pa_low, tlb_low, walk_low, walk_high, second.
      refine (conj Hactive (conj Hplan (conj Hwalk_low (conj Huniform (conj Hwindow
          (conj Haccept (conj Hallow (conj Hbus_low (conj Hbus_high _))))))))).
        right. exists pa_high, tlb_high.
      split; [exact Hwalk_high|]. do 4 right. exact (conj Hwindow_high (conj Haccept_high Hpmp)).
    + destruct Hsig_high as (Heq & _ & Hpmp).
      do 13 right. left. split; [reflexivity|].
      exists pa_low, tlb_low, walk_low, walk_high, second.
      refine (conj Hactive (conj Hplan (conj Hwalk_low (conj Huniform (conj Hwindow
          (conj Haccept (conj Hallow (conj Hbus_low (conj Hbus_high _))))))))).
        right. exists pa_high, tlb_high.
      split; [exact Hwalk_high|]. right; left. exact (conj Heq Hpmp).
Qed.

Lemma scalar_exact_board_raw_integer_misaligned_load_route_from_singleton_clint sys h tlb w va :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  is_aligned va w = false ->
  scalar_exact_board_raw_integer_misaligned_load_route sys h tlb w va.
Proof.
  intros cs priv eff Halign.
  destruct (translation_active cs eff) eqn:Hactive.
  - destruct (4096 - bv_unsigned va mod 4096 <? Z.of_nat (width_bytes w)) eqn:Hspill.
    + eapply scalar_exact_board_raw_integer_split_load_route_total; [exact Hactive|].
      unfold scalar_virtual_ranges. cbn [andb]. now rewrite Hspill.
    + eapply scalar_exact_board_raw_integer_singleton_load_route_total; [exact Halign|].
      * change (scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]).
        rewrite Hactive. unfold scalar_virtual_ranges. cbn [andb]. now rewrite Hspill.
  - eapply scalar_exact_board_raw_integer_singleton_load_route_total; [exact Halign|].
    + change (scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]).
      now rewrite Hactive.
Qed.

Definition scalar_exact_board_source_raw_integer_load_dispatch_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists raw fetch_txns tlb ic,
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x03 /\
    bv_unsigned (bv_extract 12 3 raw) <> 7.

Definition scalar_exact_board_source_raw_integer_load_dispatch_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_load_dispatch_case sys h.

Theorem scalar_exact_board_source_raw_integer_load_dispatch_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_load_dispatch_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick
    (Hwait & Hnone & raw & fetch_txns & tlb & ic & Hfetch & Hbus &
     Hopcode & Hfunct) Hrun.
  destruct (scalar_raw_load_candidate raw Hopcode Hfunct)
    as (w & signed & Hwidth & Hencoded & _).
  set (va := bv_add (read_xreg h (bv_extract 15 5 raw)) (sext64 (bv_extract 20 12 raw))) in *.
  destruct (is_aligned va w) eqn:Halign.
  - eapply scalar_exact_board_source_raw_integer_aligned_load_dispatch_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|].
    exists raw, fetch_txns, tlb, ic, w, signed.
    exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth
      (conj Halign (scalar_exact_board_raw_integer_aligned_load_route_total sys h tlb w va Halign)))))).
  - pose proof (scalar_exact_board_raw_integer_misaligned_load_route_from_singleton_clint
      sys h tlb w va Halign) as Hroute.
    destruct Hroute as [(exc & walk & Hfault) |
      [(first & pa_low & tlb_mid & exc & walk_low & walk_high & Hhigh) |
       [(first & pa & tlb_data & walk & Hlow_pma) |
       [(first & pa & tlb_data & fault & walk & Hlow_pmp) |
       [(first & pa_low & tlb_mid & pa_high & tlb_data & walk_low & walk_high & Hhigh_pma) |
       [(first & pa_low & tlb_mid & pa_high & tlb_data & fault & walk_low & walk_high & Hhigh_pmp) |
       [Hbare_pma |
       [(fault & Hbare_pmp) |
       [(pa & tlb_data & walk & len & second & Hrom_first_pmp) |
       [Hbare_sig |
       [(fault & Hbare_rom) |
       [(pa & tlb_data & walk & Htranslated_sig) |
       [(pa & tlb_data & walk & len & second & Hclint_first) |
       [(Hword & pa & tlb_mid & walk_low & walk_high & second & Hclint_high) |
       [(Hword & pa & pa_high & tlb_mid & tlb_data & walk_low & walk_high & second & Hram_clint) |
       [(from_rom & pa_low & tlb_mid & walk_low & walk_high & len & second & exc & Hmem_high_translation) |
       [(from_rom & pa_low & pa_high & tlb_mid & tlb_data & walk_low & walk_high & len & second & fault_va & Hmem_high_protection) |
       [(from_rom & pa_low & tlb_mid & walk_low & walk_high & len & second & tlb_data & Hmem_sig_fault) |
       [(Hw & from_rom & pa_low & tlb_mid & walk_low & walk_high & second & tlb_data & Hmem_sig) |
       [(from_rom & pa_low & pa_high & tlb_mid & tlb_data & walk_low & walk_high & len & second & Hmem_clint_fault) |
       [(Hw & pa & pa_high & tlb_mid & tlb_data & walk_low & walk_high & second & Hrom_clint) |
       [(len & second & from_rom_low & from_rom_high & pa_low & pa_high & tlb_mid & tlb_data & walk_low & walk_high & Hsplit_mem) |
       [(pa & fault & walk & tlb_mid & Hrom_pmp) |
       [(pa & tlb_data & walk & Hrom) |
       [(pa & tlb_data & walk & Hsingle) |
      [(first & pa_low & pa_high & tlb_mid & tlb_data & walk_low & walk_high & Hsplit) |
       [(Hw & pa_low & pa_high & second & walk_low & walk_high & tlb_mid & tlb_data & Hclint_high_protection) |
        [(Hw & pa & tlb_data & walk & Hclint_singleton) |
         [(Hw2 & pa2 & tlb_data2 & walk2 & Hclint_w2) |
          [(Hw4 & pa4 & tlb_data4 & walk4 & Hclint_w4) | Hbare_clint]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    + eapply scalar_exact_board_source_raw_integer_misaligned_load_first_translation_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, exc, walk.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign Hfault))))).
    + eapply scalar_exact_board_source_raw_integer_ram_low_high_load_translation_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, first, pa_low, tlb_mid, exc, walk_low, walk_high.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth Hhigh)))).
    + eapply scalar_exact_board_source_raw_integer_paged_load_low_pma_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, first, pa, tlb_data, walk.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth Hlow_pma)))).
    + eapply scalar_exact_board_source_raw_integer_paged_load_low_pmp_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, first, pa, tlb_data, fault, walk.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth Hlow_pmp)))).
    + eapply scalar_exact_board_source_raw_integer_ram_low_high_load_pma_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, first, pa_low, tlb_mid, pa_high, tlb_data, walk_low, walk_high.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth Hhigh_pma)))).
    + eapply scalar_exact_board_source_raw_integer_ram_low_high_load_pmp_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, first, pa_low, tlb_mid, pa_high, tlb_data, fault, walk_low, walk_high.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth Hhigh_pmp)))).
    + eapply scalar_exact_board_source_raw_integer_bare_misaligned_load_pma_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign Hbare_pma))))).
    + eapply scalar_exact_board_source_raw_integer_bare_misaligned_load_pmp_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, fault.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign Hbare_pmp))))).
    + destruct Hrom_first_pmp as (Hactive & Hplan & Hwalk & Hwalk_bus & fault & Hdenied).
      eapply scalar_exact_board_source_raw_integer_translated_first_range_rom_pmp_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, pa, fault, walk, tlb_data, len, second,
        (scalar_fault_address va pa fault).
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign
        (conj Hactive (conj Hplan (conj Hwalk (conj Hwalk_bus (conj Hdenied eq_refl)))))))))).
    + eapply scalar_exact_board_source_raw_integer_bare_misaligned_sig_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign Hbare_sig))))).
    + eapply scalar_exact_board_source_raw_integer_bare_misaligned_rom_load_pmp_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, fault.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign Hbare_rom))))).
    + eapply scalar_exact_board_source_raw_integer_translated_misaligned_sig_load_total_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, pa, tlb_data, walk.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign Htranslated_sig))))).
    + eapply scalar_exact_board_source_raw_integer_first_clint_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, pa, tlb_data, walk, len, second.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign Hclint_first))))).
    + subst w.
      destruct Hclint_high as (Hactive & Hplan & Hlow & Hchunk & Hwindow & Haccept &
        Hallow & Hwalk_low & Hwalk_high & [(exc & Hhigh) | (pa_high & tlb_data & Hhigh & Hwhy)]).
      * eapply scalar_exact_board_source_raw_integer_clint_low_high_load_translation_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic, signed, pa, tlb_mid, walk_low, walk_high, second, exc.
        exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign
          (conj Hactive (conj Hplan (conj Hlow (conj Hchunk (conj Hwindow (conj Haccept
          (conj Hallow (conj Hhigh (conj Hwalk_low Hwalk_high)))))))))))))).
      * destruct Hwhy as [(Hwindow_high & Hreject) | Hsuccess].
        -- eapply scalar_exact_board_source_raw_integer_clint_low_high_load_access_fault_step;
             [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
           split; [exact Hwait|]. split; [exact Hnone|].
           exists raw, fetch_txns, tlb, ic, signed, pa, pa_high, tlb_mid, tlb_data, walk_low, walk_high, second.
           exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign
             (conj Hactive (conj Hplan (conj Hlow (conj Hchunk (conj Hwindow (conj Haccept
             (conj Hallow (conj Hhigh (conj Hwindow_high (conj Hreject
             (conj Hwalk_low Hwalk_high)))))))))))))))).
        -- eapply scalar_exact_board_source_raw_integer_clint_low_high_load_success_step;
             [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
           split; [exact Hwait|]. split; [exact Hnone|].
           exists raw, fetch_txns, tlb, ic, signed, pa, pa_high, tlb_mid, tlb_data, walk_low, walk_high, second.
           exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign
             (conj Hactive (conj Hplan (conj Hlow (conj Hchunk (conj Hwindow (conj Haccept
             (conj Hallow (conj Hhigh (conj Hsuccess (conj Hwalk_low Hwalk_high))))))))))))))).
    + subst w.
      destruct Hram_clint as (Hactive & Hplan & Hlow & Hdeny & Hrange & Hhigh &
        Hwindow & Hwalk_low & Hwalk_high & [Hreject | (Haccept & Hallow)]).
      * eapply scalar_exact_board_source_raw_integer_ram_low_clint_high_load_access_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic, signed, pa, pa_high, tlb_mid, tlb_data, walk_low, walk_high, second.
        exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign
          (conj Hactive (conj Hplan (conj Hlow (conj Hdeny (conj Hrange
          (conj Hhigh (conj Hwindow (conj Hreject (conj Hwalk_low Hwalk_high)))))))))))))).
      * eapply scalar_exact_board_source_raw_integer_ram_low_clint_high_load_success_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic, signed, pa, pa_high, tlb_mid, tlb_data, walk_low, walk_high, second.
        exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign
          (conj Hactive (conj Hplan (conj Hlow (conj Hdeny (conj Hrange
          (conj Hhigh (conj Hwindow (conj Haccept (conj Hallow
          (conj Hwalk_low Hwalk_high))))))))))))))).
    + eapply scalar_exact_board_source_raw_integer_memory_low_high_load_translation_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, from_rom, pa_low, tlb_mid,
        walk_low, walk_high, len, second, exc.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign Hmem_high_translation))))).
    + eapply scalar_exact_board_source_raw_integer_memory_low_high_load_protection_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, from_rom, pa_low, pa_high,
        tlb_mid, tlb_data, walk_low, walk_high, len, second, fault_va.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign Hmem_high_protection))))).
    + eapply scalar_exact_board_source_raw_integer_memory_low_sig_high_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, from_rom, pa_low, tlb_mid, tlb_data, walk_low, walk_high, len, second.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign Hmem_sig_fault))))).
    + subst w.
      pose proof (Hwidth eq_refl) as Hsigned.
      eapply scalar_exact_board_source_raw_integer_memory_low_sig_high_load_success_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, signed, (bv_extract 20 12 raw),
        (bv_extract 15 5 raw), (bv_extract 7 5 raw),
        from_rom, second, pa_low, tlb_mid, tlb_data, walk_low, walk_high.
      exact (conj Hencoded (conj Hsigned (conj Hfetch (conj Hbus (conj Halign Hmem_sig))))).
    + eapply scalar_exact_board_source_raw_integer_memory_low_clint_high_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, from_rom, pa_low, pa_high,
        tlb_mid, tlb_data, walk_low, walk_high, len, second.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign Hmem_clint_fault))))).
    + subst w.
      destruct Hrom_clint as (Hactive & Hplan & Hlow & Hallow_low & Hrom_lo & Hrom_hi &
        Hhigh & Hwindow & Hwalk_low & Hwalk_high & [Hreject | (Haccept & Hallow)]).
      * eapply scalar_exact_board_source_raw_integer_rom_low_clint_high_load_access_fault_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic, signed, pa, pa_high, tlb_mid, tlb_data, walk_low, walk_high, second.
        exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign
          (conj Hactive (conj Hplan (conj Hlow (conj Hallow_low (conj Hrom_lo (conj Hrom_hi
          (conj Hhigh (conj Hwindow (conj Hreject (conj Hwalk_low Hwalk_high))))))))))))))).
      * eapply scalar_exact_board_source_raw_integer_rom_low_clint_high_load_success_step;
          [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
        split; [exact Hwait|]. split; [exact Hnone|].
        exists raw, fetch_txns, tlb, ic, signed, pa, pa_high, tlb_mid, tlb_data, walk_low, walk_high, second.
        exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign
          (conj Hactive (conj Hplan (conj Hlow (conj Hallow_low (conj Hrom_lo (conj Hrom_hi
          (conj Hhigh (conj Hwindow (conj Haccept (conj Hallow
          (conj Hwalk_low Hwalk_high)))))))))))))))).
    + eapply scalar_exact_board_source_raw_integer_split_memory_load_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, len, second, from_rom_low, from_rom_high,
        pa_low, pa_high, tlb_mid, tlb_data, walk_low, walk_high.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign Hsplit_mem))))).
    + eapply scalar_exact_board_source_raw_integer_translated_singleton_rom_pmp_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, pa, fault, walk, tlb_mid.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign Hrom_pmp))))).
    + eapply scalar_exact_board_source_raw_integer_singleton_rom_load_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, pa, tlb_data, walk.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth Hrom)))).
    + eapply scalar_exact_board_source_raw_integer_singleton_ram_load_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, pa, tlb_data, walk.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth (conj Halign Hsingle))))).
    + eapply scalar_exact_board_source_raw_integer_split_ram_load_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed, first, pa_low, pa_high, tlb_mid, tlb_data, walk_low, walk_high.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Hwidth Hsplit)))).
    + subst w.
      eapply scalar_exact_board_source_raw_integer_clint_low_high_load_protection_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, signed, pa_low, pa_high, second,
        walk_low, walk_high, tlb_mid, tlb_data.
      exact (conj Hfetch (conj Hbus (conj Hencoded
        (conj Hwidth (conj Halign Hclint_high_protection))))).
    + subst w.
      specialize (Hwidth eq_refl). subst signed.
      eapply scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, walk, pa, tlb_data.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Halign Hclint_singleton)))).
    + subst w.
      destruct Hclint_w2 as (Hactive2 & Hplan2 & Htrans2 & Hbus2 & Hwindow2).
      eapply scalar_exact_board_source_raw_integer_translated_w2_misaligned_clint_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, signed, fetch_txns, tlb, ic, walk2, pa2, tlb_data2.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Halign
        (conj Hactive2 (conj Hplan2 (conj Htrans2 (conj Hbus2 Hwindow2)))))))).
    + subst w.
      destruct Hclint_w4 as (Hactive4 & Hplan4 & Htrans4 & Hbus4 & Hwindow4).
      eapply scalar_exact_board_source_raw_integer_translated_w4_misaligned_clint_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, signed, fetch_txns, tlb, ic, walk4, pa4, tlb_data4.
      exact (conj Hfetch (conj Hbus (conj Hencoded (conj Halign
        (conj Hactive4 (conj Hplan4 (conj Htrans4 (conj Hbus4 Hwindow4)))))))).
    + destruct Hbare_clint as (Hbare & Hwindow).
      eapply scalar_exact_board_source_raw_integer_bare_misaligned_clint_load_fault_step;
        [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
      split; [exact Hwait|]. split; [exact Hnone|].
      exists raw, fetch_txns, tlb, ic, w, signed.
      exact (conj Hfetch (conj Hbus (conj Hencoded
        (conj Hwidth (conj Halign (conj Hbare Hwindow)))))).
Qed.

Theorem scalar_exact_board_source_raw_integer_load_dispatch_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_load_dispatch_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_load_dispatch_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.
