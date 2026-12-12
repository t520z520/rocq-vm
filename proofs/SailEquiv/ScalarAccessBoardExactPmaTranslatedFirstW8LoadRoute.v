(** * Exact-board routing of the first fragment of a translated W8 load *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaTranslatedFirstClintRangeCases
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaTranslatedFirstLoadPmaCases
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  SailScalarPhysicalBus
  ScalarAccessSourceTranslationTotal.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Inductive scalar_exact_board_first_w8_load_route cs eff len : TransResult -> Prop :=
| FirstW8LoadTranslationFault exc :
    scalar_exact_board_first_w8_load_route cs eff len (TransFault exc)
| FirstW8LoadPmaFault pa tlb :
    pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None ->
    scalar_exact_board_first_w8_load_route cs eff len (TransOk pa tlb)
| FirstW8LoadClintAccepted pa tlb :
    len = 4%nat ->
    scalar_uniform_width pa len = W4 ->
    scalar_clint_window pa 4 ->
    ~ scalar_clint_native_register_rejected pa W4 ->
    pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
    scalar_exact_board_first_w8_load_route cs eff len (TransOk pa tlb)
| FirstW8LoadClintFault pa tlb :
    scalar_clint_window pa (Z.of_nat len) ->
    (negb (scalar_aligned_odd_range pa len) &&
      pmp_check (csr_pmp cs) eff pa (scalar_uniform_width pa len) AccLoad = true ->
      scalar_clint_native_register_rejected pa (scalar_uniform_width pa len)) ->
    scalar_exact_board_first_w8_load_route cs eff len (TransOk pa tlb)
| FirstW8LoadRomFault pa tlb fault :
    sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa len = true ->
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_rom_attrs) = Some fault ->
    scalar_exact_board_first_w8_load_route cs eff len (TransOk pa tlb)
| FirstW8LoadRomAccepted pa tlb :
    sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa len = true ->
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_rom_attrs) = None ->
    scalar_exact_board_first_w8_load_route cs eff len (TransOk pa tlb)
| FirstW8LoadRamFault pa tlb fault :
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = Some fault ->
    scalar_exact_board_first_w8_load_route cs eff len (TransOk pa tlb)
| FirstW8LoadRamAccepted pa tlb :
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = None ->
    scalar_exact_board_first_w8_load_route cs eff len (TransOk pa tlb).

Theorem scalar_exact_board_translated_first_w8_load_route_total
    cs priv tlb va len second ram :
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
  exists walk result,
    translate_addr_direct cfg cs tlb priv AccLoad va walk result /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram /\
    scalar_exact_board_first_w8_load_route cs (effective_priv cs priv AccLoad) len result.
Proof.
  intro Hplan.
  destruct (scalar_sail_board_direct_translation_total 0x80000000 0 cs tlb priv
    AccLoad va ram ltac:(split; [reflexivity | apply Z.le_refl]))
    as (walk & result & Hwalk & Hram & _).
  exists walk, result. split; [exact Hwalk | split; [exact Hram |]].
  destruct result as [pa tlb' | exc]; [|constructor].
  destruct (scalar_exact_board_translated_first_load_pma_cases
    cs priv tlb va W8 len second walk pa tlb' Hplan Hwalk)
    as [Hnone | [(_ & Hrom) | [(_ & Hclint) | (_ & Hinside)]]].
  - now apply FirstW8LoadPmaFault.
  - assert (Hrange : sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa len = true).
    { unfold sail_physical_byte_range. apply bool_decide_eq_true. exact Hrom. }
    destruct (scalar_first_denied (scalar_physical_checks cs
      (effective_priv cs priv AccLoad) AccLoad pa len pma_rom_attrs)) as [fault|] eqn:Hcheck.
    + now apply FirstW8LoadRomFault with (fault := fault).
    + now apply FirstW8LoadRomAccepted.
  - destruct (scalar_exact_board_translated_first_clint_range_cases cfg cs priv tlb
      va W8 len second walk pa tlb' Hplan Hwalk Hclint)
      as [Hfault | (_ & Hfour & _ & _ & Hwidth & Hwindow & _ & Haccept & Hpmp)].
    + now apply FirstW8LoadClintFault.
    + now apply FirstW8LoadClintAccepted.
  - assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true).
    { unfold sail_physical_byte_range. apply bool_decide_eq_true. exact Hinside. }
    destruct (scalar_first_denied (scalar_physical_checks cs
      (effective_priv cs priv AccLoad) AccLoad pa len pma_ram_attrs)) as [fault|] eqn:Hcheck.
    + now apply FirstW8LoadRamFault with (fault := fault).
    + now apply FirstW8LoadRamAccepted.
Qed.
