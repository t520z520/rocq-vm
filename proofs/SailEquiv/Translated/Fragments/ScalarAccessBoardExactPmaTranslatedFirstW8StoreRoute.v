(** * Exact-board routing of the first fragment of a translated W8 store *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaTranslatedFirstStorePmaCases
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaTranslatedFirstWordGeometry
  SailScalarPhysicalBus ScalarAccessBoardExactPmaFirstClintW8FragmentClassify
  ScalarAccessSourceTranslationTotal.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Inductive scalar_exact_board_first_w8_store_route cs eff len : TransResult -> Prop :=
| FirstW8StoreTranslationFault exc :
    scalar_exact_board_first_w8_store_route cs eff len (TransFault exc)
| FirstW8StorePmaFault pa tlb :
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = None ->
    scalar_exact_board_first_w8_store_route cs eff len (TransOk pa tlb)
| FirstW8StoreClintFault pa tlb :
    scalar_clint_window pa (Z.of_nat len) ->
    scalar_first_clint_w8_fragment_rejected cs eff pa len ->
    scalar_exact_board_first_w8_store_route cs eff len (TransOk pa tlb)
| FirstW8StoreClintAccepted pa tlb :
    scalar_clint_window pa (Z.of_nat len) ->
    scalar_first_clint_w8_fragment_accepted cs eff pa len ->
    scalar_exact_board_first_w8_store_route cs eff len (TransOk pa tlb)
| FirstW8StoreRamFault pa tlb fault :
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = Some fault ->
    scalar_exact_board_first_w8_store_route cs eff len (TransOk pa tlb)
| FirstW8StoreRamAccepted pa tlb :
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None ->
    scalar_exact_board_first_w8_store_route cs eff len (TransOk pa tlb).

Theorem scalar_exact_board_translated_first_w8_store_route_total
    cs priv tlb va len second ram :
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
  exists walk result,
    translate_addr_direct cfg cs tlb priv AccStore va walk result /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram /\
    scalar_exact_board_first_w8_store_route cs (effective_priv cs priv AccStore) len result.
Proof.
  intro Hplan.
  destruct (scalar_sail_board_direct_translation_total 0x80000000 0 cs tlb priv
    AccStore va ram ltac:(split; [reflexivity | apply Z.le_refl]))
    as (walk & result & Hwalk & Hram & _).
  exists walk, result. split; [exact Hwalk | split; [exact Hram |]].
  destruct result as [pa tlb' | exc]; [|constructor].
  destruct (scalar_exact_board_translated_first_store_pma_cases
    cs priv tlb va W8 len second walk pa tlb' Hplan Hwalk)
    as [Hnone | [(_ & Hclint) | (_ & Hinside)]].
  - now apply FirstW8StorePmaFault.
  - pose proof (proj1 (scalar_paged_two_range_split va W8 len second Hplan)) as Hlen.
    change (0 < Z.of_nat len < 8) in Hlen.
    destruct (scalar_exact_board_first_clint_w8_fragment_classify
      cs (effective_priv cs priv AccStore) pa len ltac:(lia) Hclint) as [Hallow|Hdeny].
    + now apply FirstW8StoreClintAccepted.
    + now apply FirstW8StoreClintFault.
  - assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true).
    { unfold sail_physical_byte_range. apply bool_decide_eq_true. exact Hinside. }
    destruct (scalar_first_denied (scalar_physical_checks cs
      (effective_priv cs priv AccStore) AccStore pa len pma_ram_attrs)) as [fault|] eqn:Hcheck.
    + now apply FirstW8StoreRamFault with (fault := fault).
    + now apply FirstW8StoreRamAccepted.
Qed.
