(** * Exact-board routing of the high fragment of a translated integer LOAD *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaHighW8LoadDeviceClassify
  ScalarAccessBoardExactPmaClintTranslatedAcceptedSecondRange
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaTranslatedHighLoadRangePmaCases
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedBootRomLoadSource
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaTranslatedHighW8LoadRoute
  SailScalarPhysicalBus
  ScalarAccessSourceTranslationTotal.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_translated_high_integer_load_route_total
    cs priv tlb va w len second ram :
  scalar_virtual_ranges true va w = [(va, len); second] ->
  exists walk result,
    translate_addr_direct cfg cs tlb priv AccLoad (fst second) walk result /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram /\
    scalar_exact_board_high_w8_load_route cs (effective_priv cs priv AccLoad) (snd second) result.
Proof.
  intro Hplan.
  destruct (scalar_sail_board_direct_translation_total 0x80000000 0 cs tlb priv
    AccLoad (fst second) ram ltac:(split; [reflexivity | apply Z.le_refl]))
    as (walk & result & Hwalk & Hram & _).
  exists walk, result. split; [exact Hwalk | split; [exact Hram |]].
  destruct result as [pa tlb' | exc]; [|constructor].
  pose proof (scalar_paged_second_range_page_aligned va w len second Hplan) as Hva.
  pose proof (scalar_direct_translation_page_offset cfg cs priv AccLoad tlb
    (fst second) walk pa tlb' Hwalk) as Hoffset.
  assert (Hpa : bv_unsigned pa mod 4096 = 0) by (etransitivity; [exact Hoffset|exact Hva]).
  destruct (scalar_paged_two_range_split va w len second Hplan) as (Hlen & _ & Hsecond).
  change (0 < Z.of_nat len < Z.of_nat (width_bytes w)) in Hlen.
  assert (Hbound : (width_bytes w <= 8)%nat) by (destruct w; simpl; lia).
  assert (Hsize : 0 < Z.of_nat (snd second)).
  { rewrite Hsecond. cbn [snd]. lia. }
  destruct (scalar_exact_board_page_aligned_high_load_pma_cases pa (Z.of_nat (snd second))
    Hsize Hpa) as [Hnone | [(_ & ->) | [(_ & ->) | [(_ & Hclint) | (_ & Hinside)]]]].
  - now apply HighW8LoadPmaFault.
  - destruct (decide (w = W8)) as [-> | Hnot8].
    + change (0 < Z.of_nat len < 8) in Hlen.
      assert (Hnat : (0 < len < 8)%nat) by lia.
      destruct (scalar_exact_board_high_w8_sig_load_classify cs priv len second Hnat ltac:(now rewrite Hsecond))
        as [(_ & Hfour & Hpmp) | Hfault].
      * now apply HighW8LoadSigAccepted.
      * now apply HighW8LoadSigFault.
    + apply HighW8LoadSigFault. intro Hfour.
      rewrite Hsecond in Hfour.
      destruct w; cbn [snd width_bytes] in Hfour, Hlen; try lia.
      exfalso; exact (Hnot8 eq_refl).
  - assert (Hrom : sail_physical_byte_range (vb_rom_base board) (vb_rom_size board)
      scalar_boot_rom_load_pa (snd second) = true).
    { unfold sail_physical_byte_range. cbn [board vb_rom_base vb_rom_size
        sail_rva20s64_board_config scalar_boot_rom_load_pa].
      apply bool_decide_eq_true.
      change (bv_unsigned (Z_to_bv 64 0x1000)) with 0x1000.
      change (0x1000 <= 0x1000 /\ 0x1000 + Z.of_nat (snd second) <= 0x2000).
      assert (Hnat : (snd second <= 8)%nat).
      { rewrite Hsecond. cbn [snd]. lia. }
      apply Nat2Z.inj_le in Hnat. simpl in Hnat. lia. }
    destruct (scalar_first_denied (scalar_physical_checks cs
      (effective_priv cs priv AccLoad) AccLoad scalar_boot_rom_load_pa (snd second) pma_rom_attrs))
      as [fault|] eqn:Hcheck.
    + eapply HighW8LoadRomFault; eauto.
    + eapply HighW8LoadRomAccepted; eauto.
  - destruct (decide (w = W8)) as [-> | Hnot8].
    + destruct (scalar_exact_board_high_w8_clint_load_classify cfg cs priv tlb
        va len second walk pa tlb' Hplan Hwalk Hclint)
        as [(_ & Hfour & Haccept & Hpmp) | Hfault].
      * apply HighW8LoadClintAccepted; try assumption. now rewrite Hfour in Hclint.
      * now apply HighW8LoadClintFault.
    + apply HighW8LoadClintFault; [exact Hclint|].
      intros _.
      assert (Hdecision : Decision
        (scalar_clint_native_register_rejected pa (scalar_uniform_width pa (snd second))))
        by (unfold scalar_clint_native_register_rejected; apply _).
      destruct (decide (scalar_clint_native_register_rejected pa (scalar_uniform_width pa (snd second))))
        as [Hreject | Haccept]; [exact Hreject|].
      destruct (scalar_clint_translated_accepted_second_range cfg cs priv AccLoad tlb
        va w len second walk pa tlb' Hplan Hwalk Hclint Haccept) as [Himpossible _].
      exfalso; exact (Hnot8 Himpossible).
  - assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (snd second) = true).
    { unfold sail_physical_byte_range. apply bool_decide_eq_true. exact Hinside. }
    destruct (scalar_first_denied (scalar_physical_checks cs
      (effective_priv cs priv AccLoad) AccLoad pa (snd second) pma_ram_attrs)) as [fault|] eqn:Hcheck.
    + now apply HighW8LoadRamFault with (fault := fault).
    + now apply HighW8LoadRamAccepted.
Qed.
