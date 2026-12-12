(** * Exact-board routing of the high fragment of a translated W8 load *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaHighW8LoadDeviceClassify
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaTranslatedHighLoadRangePmaCases
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedBootRomLoadSource
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  SailScalarPhysicalBus
  ScalarAccessSourceTranslationTotal.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Inductive scalar_exact_board_high_w8_load_route cs eff len : TransResult -> Prop :=
| HighW8LoadTranslationFault exc :
    scalar_exact_board_high_w8_load_route cs eff len (TransFault exc)
| HighW8LoadPmaFault pa tlb :
    pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None ->
    scalar_exact_board_high_w8_load_route cs eff len (TransOk pa tlb)
| HighW8LoadClintAccepted pa tlb :
    len = 4%nat ->
    scalar_clint_window pa 4 ->
    ~ scalar_clint_native_register_rejected pa W4 ->
    pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
    scalar_exact_board_high_w8_load_route cs eff len (TransOk pa tlb)
| HighW8LoadClintFault pa tlb :
    scalar_clint_window pa (Z.of_nat len) ->
    (negb (scalar_aligned_odd_range pa len) &&
      pmp_check (csr_pmp cs) eff pa (scalar_uniform_width pa len) AccLoad = true ->
      scalar_clint_native_register_rejected pa (scalar_uniform_width pa len)) ->
    scalar_exact_board_high_w8_load_route cs eff len (TransOk pa tlb)
| HighW8LoadSigAccepted tlb :
    len = 4%nat ->
    pmp_check (csr_pmp cs) eff scalar_sig_version_load_pa W4 AccLoad = true ->
    scalar_exact_board_high_w8_load_route cs eff len (TransOk scalar_sig_version_load_pa tlb)
| HighW8LoadSigFault tlb :
    (len = 4%nat -> pmp_check (csr_pmp cs) eff scalar_sig_version_load_pa W4 AccLoad = false) ->
    scalar_exact_board_high_w8_load_route cs eff len (TransOk scalar_sig_version_load_pa tlb)
| HighW8LoadRomFault pa tlb fault :
    pa = scalar_boot_rom_load_pa ->
    sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa len = true ->
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_rom_attrs) = Some fault ->
    scalar_exact_board_high_w8_load_route cs eff len (TransOk pa tlb)
| HighW8LoadRomAccepted pa tlb :
    pa = scalar_boot_rom_load_pa ->
    sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa len = true ->
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_rom_attrs) = None ->
    scalar_exact_board_high_w8_load_route cs eff len (TransOk pa tlb)
| HighW8LoadRamFault pa tlb fault :
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = Some fault ->
    scalar_exact_board_high_w8_load_route cs eff len (TransOk pa tlb)
| HighW8LoadRamAccepted pa tlb :
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = None ->
    scalar_exact_board_high_w8_load_route cs eff len (TransOk pa tlb).

Theorem scalar_exact_board_translated_high_w8_load_route_total
    cs priv tlb va len second ram :
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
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
  pose proof (scalar_paged_second_range_page_aligned va W8 len second Hplan) as Hva.
  pose proof (scalar_direct_translation_page_offset cfg cs priv AccLoad tlb
    (fst second) walk pa tlb' Hwalk) as Hoffset.
  assert (Hpa : bv_unsigned pa mod 4096 = 0) by (etransitivity; [exact Hoffset|exact Hva]).
  destruct (scalar_paged_two_range_split va W8 len second Hplan) as (Hlen & _ & Hsecond).
  change (0 < Z.of_nat len < 8) in Hlen.
  assert (Hsize : 0 < Z.of_nat (snd second)).
  { rewrite Hsecond. change (0 < Z.of_nat (8 - len)%nat). lia. }
  destruct (scalar_exact_board_page_aligned_high_load_pma_cases pa (Z.of_nat (snd second))
    Hsize Hpa) as [Hnone | [(_ & ->) | [(_ & ->) | [(_ & Hclint) | (_ & Hinside)]]]].
  - now apply HighW8LoadPmaFault.
  - assert (Hnat : (0 < len < 8)%nat) by lia.
    destruct (scalar_exact_board_high_w8_sig_load_classify cs priv len second Hnat ltac:(now rewrite Hsecond))
      as [(_ & Hfour & Hpmp) | Hfault].
    + now apply HighW8LoadSigAccepted.
    + now apply HighW8LoadSigFault.
  - assert (Hrom : sail_physical_byte_range (vb_rom_base board) (vb_rom_size board)
      scalar_boot_rom_load_pa (snd second) = true).
    { unfold sail_physical_byte_range. cbn [board vb_rom_base vb_rom_size
        sail_rva20s64_board_config scalar_boot_rom_load_pa].
      apply bool_decide_eq_true.
      change (bv_unsigned (Z_to_bv 64 0x1000)) with 0x1000.
      change (0x1000 <= 0x1000 /\ 0x1000 + Z.of_nat (snd second) <= 0x2000).
      assert (Hnat : (snd second <= 8)%nat).
      { rewrite Hsecond. apply Nat.le_sub_l. }
      apply Nat2Z.inj_le in Hnat. simpl in Hnat. lia. }
    destruct (scalar_first_denied (scalar_physical_checks cs
      (effective_priv cs priv AccLoad) AccLoad scalar_boot_rom_load_pa (snd second) pma_rom_attrs))
      as [fault|] eqn:Hcheck.
    + eapply HighW8LoadRomFault; eauto.
    + eapply HighW8LoadRomAccepted; eauto.
  - destruct (scalar_exact_board_high_w8_clint_load_classify cfg cs priv tlb
      va len second walk pa tlb' Hplan Hwalk Hclint)
      as [(_ & Hfour & Haccept & Hpmp) | Hfault].
    + apply HighW8LoadClintAccepted; try assumption. now rewrite Hfour in Hclint.
    + now apply HighW8LoadClintFault.
  - assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (snd second) = true).
    { unfold sail_physical_byte_range. apply bool_decide_eq_true. exact Hinside. }
    destruct (scalar_first_denied (scalar_physical_checks cs
      (effective_priv cs priv AccLoad) AccLoad pa (snd second) pma_ram_attrs)) as [fault|] eqn:Hcheck.
    + now apply HighW8LoadRamFault with (fault := fault).
    + now apply HighW8LoadRamAccepted.
Qed.
