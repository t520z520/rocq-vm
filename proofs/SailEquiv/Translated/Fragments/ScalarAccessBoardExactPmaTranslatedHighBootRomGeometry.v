(** * A high translated fragment in the boot ROM starts at its first word *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailScalarPhysicalBus
  ScalarAccessBoardExactPmaClintTranslatedFragmentGeometry
  ScalarAccessBoardExactPmaClintTranslatedSecondLoadGeometry
  ScalarAccessBoardExactPmaTranslatedBootRomLoadSource.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_exact_board_translated_high_boot_rom_address
    cfg cs tlb priv access va len second walk pa tlb' :
  scalar_virtual_ranges true va W8 = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv access (fst second) walk (TransOk pa tlb') ->
  sail_physical_byte_range (vb_rom_base (sail_rva20s64_board_config 0x80000000))
    (vb_rom_size (sail_rva20s64_board_config 0x80000000)) pa 4 = true ->
  pa = scalar_boot_rom_load_pa.
Proof.
  intros Hplan Htranslation Hrange.
  pose proof (scalar_paged_second_range_page_aligned va W8 len second Hplan) as Hva.
  pose proof (scalar_direct_translation_page_offset cfg cs priv access tlb
    (fst second) walk pa tlb' Htranslation) as Hpa.
  rewrite Hva in Hpa.
  unfold sail_physical_byte_range in Hrange.
  apply bool_decide_eq_true_1 in Hrange as [Hlo Hhi].
  change (0x1000 <= bv_unsigned pa) in Hlo.
  change (bv_unsigned pa + 4 <= 0x2000) in Hhi.
  pose proof (Z.div_mod (bv_unsigned pa) 4096 ltac:(discriminate)) as Hdiv.
  rewrite Hpa in Hdiv.
  apply bv_eq. unfold scalar_boot_rom_load_pa. change (bv_unsigned pa = 0x1000).
  clear -Hlo Hhi Hdiv. lia.
Qed.
