(** * Physical routing for the complete W8 fragment of a singleton load *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaWord64LoadPmaCases
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultFromWalk.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_word64_singleton_load_route cs eff pa :
  pma_check_range cfg pa 8 AccLoad false false = None \/
  range_contains sail_sig_base sail_sig_size pa W8 = true \/
  scalar_clint_window pa 8 \/
  (exists from_rom fault, scalar_exact_board_memory_range_pmp_denied from_rom cs eff pa 8 fault) \/
  (exists from_rom, scalar_exact_board_memory_read_range from_rom cs eff pa 8).
Proof.
  destruct (scalar_exact_board_word64_load_pma_cases pa)
    as [Hpma | [[_ Hsig] | [[_ Hrom] | [[_ Hclint] | [_ Hram]]]]].
  - now left.
  - right; left. unfold range_contains. now apply bool_decide_true.
  - assert (Hrange : sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa 8 = true).
    { unfold sail_physical_byte_range. now apply bool_decide_true. }
    right; right; right.
    destruct (scalar_first_denied (scalar_physical_checks cs eff AccLoad pa 8 pma_rom_attrs)) eqn:Hcheck.
    + left. exists true, p. exact (conj Hrange Hcheck).
    + right. exists true. exact (conj Hcheck Hrange).
  - right; right. now left.
  - assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa 8 = true).
    { unfold sail_physical_byte_range. now apply bool_decide_true. }
    right; right; right.
    destruct (scalar_first_denied (scalar_physical_checks cs eff AccLoad pa 8 pma_ram_attrs)) eqn:Hcheck.
    + left. exists false, p. exact (conj Hrange Hcheck).
    + right. exists false. exact (conj Hcheck Hrange).
Qed.
