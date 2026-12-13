(** * Physical routing for the complete physical range of a singleton load *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaAlignedLoadPmaCases
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange
  ScalarAccessBoardExactPmaTranslatedMemoryLowHighPmpFaultFromWalk.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Theorem scalar_exact_board_singleton_load_route cs eff pa w :
  pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = None \/
  range_contains sail_sig_base sail_sig_size pa w = true \/
  scalar_clint_window pa (width_bytes_Z w) \/
  (exists from_rom fault, scalar_exact_board_memory_range_pmp_denied from_rom cs eff pa (width_bytes w) fault) \/
  (exists from_rom, scalar_exact_board_memory_read_range from_rom cs eff pa (width_bytes w)).
Proof.
  destruct (scalar_exact_board_load_pma_cases pa (width_bytes_Z w)
      ltac:(destruct w; reflexivity))
    as [Hpma | [[_ Hsig] | [[_ Hrom] | [[_ Hclint] | [_ Hram]]]]].
  - now left.
  - right; left. unfold range_contains. now apply bool_decide_true.
  - assert (Hrange : sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa (width_bytes w) = true).
    { unfold sail_physical_byte_range. now apply bool_decide_true. }
    right; right; right.
    destruct (scalar_first_denied (scalar_physical_checks cs eff AccLoad pa (width_bytes w) pma_rom_attrs)) eqn:Hcheck.
    + left. exists true, p. exact (conj Hrange Hcheck).
    + right. exists true. exact (conj Hcheck Hrange).
  - right; right. now left.
  - assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true).
    { unfold sail_physical_byte_range. now apply bool_decide_true. }
    right; right; right.
    destruct (scalar_first_denied (scalar_physical_checks cs eff AccLoad pa (width_bytes w) pma_ram_attrs)) eqn:Hcheck.
    + left. exists false, p. exact (conj Hrange Hcheck).
    + right. exists false. exact (conj Hcheck Hrange).
Qed.
