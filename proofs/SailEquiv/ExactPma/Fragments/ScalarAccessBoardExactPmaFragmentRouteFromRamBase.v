(** * Derive a scalar fragment's exact PMA route from its RAM lower bound *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus
  ScalarAccessBoardExactPmaSuccessfulReadRamSpan RunnerSailReducedCoverage.

Open Scope Z_scope.

(** At or above RAM's base, a positive-width fragment either fails the
    source PMA check or fits entirely in the board's RAM aperture. *)
Theorem scalar_exact_board_fragment_route_from_ram_base ram_size hid pa (len : nat)
    access lrsc ptw :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  (0 < len)%nat ->
  0x80000000 <= bv_unsigned pa ->
  pma_check_range cfg pa (Z.of_nat len) access lrsc ptw = None \/
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true.
Proof.
  intros board cfg Hlen Hbase.
  destruct (pma_check_range cfg pa (Z.of_nat len) access lrsc ptw) as [attrs|] eqn:Hpma.
  - right.
    pose proof (scalar_exact_board_checked_pma_above_ram_base ram_size hid pa (Z.of_nat len)
      access lrsc ptw attrs ltac:(lia) Hbase Hpma) as ->.
    destruct (runner_sail_main_memory_pma_bounds ram_size hid pa
      (Z.of_nat len) access lrsc ptw pma_ram_attrs Hpma eq_refl) as (Hlo & Hhi).
    unfold sail_physical_byte_range.
    apply bool_decide_true. now split.
  - now left.
Qed.
