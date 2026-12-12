(** * Classify the first physical fragment of an integer store

This module isolates the PMA/PMP decision for the first fragment.  It leaves
the successful RAM continuation and the singleton CLINT callbacks to their
existing clients.
*)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaStorePmaCases
  ScalarAccessBoardExactPmaTranslatedFirstStorePmaCases
  ScalarAccessBoardExactPmaFirstClintW8FragmentClassify
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  SailScalarPhysicalBus.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Inductive scalar_exact_board_first_integer_store_route
    (cs : CsrState) (eff : PrivilegeMode) (pa : paddr) (len : nat)
    (w : AccessWidth) : Prop :=
| FirstIntegerStorePmaRejected :
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = None ->
    scalar_exact_board_first_integer_store_route cs eff pa len w
| FirstIntegerStoreRamDenied fault :
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some pma_ram_attrs ->
    0x80000000 <= bv_unsigned pa ->
    bv_unsigned pa + Z.of_nat len <= 0x100000000 ->
    scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = Some fault ->
    scalar_exact_board_first_integer_store_route cs eff pa len w
| FirstIntegerStoreRamAllowed :
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some pma_ram_attrs ->
    0x80000000 <= bv_unsigned pa ->
    bv_unsigned pa + Z.of_nat len <= 0x100000000 ->
    scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None ->
    scalar_exact_board_first_integer_store_route cs eff pa len w
| FirstIntegerStoreClint :
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some pma_mmio_attrs ->
    scalar_clint_window pa (Z.of_nat len) ->
    (len < width_bytes w)%nat ->
    (scalar_first_clint_w8_fragment_accepted cs eff pa len \/
     scalar_first_clint_w8_fragment_rejected cs eff pa len) ->
    scalar_exact_board_first_integer_store_route cs eff pa len w
| FirstIntegerStoreClintSingleton :
    len = width_bytes w ->
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some pma_mmio_attrs ->
    scalar_clint_window pa (Z.of_nat len) ->
    scalar_exact_board_first_integer_store_route cs eff pa len w
| FirstIntegerStoreSigFragment :
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some pma_mmio_attrs ->
    sail_sig_base <= bv_unsigned pa ->
    bv_unsigned pa + Z.of_nat len <= sail_sig_base + sail_sig_size ->
    scalar_exact_board_first_integer_store_route cs eff pa len w.

Theorem scalar_exact_board_first_integer_store_route_classify
    cs eff pa len w :
  (0 < len <= width_bytes w)%nat ->
  scalar_exact_board_first_integer_store_route cs eff pa len w.
Proof.
  intros [Hpositive Hbound].
  assert (HlenZ : 0 < Z.of_nat len) by lia.
  destruct (scalar_exact_board_store_pma_cases pa (Z.of_nat len) HlenZ)
    as [Hpma | [[Hsigpma Hsig] | [[Hclintpma Hclint] | [Hram Hramrange]]]].
  - now apply FirstIntegerStorePmaRejected.
  - eapply FirstIntegerStoreSigFragment; [exact Hsigpma|lia|lia].
  - destruct (Nat.eq_dec len (width_bytes w)) as [Hwhole | Hsplit].
    + eapply FirstIntegerStoreClintSingleton; eauto.
    + pose proof (scalar_exact_board_first_clint_w8_fragment_classify
        cs eff pa len ltac:(destruct w; cbn [width_bytes] in *; lia) Hclint) as Hclass.
      eapply FirstIntegerStoreClint; [exact Hclintpma|exact Hclint|lia|exact Hclass].
  - destruct (scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs))
      as [fault|] eqn:Hdenied.
    + eapply FirstIntegerStoreRamDenied; [exact Hram|lia|lia|exact Hdenied].
    + eapply FirstIntegerStoreRamAllowed; [exact Hram|lia|lia|exact Hdenied].
Qed.

(** SIG accesses in this ISA fragment are the three native integer store
    widths.  The caller supplies the full-width SIG containment fact because
    a page-crossing first fragment can be shorter than the instruction. *)
Definition scalar_exact_board_integer_sig_store_width (pa : paddr) (w : AccessWidth) : Prop :=
  (w = W2 /\ range_contains sail_sig_base sail_sig_size pa W2 = true) \/
  (w = W4 /\ range_contains sail_sig_base sail_sig_size pa W4 = true) \/
  (w = W8 /\ range_contains sail_sig_base sail_sig_size pa W8 = true).

Theorem scalar_exact_board_integer_sig_store_width_classify pa w :
  (w = W2 \/ w = W4 \/ w = W8) ->
  range_contains sail_sig_base sail_sig_size pa w = true ->
  scalar_exact_board_integer_sig_store_width pa w.
Proof.
  intros [Hw | [Hw | Hw]] Hrange; subst w.
  - now left.
  - now right; left.
  - now right; right.
Qed.
