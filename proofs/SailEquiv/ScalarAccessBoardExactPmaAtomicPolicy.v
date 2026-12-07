(** * Source atomic access eligibility on the exact Sail board *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardRamPma.

Open Scope Z_scope.

Local Lemma scalar_atomic_pma_filter ram_size hid pa w (allows : PMAAttributes -> bool) :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  0 < ram_size <= 0x80000000 ->
  allows pma_mmio_attrs = false ->
  allows pma_rom_attrs = false ->
  allows pma_ram_attrs = true ->
  (if negb (paddr_valid pa) then None
   else match lookup_pma (cfg_regions cfg) pa (width_bytes_Z w) with
        | Some attrs => if allows attrs then Some attrs else None
        | None => None
        end) =
  if range_contains (vb_ram_base board) (vb_ram_size board) pa w then Some pma_ram_attrs else None.
Proof.
  intros board cfg Hsize Hio Hrom Hram.
  destruct (range_contains (vb_ram_base board) (vb_ram_size board) pa w) eqn:Hrange.
  - unfold range_contains in Hrange. apply bool_decide_eq_true in Hrange.
    change (0x80000000 <= bv_unsigned pa /\
      bv_unsigned pa + width_bytes_Z w <= 0x80000000 + ram_size) in Hrange.
    destruct Hrange as [Hlo Hhi].
    assert (Hwidth : 0 < width_bytes_Z w) by (destruct w; reflexivity).
    assert (Hvalid : paddr_valid pa = true).
    { unfold paddr_valid. apply bool_decide_eq_true.
      change (bv_unsigned pa < 72057594037927936). lia. }
    rewrite Hvalid. cbn [negb].
    unfold cfg, board.
    rewrite (scalar_sail_board_ram_pma_lookup ram_size hid pa (width_bytes_Z w)
      Hsize Hwidth Hlo Hhi), Hram. reflexivity.
  - destruct (paddr_valid pa); [|reflexivity].
    assert (Hentry : pma_region_contains
      (mkPMARegion (Z_to_bv 64 0x80000000) ram_size pma_ram_attrs) pa (width_bytes_Z w) = false).
    { change (range_contains (vb_ram_base board) (vb_ram_size board) pa w = false).
      exact Hrange. }
    unfold cfg, board, board_to_platform_cfg, sail_rva20s64_board_config.
    cbn [negb cfg_regions vb_sail_profile app vb_rom_base vb_rom_size vb_clint_base
      vb_clint_size vb_plic_base vb_plic_size vb_uart_base vb_uart_size
      vb_blk_base vb_blk_size vb_ram_base vb_ram_size lookup_pma].
    rewrite Hentry.
    repeat match goal with
    | |- context [pma_region_contains ?region pa (width_bytes_Z w)] =>
        destruct (pma_region_contains region pa (width_bytes_Z w));
          cbn; try rewrite Hrom; try rewrite Hio; try reflexivity
    end.
Qed.

Theorem scalar_exact_board_atomic_pma_policy ram_size hid pa w :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let selected := if range_contains (vb_ram_base board) (vb_ram_size board) pa w
                  then Some pma_ram_attrs else None in
  0 < ram_size <= 0x80000000 ->
  pma_check_access cfg pa w AccLoad true false = selected /\
  pma_check_access cfg pa w AccStore true false = selected /\
  pma_check_access cfg pa w AccAMO false false = selected.
Proof.
  cbv zeta.
  intro Hsize. repeat split;
    (apply scalar_atomic_pma_filter; [exact Hsize | reflexivity | reflexivity | reflexivity]).
Qed.
