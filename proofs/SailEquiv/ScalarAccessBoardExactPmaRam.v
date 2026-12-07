(** * Physically contained RAM data accesses under the exact runtime PMA table *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessDataPmaAccess ScalarAccessBoardRamPma ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaAddresses.

Open Scope Z_scope.

Theorem scalar_exact_board_ram_data_permissions ram_size s pa w (store : bool) :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let width := width_bytes_Z w in
  0 < ram_size <= 0x80000000 ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  pma_check_range cfg pa width (if store then AccStore else AccLoad) false false = Some pma_ram_attrs /\
  scalar_data_pma_allows s store pa width /\
  bv_unsigned pa + width < bv_modulus 64 /\
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa /\
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa.
Proof.
  intros board cfg width Hsize Hrange Htable.
  unfold sail_physical_byte_range in Hrange. apply bool_decide_eq_true_1 in Hrange.
  change (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + width <= 0x80000000 + ram_size) in Hrange.
  destruct Hrange as [Hlo Hhi].
  assert (Hwidth : 0 < width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  assert (Hsource : pma_check_range cfg pa width (if store then AccStore else AccLoad)
      false false = Some pma_ram_attrs).
  { unfold cfg, board. destruct store; unfold pma_check_range; rewrite Hvalid;
      rewrite scalar_sail_board_ram_pma_lookup by (try assumption; lia); reflexivity. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses ram_size s store pa width
    Hsize Htable Hwidth) as (trace & Hrun).
  change (sail_run (with_registers reject_effects)
    (Sail.pmaCheck (ST.Physaddr pa) width (if store then ST.Store ST.Data else ST.Load ST.Data)
      ST.PBMT_PMA false) s
    (match pma_check_range cfg pa width (if store then AccStore else AccLoad) false false with
     | Some _ => Values.Ok (ST.Build_Phys_Mem_Access_Info
         (if Sail.is_aligned_paddr (ST.Physaddr pa) width then ST.CannotSplit else ST.CanSplit) 0)
     | None => Values.Err (if store then ST.E_SAMO_Access_Fault tt else ST.E_Load_Access_Fault tt)
     end) s trace) in Hrun.
  rewrite Hsource in Hrun.
  split; [exact Hsource|]. split; [now exists trace|].
  repeat split.
  - change (bv_unsigned pa + width < 18446744073709551616). lia.
  - change (34340864 < bv_unsigned pa). lia.
  - change (201326624 < bv_unsigned pa). lia.
Qed.
