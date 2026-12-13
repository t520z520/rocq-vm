(** * Pointwise permissions and register framing for concrete board data accesses *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  PCBridge ClockBridge FenceEquiv IrqEquivUpdateFull ScalarAccessUpdateMip
  ScalarAccessDataPmaAccess ScalarAccessBoardDataPma ScalarAccessBootPma.
From RocqVMProofs.SailEquiv Require SailIrqUpdate.

Open Scope Z_scope.

Lemma scalar_board_data_register_frame s fetched translated r :
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state (sail_mip_before_callback s))) ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated =
    ST.register_lookup r (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4))) ->
  r <> sail_tlb_reg ->
  ST.register_beq r sail_nextpc_reg = false ->
  ST.register_beq r sail_minstret_increment_reg = false ->
  ST.register_beq r SailIrqUpdate.r_mip = false ->
  ST.register_lookup r translated = ST.register_lookup r s.
Proof.
  intros Hfetch Htranslate Htlb Hnext Hretire Hmip.
  rewrite Htranslate by exact Htlb. unfold put_sail_nextpc.
  rewrite register_lookup_set_other by exact Hnext.
  rewrite Hfetch by exact Htlb.
  rewrite sample_retirement_lookup_other by exact Hretire.
  now apply ScalarAccessUpdateMip.scalar_mip_update_lookup.
Qed.

Lemma scalar_board_ram_data_permissions ram_size s pa w (store : bool) :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let width := width_bytes_Z w in
  0 < ram_size <= 0x80000000 ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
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
  destruct (scalar_sail_board_ram_data_pma_check ram_size 0 s pa width store Hsize
    Hwidth Hvalid Hlo Hhi Htable) as [Hsource Hsail].
  split; [exact Hsource|]. split; [exact Hsail|].
  repeat split.
  - change (bv_unsigned pa + width < 18446744073709551616). lia.
  - change (34340864 < bv_unsigned pa). lia.
  - change (201326624 < bv_unsigned pa). lia.
Qed.
