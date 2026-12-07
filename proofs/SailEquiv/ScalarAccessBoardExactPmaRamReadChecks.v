(** * Successful generated RAM reads satisfy the source scalar checks *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan ScalarAccessSailPma
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange
  ScalarAccessPmpLoadRangeFault ScalarAccessReadRangeFaultSuccessTrace.

Open Scope Z_scope.

Theorem scalar_exact_board_successful_ram_read_checks
    ram_size cs priv tlb tlb' s rom ram va pa len walk
    (payload : mword (8 * Z.of_nat len)) final trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  (1 <= len <= 8)%nat ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) (Z.of_nat len) false false false)
    (s, mem) (Values.Ok payload) final trace ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = None.
Proof.
  intros board cfg eff mem Hsize Hlen Htable Hhtif Hpmp Hlegal Hrange Hsource Hactual.
  destruct (scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs))
    as [fault|] eqn:Hdenied; [|reflexivity].
  destruct (scalar_exact_board_ram_range_permissions ram_size s pa len false
    Hsize Hlen Hrange Htable) as (Hpma & _ & Hnowrap & Hclint & Hsig).
  assert (Hregions : Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)).
  { rewrite Htable. exact (proj1 (scalar_exact_board_pma_tables_agree ram_size Hsize)). }
  pose proof Hrange as Hbounds.
  unfold sail_physical_byte_range in Hbounds.
  apply bool_decide_eq_true_1 in Hbounds as [Hlo Hhi].
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936).
    change (bv_unsigned pa + Z.of_nat len <= 0x80000000 + ram_size) in Hhi. lia. }
  destruct (scalar_ram_read_first_denied_prefix_success cs eff nil pa len pma_ram_attrs fault
      (vb_ram_base board) (vb_ram_size board) ram Hlen eq_refl Hdenied Hlo Hhi Hnowrap)
    as (reads & prefix_len & Hchunks & _).
  destruct (scalar_load_pmp_range_fault_agrees board cfg translate_addr_direct
    cs priv tlb tlb' s rom ram va pa fault len pma_ram_attrs walk reads
    Hlen Hsource Hpma eq_refl Hdenied Hchunks Hregions Hpmp Hlegal Hvalid Hrange Hnowrap Hhtif Hclint Hsig)
    as (tread & _ & Halternative).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Halternative) as (Hresult & _ & _).
  discriminate Hresult.
Qed.
