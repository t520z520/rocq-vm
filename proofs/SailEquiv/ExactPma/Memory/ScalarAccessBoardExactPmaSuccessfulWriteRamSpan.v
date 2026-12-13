(** * Reflect RAM containment of a successful STORE address phase above the RAM base *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaStoreFragmentDenial
  ScalarAccessBoardExactPmaSuccessfulReadRamSpan.
From RocqVMProofs.SailEquiv Require RunnerSailReducedCoverage.

Import ListNotations.
Open Scope Z_scope.

(** A successful generated store address phase cannot have traversed an exact PMA
    denial. Above the RAM base, its selected PMA region supplies the full
    span bound, including for nonstandard fragment lengths. *)
Theorem scalar_exact_board_successful_data_write_ram_span
    ram_size cs s rom ram pa len eff final trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  (1 <= len <= 8)%nat ->
  0x80000000 <= bv_unsigned pa ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions ram_size ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.mem_write_ea (ST.Physaddr pa) (Z.of_nat len) (pmp_sail_priv eff)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (s, mem) (Values.Ok tt) final trace ->
  pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some pma_ram_attrs /\
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true.
Proof.
  intros board cfg mem Hsize Hlen Hbase Htable Hpmp Hlegal Hactual.
  assert (Hwidth : 0 < Z.of_nat len <= 8) by lia.
  destruct (pma_check_range cfg pa (Z.of_nat len) AccStore false false) as [attrs|] eqn:Hpma.
  - pose proof (scalar_exact_board_checked_pma_above_ram_base ram_size 0 pa (Z.of_nat len)
      AccStore false false attrs ltac:(lia) Hbase Hpma) as ->.
    destruct (RunnerSailReducedCoverage.runner_sail_main_memory_pma_bounds ram_size 0 pa
      (Z.of_nat len) AccStore false false pma_ram_attrs Hpma eq_refl) as (Hlo & Hhi).
    split; [reflexivity|]. unfold sail_physical_byte_range.
    apply bool_decide_true. now split.
  - destruct (sail_exact_board_store_fragment_pma_denied ram_size rom ram cs s eff pa (Z.of_nat len)
      Hsize Hwidth Htable Hpma Hpmp Hlegal) as (denied_trace & Hdenied).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hdenied) as (Hresult & _ & _).
    discriminate Hresult.
Qed.
