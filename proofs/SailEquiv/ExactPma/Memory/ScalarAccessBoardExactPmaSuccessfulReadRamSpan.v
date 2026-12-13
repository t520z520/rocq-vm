(** * Reflect RAM containment of a successful LOAD above the RAM base *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaLoadFragmentDenial.
From RocqVMProofs.SailEquiv Require RunnerSailReducedCoverage ScalarAccessVirtualPmaDenial.

Import ListNotations.
Open Scope Z_scope.

(** Every other PMA region ends below this concrete board's RAM base.
    Positive-width accesses starting at or above the base therefore select
    the RAM entry whenever the source PMA check succeeds. *)
Lemma scalar_exact_board_checked_pma_above_ram_base ram_size hid pa len access lrsc ptw attrs :
  0 < len ->
  0x80000000 <= bv_unsigned pa ->
  pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    pa len access lrsc ptw = Some attrs ->
  attrs = pma_ram_attrs.
Proof.
  intros Hlen Hlo Hchecked.
  destruct (RunnerSailReducedCoverage.runner_checked_pma_region _ _ _ _ _ _ _ Hchecked)
    as (region & Hin & <- & Hcontains).
  cbn [board_to_platform_cfg cfg_regions sail_rva20s64_board_config vb_sail_profile app In] in Hin.
  destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; [..|reflexivity].
  all: exfalso; unfold pma_region_contains in Hcontains;
    apply bool_decide_eq_true_1 in Hcontains as [_ Hupper];
    cbn [pma_base pma_size vb_rom_base vb_rom_size vb_clint_base vb_clint_size
      vb_plic_base vb_plic_size vb_uart_base vb_uart_size vb_blk_base vb_blk_size
      sail_rva20s64_board_config sail_sig_base sail_sig_size] in Hupper;
    rewrite Z_to_bv_unsigned in Hupper;
    lazymatch type of Hupper with
    | ?addr + ?width <= ?top =>
        let bound := eval vm_compute in top in change (addr + width <= bound) in Hupper
    end;
    lia.
Qed.

(** A successful generated data read cannot have traversed an exact PMA
    denial. Above the RAM base, its selected PMA region supplies the full
    span bound, including for nonstandard fragment lengths. *)
Theorem scalar_exact_board_successful_data_read_ram_span
    ram_size cs s rom ram pa len eff (payload : mword (8 * Z.of_nat len)) final trace :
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
    (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) (Z.of_nat len) false false false)
    (s, mem) (Values.Ok payload) final trace ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some pma_ram_attrs /\
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true.
Proof.
  intros board cfg mem Hsize Hlen Hbase Htable Hpmp Hlegal Hactual.
  assert (Hwidth : 0 < Z.of_nat len <= 8) by lia.
  destruct (pma_check_range cfg pa (Z.of_nat len) AccLoad false false) as [attrs|] eqn:Hpma.
  - pose proof (scalar_exact_board_checked_pma_above_ram_base ram_size 0 pa (Z.of_nat len)
      AccLoad false false attrs ltac:(lia) Hbase Hpma) as ->.
    destruct (RunnerSailReducedCoverage.runner_sail_main_memory_pma_bounds ram_size 0 pa
      (Z.of_nat len) AccLoad false false pma_ram_attrs Hpma eq_refl) as (Hlo & Hhi).
    split; [reflexivity|]. unfold sail_physical_byte_range.
    apply bool_decide_true. now split.
  - destruct (sail_exact_board_load_fragment_pma_denied ram_size rom ram cs s eff pa (Z.of_nat len)
      Hsize Hwidth Htable Hpma Hpmp Hlegal) as (tchecked & Hchecked).
    destruct (ScalarAccessVirtualPmaDenial.scalar_mem_read_fault_from_checked
      (sail_scalar_physical_effects board) (pmp_sail_priv eff) pa (Z.of_nat len)
      (s, mem) (s, mem) tchecked Hchecked) as (tread & Hdenied).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hdenied) as (Hresult & _ & _).
    discriminate Hresult.
Qed.
