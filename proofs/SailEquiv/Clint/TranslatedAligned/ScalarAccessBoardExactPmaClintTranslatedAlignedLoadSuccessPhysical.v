(** * Generated physical success for accepted aligned CLINT reads *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv MemComposition
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessPmaRangeComposition ScalarAccessGeometry ScalarAccessExecuteStore
  ScalarAccessPmpScan Sv39EquivPmpScan ScalarAccessTranslatedRamRead
  ScalarAccessClintObservation ScalarAccessClintCompareObservation ClintEquiv_Profile
  ScalarAccessBoardMsipWideLoadRoute ScalarAccessBoardClintCheckedRead
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardClintWordCheckedRead
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowWindowPhysical
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintAlignedLoadRegister
  ScalarAccessBoardExactPmaTimerLoad ScalarAccessBoardExactPmaCompressedClintWideLoadData.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma scalar_clint_aligned_read_checks pa w cs eff sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let width := width_bytes_Z w in
  let priv := pmp_sail_priv eff in
  scalar_clint_window pa width ->
  Z.rem (bv_unsigned pa) width = 0 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  Sail.is_aligned_paddr (ST.Physaddr pa) width = true /\
  Sail.split_misaligned (ST.Physaddr pa) width 0 ST.CannotSplit = ST.returnM (1, width) /\
  exists tpma tpmp tmmio,
    sail_run handle
      (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv (ST.Physaddr pa) width false)
      (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) tpma /\
    sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width (ST.Load ST.Data) priv)
      (s, mem) None (s, mem) tpmp /\
    sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) width)
      (s, mem) true (s, mem) tmmio.
Proof.
  intros mem width priv Hrange Hrem Hhart Hregions Hpmp Hlegal Hallow.
  destruct (ScalarAccessBoardExactPmaClintNarrowWindowPhysical.scalar_clint_narrow_window_mmio_flag
    false pa w s mem Hrange Hhart) as (tmmio & Hmmio).
  assert (Hsize : 0 < width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) width = true).
  { unfold Sail.is_aligned_paddr. rewrite ScalarAccessGeometry.scalar_uint64, Hrem. reflexivity. }
  assert (Hpma : pma_check_range cfg pa width AccLoad false false = Some pma_mmio_attrs).
  { apply scalar_clint_window_pma; [lia|exact Hrange|now left]. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s false pa width
    ltac:(lia) Hregions Hsize) as (tpma & Hsail_pma).
  change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa width AccLoad false false = Some pma_mmio_attrs) in Hpma.
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Halign in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv (ST.Physaddr pa) width false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa width eff AccLoad Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (tpmp & Hpmp_run).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width (ST.Load ST.Data) priv)
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff pa w AccLoad))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hallow in Hpmp_run.
  split; [exact Halign|]. split; [now apply sail_split_misaligned_aligned|].
  exists (tpma ++ []), tpmp, tmmio. exact (conj Hpriority (conj Hpmp_run Hmmio)).
Qed.

Local Lemma scalar_clint_native_w8_mmio_read target sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let pa := scalar_board_clint_w8_load_address target in
  let data := scalar_board_clint_w8_load_value target (sys_clint sys) in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  exists trace, sail_run handle
    (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr pa) 8)
    (s, mem) (Values.Ok data) (s, mem) trace.
Proof.
  intros mem pa data Hhart Hclint.
  destruct target as [[|]|].
  - destruct (sail_clint_mtime_w8_board_observation (sys_clint sys) s Hhart Hclint)
      as (trace & Hread & _).
    exists trace. exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ Hread).
  - destruct (sail_clint_mtimecmp0_w8_board_observation (sys_clint sys) s Hhart Hclint)
      as (trace & Hread & _).
    exists trace. exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ Hread).
  - destruct (scalar_sail_board_clint_msip0_w8_read 0x80000000 sys s Hhart Hclint)
      as (trace & Hread & _).
    exists trace. exact Hread.
Qed.

Theorem scalar_exact_board_clint_aligned_physical_load_success pa w cs eff sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let width := width_bytes_Z w in
  scalar_clint_window pa width ->
  Z.rem (bv_unsigned pa) width = 0 ->
  ~ scalar_clint_native_register_rejected pa w ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  exists payload trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false false false)
      (s, mem) (Values.Ok payload) (s, mem) trace /\
    sail_clint_transaction 0x02000000 0xC0000 (BusLoad pa w RData) (sys_clint sys) =
      (BusOk (bv_zero_extend 64 payload), sys_clint sys).
Proof.
  intros mem width Hwindow Hrem Haccepted Hhart Hclint Hregions Hpmp Hlegal Hallow.
  pose proof (scalar_clint_native_load_target_of_decoder pa w Hwindow Haccepted) as Htarget.
  destruct (scalar_clint_aligned_read_checks pa w cs eff sys s Hwindow Hrem Hhart Hregions
    Hpmp Hlegal Hallow) as (Halign & Hsplit & tpma & tpmp & tmmio & Hpma & Hpmp_run & Hmmio).
  destruct w; cbn [scalar_clint_native_load_target] in Htarget; try contradiction.
  - destruct Htarget as (target & ->).
    destruct (scalar_sail_board_clint_word_read 0x80000000 sys s target Hhart Hclint)
      as (tread & Hread & _).
    destruct (sail_checked_mem_read_clint_w4_success handle ltac:(intros T e [regs physical]; reflexivity)
      (scalar_clint_word_address target) (pmp_sail_priv eff) ST.PBMT_PMA (s, mem)
      (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) (scalar_clint_word_value target (sys_clint sys))
      tpma tpmp tmmio tread Halign Hpma Hsplit Hpmp_run Hmmio Hread) as (trace & Hchecked).
    destruct (sail_clint_w4_load_agrees reject_effects (sys_clint sys) s target Hhart Hclint)
      as (_ & _ & Htransaction).
    exists (scalar_clint_word_value target (sys_clint sys)), trace. split.
    + now apply sail_mem_read_from_checked_scalar.
    + exact Htransaction.
  - destruct Htarget as (target & ->).
    destruct (scalar_clint_native_w8_mmio_read target sys s Hhart Hclint) as (tread & Hread).
    destruct (sail_checked_mem_read_clint_w8_success handle ltac:(intros T e [regs physical]; reflexivity)
      (scalar_board_clint_w8_load_address target) (pmp_sail_priv eff) ST.PBMT_PMA (s, mem)
      (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) (scalar_board_clint_w8_load_value target (sys_clint sys))
      tpma tpmp tmmio tread Halign Hpma Hsplit Hpmp_run Hmmio Hread) as (trace & Hchecked).
    exists (scalar_board_clint_w8_load_value target (sys_clint sys)), trace. split.
    + now apply sail_mem_read_from_checked_scalar.
    + rewrite bv_zero_extend_idemp. destruct target as [[|]|]; reflexivity.
Qed.
