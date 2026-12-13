(** * A generated SIG read stops at its first physical subrequest on a fault *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  MemComposition ScalarAccessExecuteStore ScalarAccessTranslatedRamRead ScalarAccessPmaRangeComposition
  ScalarAccessGeometry ScalarAccessSourceGeometry ScalarAccessPmpScan Sv39EquivPmpScan
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardExactPmaClintNarrowCheckedRead
  ScalarAccessBoardExactPmaClintSplitWindowPhysical ScalarAccessReadPmpFault
  ScalarAccessReadFirstMmioFault ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultMmio.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_sig_misaligned_load_first_fault_physical pa w cs eff sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let width := width_bytes_Z w in
  let chunk := scalar_uniform_width pa (width_bytes w) in
  let allow := pmp_check (csr_pmp cs) eff pa chunk AccLoad in
  range_contains sail_sig_base sail_sig_size pa w = true ->
  is_aligned pa w = false ->
  (allow = true -> scalar_sig_load_register_rejected pa chunk) ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros mem width chunk allow Hrange Halign Hreject Hhart Hregions Hpmp Hlegal.
  pose proof (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_sail_alignment
    pa w Halign) as Hsail_align.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [reflexivity | apply Z.le_refl]).
  assert (Hnative : (1 <= width_bytes w <= 8)%nat) by (destruct w; cbv [width_bytes]; lia).
  assert (Hwidth : 0 < width <= 8) by (unfold width, width_bytes_Z; lia).
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s false pa (width_bytes_Z w)
    Hsize Hregions Hwidth) as (tpma & Hsail).
  assert (Hpma : pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = Some pma_mmio_attrs).
  { exact (scalar_exact_board_sig_load_aperture_pma pa w Hrange). }
  unfold cfg, board in Hpma. cbv beta iota zeta in Hsail.
  rewrite Hpma, Hsail_align in Hsail.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail) as Hpma_physical.
  set (info := ST.Build_Phys_Mem_Access_Info ST.CanSplit 0).
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false) (s, mem) (Values.Ok info) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  assert (Hodd : scalar_aligned_odd_range pa (width_bytes w) = false).
  { destruct w; unfold scalar_aligned_odd_range; cbn [width_bytes]; now rewrite andb_false_r. }
  pose proof (sail_scalar_native_width_agrees pa (width_bytes w) Hnative Hodd) as Hsplit.
  cbv zeta in Hsplit. fold width chunk in Hsplit.
  pose proof (scalar_uniform_width_covers pa (width_bytes w)) as Hcover.
  cbv zeta in Hcover. fold chunk in Hcover.
  assert (Hcount : (0 < width_bytes w / width_bytes chunk)%nat).
  { clear - Hcover Hnative. nia. }
  assert (Hle : (width_bytes chunk <= width_bytes w)%nat).
  { clear - Hcover Hcount. nia. }
  destruct (width_bytes w / width_bytes chunk)%nat as [|more] eqn:Hmore; [lia|].
  assert (Hpmp_width : 0 <= width_bytes_Z chunk < bv_modulus 64).
  { unfold bv_modulus. destruct chunk; cbv [width_bytes_Z width_bytes]; lia. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa (width_bytes_Z chunk) eff AccLoad Hpmp Hlegal Hpmp_width) as (tpmp & Hpmp_run).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z chunk)
    (ST.Load ST.Data) (pmp_sail_priv eff)) (s, mem) (scalar_pmp_result AccLoad allow)
    (s, mem) tpmp) in Hpmp_run.
  pose proof (ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero pa) as Hzero.
  destruct allow.
  - assert (Hrequest : range_contains sail_sig_base sail_sig_size pa chunk = true).
    { unfold range_contains in Hrange |- *. apply bool_decide_eq_true in Hrange.
      apply bool_decide_true. destruct Hrange as [Hbase Hend]. split; [exact Hbase|].
      unfold width_bytes_Z in *. apply Nat2Z.inj_le in Hle. clear - Hle Hend. lia. }
    destruct (scalar_exact_board_translated_aligned_sig_load_rejected_mmio pa chunk sys s
      Hrequest (Hreject eq_refl) Hhart) as (tmmio & tread & Hmmio & Hread).
    destruct (sail_checked_scalar_read_first_mmio_fault handle
      ltac:(intros T e [regs physical]; reflexivity) width (Z.of_nat (Datatypes.S more))
      (width_bytes_Z chunk) (pmp_sail_priv eff) ST.PBMT_PMA pa (s, mem)
      info (tpma ++ []) tpmp tmmio tread
      ltac:(lia) Hpriority Hsplit ltac:(rewrite Hzero; exact Hpmp_run)
      ltac:(rewrite Hzero; exact Hmmio) ltac:(rewrite Hzero; exact Hread)) as (trace & Hchecked).
    exists trace. now apply sail_mem_read_clint_from_checked_fault.
  - destruct (sail_checked_scalar_ram_read_first_pmp_fault handle
      ltac:(intros T e [regs physical]; reflexivity) width more (width_bytes_Z chunk)
      (pmp_sail_priv eff) ST.PBMT_PMA pa (s, mem) info (tpma ++ []) 0
      (ST.E_Load_Access_Fault tt) tpmp (fun _ => Z_to_bv (Z.to_N (8 * width_bytes_Z chunk)) 0)
      ltac:(lia) Hpriority Hsplit ltac:(rewrite Z.mul_0_l, Hzero; exact Hpmp_run)
      ltac:(intros i Hi; clear - Hi; lia)) as (trace & Hchecked).
    cbn beta zeta in Hchecked. rewrite Z.mul_0_l, Hzero in Hchecked.
    exists trace. now apply sail_mem_read_clint_from_checked_fault.
Qed.
