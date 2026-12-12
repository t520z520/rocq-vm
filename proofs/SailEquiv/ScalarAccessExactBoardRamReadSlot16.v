(** * Slot 16 event safety for a word-aligned instruction read from exact-board RAM *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailCheckedRamRead SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  RamReadAdapter RamChunks BareFetch HartStateEquiv PmpEquiv ScalarAccessBoardExactPma ScalarFetchPma
  ScalarAccessFetchSlot16Trace ScalarAccessPmpSlot16Trace
  ScalarAccessPmpCheckSlot16Trace ScalarAccessPmpScan Sv39EquivPmpScan.
Local Existing Instance ST.Decidable_eq_Privilege.
Local Existing Instance ST.Decidable_eq_SATPMode.
Import ListNotations.
Open Scope Z_scope.

Local Lemma sail_fetch_mmio_check_slot16_safe base size s ram (pa : mword 64) :
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < @bv_unsigned 64%N pa + 4 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < @bv_unsigned 64%N pa + 4 ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.within_mmio_readable (ST.Physaddr pa) 4)
      (s, ram) false (s, ram) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros Hhtif Hclint Hsig.
  unfold Sail.within_mmio_readable.
  change (Sail.get_config_rvfi tt) with false.
  unfold Sail.within_clint, Sail.within_sig, Sail.within_htif_readable,
    Sail.within_htif_writable, ST.Defs.or_boolM, ST.Defs.and_boolM.
  change (ST.not Sail.plat_have_clint) with false.
  change (ST.not Sail.plat_have_sig) with false.
  cbn beta iota.
  assert (Hclint_b : (if Operators_mwords.uint (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s) >=? 4095
                      then false
                      else (Operators_mwords.uint Sail.plat_clint_base <=? Operators_mwords.uint pa) &&
                           (Operators_mwords.uint pa + Sail.__id 4 <=?
                            Operators_mwords.uint Sail.plat_clint_base + Operators_mwords.uint Sail.plat_clint_size)) = false).
  { destruct (Operators_mwords.uint (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s) >=? 4095); [reflexivity|].
    change (if 64 =? 32 then 34 else 64) with 64.
    rewrite !SailCheckedRamRead.uint_bv_unsigned64. change (Sail.__id 4) with 4.
    change (if 64 =? 32 then 34 else 64) with 64 in *.
    change (MachineWord.MachineWord.Z_idx 64) with 64%N in *.
    apply andb_false_intro2; apply Z.leb_gt; lia. }
  assert (Hsig_b : ((Operators_mwords.uint Sail.plat_sig_base <=? Operators_mwords.uint pa) &&
                    (Operators_mwords.uint pa + Sail.__id 4 <=?
                     Operators_mwords.uint Sail.plat_sig_base + Operators_mwords.uint Sail.plat_sig_size)) = false).
  { change (if 64 =? 32 then 34 else 64) with 64 in *.
    rewrite !SailCheckedRamRead.uint_bv_unsigned64. change (Sail.__id 4) with 4.
    change (MachineWord.MachineWord.Z_idx 64) with 64%N in *.
    apply andb_false_intro2; apply Z.leb_gt; lia. }
  eexists. split; [|shelve].
  eapply sail_run_bind.
  { econstructor; [reflexivity |]. rewrite Hclint_b. constructor. }
  cbn beta iota.
  eapply sail_run_bind.
  { rewrite Hsig_b. constructor. }
  cbn beta iota.
  eapply sail_run_bind.
  { econstructor; [reflexivity |]. rewrite Hhtif. constructor. }
  cbn beta iota. constructor.
  Unshelve. repeat constructor.
Qed.

Local Lemma sail_fetch_pma_check_slot16_safe base size s ram priv (pa : mword 64) r :
  Z.rem (@bv_unsigned 64%N pa) 4 = 0 ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) 4 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.check_pma_with_pmp_priority (ST.InstructionFetch tt) ST.PBMT_PMA priv (ST.Physaddr pa) 4 false)
      (s, ram)
      (Values.Ok {| ST.Phys_Mem_Access_Info_splittable := ST.CannotSplit;
                    ST.Phys_Mem_Access_Info_granule_size_exp := 0 |})
      (s, ram) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros Hrem Hmatch Hexec.
  unfold Sail.check_pma_with_pmp_priority, Sail.pmaCheck.
  eexists. split; [|shelve].
  eapply sail_run_bind.
  - eapply run_lift_then_catch; [intros; reflexivity | econstructor; [reflexivity | constructor] |].
    rewrite Hmatch. destruct r as [r_base r_size r_attr r_valid].
    cbn beta iota zeta. cbn [ST.PMA_Region_attributes] in Hexec.
    rewrite mr_bind_return. cbn [Sail.override_PMA].
    rewrite Hexec. cbn [ST.not].
    unfold Sail.mag_pma_check.
    change (Sail.is_mag_applicable_access (ST.InstructionFetch tt) 4) with (ST.returnM false).
    change (ST.Defs.bind (ST.returnM false)) with
      (fun k : bool -> ST.M (Values.result (ST.Splittability * Z) ST.misaligned_exception) => k false).
    cbn beta.
    unfold Sail.is_aligned_paddr.
    change (if 64 =? 32 then 34 else 64) with 64 in *.
    rewrite SailCheckedRamRead.uint_bv_unsigned64, Hrem. cbn [Z.eqb orb].
    rewrite mr_lift_return, mr_bind_return. constructor.
  - cbn beta iota. constructor.
  Unshelve. repeat constructor.
Qed.


Lemma scalar_exact_board_ram_read4_slot16_safe_with_pma ram_size cs s rom ram pa priv :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pa) 4 = 0 ->
  range_contains base size pa W4 = true ->
  pma_check_access cfg pa W4 AccFetch false false <> None ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists trace,
    sail_run (sail_scalar_physical_effects board)
      (Sail.mem_read (ST.InstructionFetch tt) ST.PBMT_PMA (pmp_sail_priv priv)
        (ST.Physaddr pa) 4 false false false)
      (s, mem) (Values.Ok (ram_word32 ram pa)) (s, mem) trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board cfg base size mem Hsize Hrel Hlegal Halign_pa Hrange Hsource Hpmp Htable Hhtif.
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  pose proof (proj1 (proj2 (scalar_exact_board_pma_tables_agree ram_size Hsize))) as Hregions.
  cbn beta zeta in Hregions.
  destruct (sail_scalar_fetch4_pma_exec cfg _ pa Hregions Hvalid Hsource)
    as (region & Hregion & Hexec).
  rewrite <- Htable in Hregion.
  assert (Hclint : bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned pa + 4) by (change (34340864 < bv_unsigned pa + 4); lia).
  assert (Hsig : bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned pa + 4) by (change (201326624 < bv_unsigned pa + 4); lia).
  destruct (sail_fetch_pma_check_slot16_safe base size s ram (pmp_sail_priv priv)
    pa region Halign_pa Hregion Hexec) as (tpma & Hpma & Hsafe_pma).
  destruct (sail_fetch_mmio_check_slot16_safe base size s ram pa Hhtif Hclint Hsig)
    as (tmmio & Hmmio & Hsafe_mmio).
  pose proof (ram_read_run_embeds_into_scalar_board board rom _ _ _ _ _ _ Hpma) as Hpma_board.
  pose proof (ram_read_run_embeds_into_scalar_board board rom _ _ _ _ _ _ Hmmio) as Hmmio_board.
  assert (Hbytes : 0 <= 4 < bv_modulus 64)
    by (change (0 <= 4 < 18446744073709551616); lia).
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa 4 priv AccFetch
    Hrel Hlegal Hbytes) as (tpmp & Hpmp_run).
  pose proof (sail_scalar_pmp_check_slot16_safe_trace board rom cs s ram pa 4 priv AccFetch
      _ _ _ Hrel Hlegal Hbytes Hpmp_run) as Hsafe_pmp.
  change (sail_run (sail_scalar_physical_effects board)
    (Sail.pmpCheck (ST.Physaddr pa) 4 (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (scalar_pmp_result AccFetch (pmp_check (csr_pmp cs) priv pa W4 AccFetch))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hpmp in Hpmp_run.
  eapply sail_scalar_mem_read4_ifetch_from_safe_checks with
    (info := {| ST.Phys_Mem_Access_Info_splittable := ST.CannotSplit;
                ST.Phys_Mem_Access_Info_granule_size_exp := 0 |})
    (t_pma := tpma) (t_pmp := tpmp) (t_mmio := tmmio).
  - exact Hrange.
  - exact Hpma_board.
  - now apply sail_split_misaligned_aligned4.
  - exact Hpmp_run.
  - exact Hmmio_board.
  - exact Hsafe_pma.
  - exact Hsafe_pmp.
  - exact Hsafe_mmio.
Qed.
