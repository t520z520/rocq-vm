(** * Slot 16 event safety for a halfword fetch on the exact board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailBareTranslate SailCheckedRamRead SailPhysicalBus SailScalarPhysicalBus
  SailScalarPhysicalBusEmbed SailRunDeterminism RamReadAdapter RamChunks MemComposition
  HartStateEquiv PmpEquiv BareFetch PCBridge ClockBridge
  ScalarAccessBoardExactPma ScalarAccessBoardSourceFetchTotal
  ScalarAccessPmaRangeComposition ScalarFetchPma
  ScalarAccessExactBoardFetchSlot16Trace ScalarAccessSplitFetchSlot16Trace
  ScalarAccessBoardSplitFetch ScalarAccessGeometry JumpAlignment
  RvcFetchPhysical2 SailPlainRamRead SailByteAssembly
  ScalarAccessPmpSlot16Trace ScalarAccessPmpCheckSlot16Trace
  ScalarAccessPmpScan Sv39EquivPmpScan.

Import ListNotations.
Open Scope Z_scope.

Local Ltac scalar_fetch_reject_extra :=
  intros T e st; destruct st as [registers memory]; reflexivity.

Local Ltac scalar_fetch_one_reg :=
  eapply run_lift_then_catch;
    [scalar_fetch_reject_extra | econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Theorem sail_scalar_fetch_bytes2_from_safe_read bcfg mem start addr s0 s1 s2
    pa pbmt (word : word16) tx tm :
  let handle := sail_scalar_physical_effects bcfg in
  let priv := ST.register_lookup sail_priv_reg s0 in
  sail_run handle (Sail.translateAddr (ST.Virtaddr addr) (ST.InstructionFetch tt) priv)
    (s0, mem) (Values.Ok (pa, pbmt, tt)) (s1, mem) tx ->
  sail_run handle (Sail.mem_read (ST.InstructionFetch tt) pbmt priv pa 2 false false false)
    (s1, mem) (Values.Ok word) (s2, mem) tm ->
  Forall scalar_pmp_slot16_event_safe tx ->
  Forall scalar_pmp_slot16_event_safe tm ->
  exists tr, sail_run handle (Sail.fetch_bytes start addr 2)
    (s0, mem) (ST.FetchBytes_Success (width := 2) word) (s2, mem) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros handle priv Htranslate Hread Hsafe_tx Hsafe_tm.
  assert (Heff : sail_run handle
    (Sail.effectivePrivilege SailBareTranslate.sail_fetch_access
      (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s0) priv)
    (s0, mem) priv (s0, mem) []).
  { rewrite SailBareTranslate.effectivePrivilege_ifetch. constructor. }
  eexists. split.
  - unfold Sail.fetch_bytes. cbn [Sail.ext_fetch_check_pc].
    rewrite mr_seq_return.
    scalar_fetch_one_reg. scalar_fetch_one_reg.
    eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Heff |].
    cbn beta iota zeta.
    eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Htranslate |].
    cbn beta iota zeta. rewrite mr_bind_return.
    cbn beta iota zeta.
    eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hread |].
    cbn beta iota zeta. rewrite autocast_refl. constructor.
  - repeat first [apply Forall_app; split | assumption | constructor].
Qed.

Theorem sail_scalar_mem_read2_ifetch_from_safe_checks bcfg s rom ram pa pbmt priv info
    t_pma t_pmp t_mmio :
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let a := ST.Physaddr pa in
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) pa W2 = true ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.InstructionFetch tt) pbmt priv a 2 false)
    (s, mem) (Values.Ok info) (s, mem) t_pma ->
  Sail.split_misaligned a 2 (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 2) ->
  sail_run handle (Sail.pmpCheck a 2 (ST.InstructionFetch tt) priv)
    (s, mem) None (s, mem) t_pmp ->
  sail_run handle (Sail.within_mmio_readable a 2) (s, mem) false (s, mem) t_mmio ->
  Forall scalar_pmp_slot16_event_safe t_pma ->
  Forall scalar_pmp_slot16_event_safe t_pmp ->
  Forall scalar_pmp_slot16_event_safe t_mmio ->
  exists tr, sail_run handle (Sail.mem_read (ST.InstructionFetch tt) pbmt priv a 2 false false false)
    (s, mem) (Values.Ok (ram_half ram pa)) (s, mem) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros mem handle a Hrange Hpma Hsplit Hpmp Hmmio Hsafe_pma Hsafe_pmp Hsafe_mmio.
  pose proof (sail_read_plain_ram_exact (vb_ram_base bcfg) (vb_ram_size bcfg)
    PlainFetch pa W2 s ram Hrange) as Hread.
  pose proof (ram_read_run_embeds_into_scalar_board bcfg rom _ _ _ _ _ _ Hread) as Hread_board.
  assert (Hchecked : exists tr, sail_run handle
    (Sail.checked_mem_read (ST.InstructionFetch tt) pbmt priv a 2 false false false false)
    (s, mem) (Values.Ok (sail_plain_ram_payload ram pa W2, tt)) (s, mem) tr /\ Forall scalar_pmp_slot16_event_safe tr).
  { unfold a in *. eexists. split.
    - unfold Sail.checked_mem_read.
      eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hpma |].
      cbn beta iota zeta. rewrite mr_bind_return.
      rewrite Hsplit, mr_lift_return, mr_bind_return.
      cbn beta iota zeta. cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
      rewrite mr_lift_return, mr_bind_return.
      cbn beta iota zeta.
      cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
      rewrite SailCheckedRamRead.assert_true_returns, mr_lift_return, mr_bind_return.
      cbn [Sail.bits_of_physaddr].
      change (0 * 2) with 0. rewrite !SailCheckedRamRead.add_addr_zero.
      eapply run_lift_then_catch3; [scalar_fetch_reject_extra | exact Hpmp |].
      cbn beta iota zeta. rewrite mr_seq_return.
      eapply run_lift_then_catch3; [scalar_fetch_reject_extra | exact Hmmio |].
      cbn beta iota zeta.
      eapply SailCheckedRamRead.run_lift_then_catch4; [scalar_fetch_reject_extra | exact Hread_board |].
      cbn beta iota zeta.
      try rewrite !autocast_refl.
      rewrite !mr_bind_return. cbn beta iota zeta.
      rewrite (RvcFetchPhysical2.sail_update_full_width_2 W2). constructor.
    - repeat first [apply Forall_app; split | assumption | constructor]. }
  destruct Hchecked as (tr & Hchecked & Hsafe_checked).
  rewrite sail_plain_ram_payload_half in Hchecked.
  eexists. split.
  - unfold Sail.mem_read, Sail.mem_read_priv_meta.
    eapply sail_run_bind.
    + eapply sail_run_bind; [exact Hchecked |].
      cbn [Sail.MemoryOpResult_drop_meta]. constructor.
    + constructor.
  - repeat first [apply Forall_app; split | assumption | constructor].
Qed.


Local Lemma sail_fetch_half_pma_check_slot16_safe base size s ram priv (pa : mword 64)
    (width0 : Z) r :
  Z.rem (@bv_unsigned 64%N pa) width0 = 0 ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) width0 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.check_pma_with_pmp_priority (ST.InstructionFetch tt) ST.PBMT_PMA priv
        (ST.Physaddr pa) width0 false)
      (s, ram)
      (Values.Ok {| ST.Phys_Mem_Access_Info_splittable := ST.CannotSplit;
                    ST.Phys_Mem_Access_Info_granule_size_exp := 0 |})
      (s, ram) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros Hrem Hmatch Hexec.
  unfold Sail.check_pma_with_pmp_priority, Sail.pmaCheck.
  eexists. split; [|shelve].
  eapply sail_run_bind.
  - eapply run_lift_then_catch; [intros; reflexivity |
      econstructor; [reflexivity | constructor] |].
    rewrite Hmatch. destruct r as [r_base r_size r_attr r_valid].
    cbn beta iota zeta. cbn [ST.PMA_Region_attributes] in Hexec.
    rewrite mr_bind_return. cbn [Sail.override_PMA].
    rewrite Hexec. cbn [ST.not].
    unfold Sail.mag_pma_check.
    change (Sail.is_mag_applicable_access (ST.InstructionFetch tt) width0)
      with (ST.returnM false).
    change (ST.Defs.bind (ST.returnM false)) with
      (fun k : bool -> ST.M (Values.result (ST.Splittability * Z)
        ST.misaligned_exception) => k false).
    cbn beta.
    unfold Sail.is_aligned_paddr.
    change (if 64 =? 32 then 34 else 64) with 64 in *.
    rewrite RvcFetchPhysical2.uint_bv_unsigned64_2, Hrem. cbn [Z.eqb orb].
    rewrite mr_lift_return, mr_bind_return. constructor.
  - cbn beta iota. constructor.
  Unshelve. repeat constructor.
Qed.

Local Lemma sail_fetch_half_mmio_check_slot16_safe base size s ram (pa : mword 64) width0 :
  0 <= width0 <= 8 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < @bv_unsigned 64%N pa + width0 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < @bv_unsigned 64%N pa + width0 ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.within_mmio_readable (ST.Physaddr pa) width0)
      (s, ram) false (s, ram) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros Hw Hhtif Hclint Hsig.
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
                           (Operators_mwords.uint pa + Sail.__id width0 <=?
                            Operators_mwords.uint Sail.plat_clint_base + Operators_mwords.uint Sail.plat_clint_size)) = false).
  { destruct (Operators_mwords.uint (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s) >=? 4095); [reflexivity|].
    change (if 64 =? 32 then 34 else 64) with 64.
    rewrite !SailCheckedRamRead.uint_bv_unsigned64. unfold Sail.__id.
    change (if 64 =? 32 then 34 else 64) with 64 in *.
    change (MachineWord.MachineWord.Z_idx 64) with 64%N in *.
    apply andb_false_intro2; apply Z.leb_gt; lia. }
  assert (Hsig_b : ((Operators_mwords.uint Sail.plat_sig_base <=? Operators_mwords.uint pa) &&
                    (Operators_mwords.uint pa + Sail.__id width0 <=?
                     Operators_mwords.uint Sail.plat_sig_base + Operators_mwords.uint Sail.plat_sig_size)) = false).
  { change (if 64 =? 32 then 34 else 64) with 64 in *.
    rewrite !SailCheckedRamRead.uint_bv_unsigned64. unfold Sail.__id.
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

Local Lemma scalar_exact_board_ram_read2_slot16_safe ram_size cs s rom ram pa priv :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pa) 2 = 0 ->
  range_contains base size pa W2 = true ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists trace,
    sail_run (sail_scalar_physical_effects board)
      (Sail.mem_read (ST.InstructionFetch tt) ST.PBMT_PMA (pmp_sail_priv priv)
        (ST.Physaddr pa) 2 false false false)
      (s, mem) (Values.Ok (ram_half ram pa)) (s, mem) trace /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board cfg base size mem Hsize Hrel Hlegal Halign_pa Hrange Hpmp Htable Hhtif.
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 2 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  pose proof (proj1 (proj2 (scalar_exact_board_pma_tables_agree ram_size Hsize))) as Hregions.
  cbn beta zeta in Hregions.
  assert (Hsource_pma : pma_check_access cfg pa W2 AccFetch false false <> None).
  { exact (proj2 (scalar_sail_board_fetch_pma_allows_iff_range ram_size 0 pa W2 Hsize) Hrange). }
  destruct (sail_scalar_fetch_pma_exec cfg _ pa 2 Hregions ltac:(lia)
    ltac:(change (bv_unsigned pa + 2 < 18446744073709551616); lia) Hsource_pma)
    as (region & Hregion & Hexec).
  rewrite <- Htable in Hregion.
  assert (Hclint : bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned pa + 2) by (change (34340864 < bv_unsigned pa + 2); lia).
  assert (Hsig : bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned pa + 2) by (change (201326624 < bv_unsigned pa + 2); lia).
  destruct (sail_fetch_half_pma_check_slot16_safe base size s ram (pmp_sail_priv priv)
    pa 2 region Halign_pa Hregion Hexec) as (tpma & Hpma & Hsafe_pma).
  destruct (sail_fetch_half_mmio_check_slot16_safe base size s ram pa 2 ltac:(lia) Hhtif Hclint Hsig)
    as (tmmio & Hmmio & Hsafe_mmio).
  pose proof (ram_read_run_embeds_into_scalar_board board rom _ _ _ _ _ _ Hpma) as Hpma_board.
  pose proof (ram_read_run_embeds_into_scalar_board board rom _ _ _ _ _ _ Hmmio) as Hmmio_board.
  assert (Hbytes : 0 <= 2 < bv_modulus 64)
    by (change (0 <= 2 < 18446744073709551616); lia).
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa 2 priv AccFetch
    Hrel Hlegal Hbytes) as (tpmp & Hpmp_run).
  pose proof (sail_scalar_pmp_check_slot16_safe_trace board rom cs s ram pa 2 priv AccFetch
      _ _ _ Hrel Hlegal Hbytes Hpmp_run) as Hsafe_pmp.
  change (sail_run (sail_scalar_physical_effects board)
    (Sail.pmpCheck (ST.Physaddr pa) 2 (ST.InstructionFetch tt) (pmp_sail_priv priv))
    (s, mem) (scalar_pmp_result AccFetch (pmp_check (csr_pmp cs) priv pa W2 AccFetch))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hpmp in Hpmp_run.
  eapply sail_scalar_mem_read2_ifetch_from_safe_checks with
    (info := {| ST.Phys_Mem_Access_Info_splittable := ST.CannotSplit;
                ST.Phys_Mem_Access_Info_granule_size_exp := 0 |})
    (t_pma := tpma) (t_pmp := tpmp) (t_mmio := tmmio).
  - exact Hrange.
  - exact Hpma_board.
  - exact (sail_split_misaligned_aligned pa W2 0 ST.CannotSplit Halign_pa).
  - exact Hpmp_run.
  - exact Hmmio_board.
  - exact Hsafe_pma.
  - exact Hsafe_pmp.
  - exact Hsafe_mmio.
Qed.

Theorem sail_scalar_exact_board_half_machine_fetch_slot16_safe_run
    ram_size cs s rom ram start va :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  Z.rem (bv_unsigned va) 2 = 0 ->
  range_contains (vb_ram_base board) (vb_ram_size board) va W2 = true ->
  pmp_check (csr_pmp cs) PrivM va W2 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists tr, sail_run (sail_scalar_physical_effects board) (Sail.fetch_bytes start va 2)
    (s, mem) (ST.FetchBytes_Success (width := 2) (ram_half ram va)) (s, mem) tr /\
    Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros board mem Hsize Hrel Hlegal Hpriv Halign Hrange Hpmp Htable Hhtif.
  destruct (ScalarAccessExactBoardFetchSlot16Trace.sail_scalar_translate_machine_fetch_slot16_safe
    board s mem va) as (tx & Htx & Hsafe_tx).
  destruct (scalar_exact_board_ram_read2_slot16_safe ram_size cs s rom ram va PrivM
    Hsize Hrel Hlegal Halign Hrange Hpmp Htable Hhtif) as (tm & Htm & Hsafe_tm).
  eapply sail_scalar_fetch_bytes2_from_safe_read with
    (s1 := s) (pa := ST.Physaddr va) (pbmt := ST.PBMT_PMA).
  - rewrite Hpriv. exact Htx.
  - rewrite Hpriv. exact Htm.
  - exact Hsafe_tx.
  - exact Hsafe_tm.
Qed.

Theorem sail_scalar_exact_board_split_machine_fetch_slot16_safe_trace_and_frame
    ram_size cs s rom ram result final trace :
  let board := sail_rva20s64_board_config ram_size in
  let pc := PCBridge.sail_pc s in
  let high := bv_add_Z pc 2 in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 (ram_half ram pc) = Z_to_bv 2 3 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W2 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) high W2 = true ->
  pmp_check (csr_pmp cs) PrivM pc W2 AccFetch = true ->
  pmp_check (csr_pmp cs) PrivM high W2 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt) (s, mem) result final trace ->
  final = (s, mem) /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board pc high mem Hsize Hrel Hlegal Hpriv Hrem Hc Hbase
    Hrange1 Hrange2 Hpmp1 Hpmp2 Htable Hhtif Hrun.
  destruct (RvcFetchPhysical2.mod4_two_low_bits pc Hrem) as (Halign1 & _).
  destruct (ScalarAccessBoardSplitFetch.scalar_split_fetch_half_alignment pc Hrem)
    as (_ & _ & Halign2).
  apply bool_decide_eq_true_1 in Halign2.
  change (bv_unsigned high mod 2 = 0) in Halign2.
  assert (Hrem2 : Z.rem (bv_unsigned high) 2 = 0).
  { rewrite Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 high); lia).
    exact Halign2. }
  destruct (sail_scalar_exact_board_half_machine_fetch_slot16_safe_run ram_size cs s rom ram pc pc
    Hsize Hrel Hlegal Hpriv Halign1 Hrange1 Hpmp1 Htable Hhtif)
    as (tlo & Hlo & Hsafe_lo).
  destruct (sail_scalar_exact_board_half_machine_fetch_slot16_safe_run ram_size cs s rom ram pc high
    Hsize Hrel Hlegal Hpriv Hrem2 Hrange2 Hpmp2 Htable Hhtif)
    as (thi & Hhi & Hsafe_hi).
  unfold high in Hhi. rewrite <- sail_scalar_address_offset in Hhi.
  destruct (sail_scalar_fetch_halfword_base_from_safe_halves board mem s s s (ram_half ram pc)
    (ST.FetchBytes_Success (width := 2) (ram_half ram high)) tlo thi
    Hrem Hc Hbase eq_refl Hlo Hhi Hsafe_lo Hsafe_hi) as (expected & Hexpected & Hsafe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexpected) as (_ & Hstate & ->).
  exact (conj Hstate Hsafe).
Qed.

Corollary sail_scalar_exact_board_split_machine_fetch_slot16_safe_trace
    ram_size cs s rom ram result final trace :
  let board := sail_rva20s64_board_config ram_size in
  let pc := PCBridge.sail_pc s in
  let high := bv_add_Z pc 2 in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 (ram_half ram pc) = Z_to_bv 2 3 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W2 = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) high W2 = true ->
  pmp_check (csr_pmp cs) PrivM pc W2 AccFetch = true ->
  pmp_check (csr_pmp cs) PrivM high W2 AccFetch = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt) (s, mem) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros board pc high mem Hsize Hrel Hlegal Hpriv Hrem Hc Hbase
    Hrange1 Hrange2 Hpmp1 Hpmp2 Htable Hhtif Hrun.
  exact (proj2 (sail_scalar_exact_board_split_machine_fetch_slot16_safe_trace_and_frame
    ram_size cs s rom ram result final trace Hsize Hrel Hlegal Hpriv Hrem Hc Hbase
    Hrange1 Hrange2 Hpmp1 Hpmp2 Htable Hhtif Hrun)).
Qed.
