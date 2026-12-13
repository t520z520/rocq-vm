(** * Checked two-byte instruction fetch effects on the scalar board *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  PCBridge ClockBridge RamChunks PmpEquiv BareFetch FetchWordAgreement Bitfield
  SailFetchControl SailPlainRamRead SailByteAssembly SailCheckedRamRead
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  RvcFetchPhysical2 HartStateEquiv ScalarAccessPmpScan Sv39EquivPmpScan MemComposition.
From RocqVMProofs.SailEquiv Require SailBareTranslate.

Import ListNotations.
Open Scope Z_scope.

Local Ltac scalar_fetch_reject_extra :=
  intros T e st; destruct st as [registers memory]; reflexivity.

Local Ltac scalar_fetch_one_reg :=
  eapply run_lift_then_catch;
    [scalar_fetch_reject_extra | econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Local Ltac scalar_fetch_prefix_reg :=
  eapply run_lift_then_catch3;
    [scalar_fetch_reject_extra | econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Theorem sail_scalar_fetch_bytes2_from_read bcfg mem start addr s0 s1 s2
    pa pbmt (word : word16) tx tm :
  let handle := sail_scalar_physical_effects bcfg in
  let priv := ST.register_lookup sail_priv_reg s0 in
  sail_run handle (Sail.translateAddr (ST.Virtaddr addr) (ST.InstructionFetch tt) priv)
    (s0, mem) (Values.Ok (pa, pbmt, tt)) (s1, mem) tx ->
  sail_run handle (Sail.mem_read (ST.InstructionFetch tt) pbmt priv pa 2 false false false)
    (s1, mem) (Values.Ok word) (s2, mem) tm ->
  exists tr, sail_run handle (Sail.fetch_bytes start addr 2)
    (s0, mem) (ST.FetchBytes_Success (width := 2) word) (s2, mem) tr.
Proof.
  intros handle priv Htranslate Hread.
  assert (Heff : sail_run handle
    (Sail.effectivePrivilege SailBareTranslate.sail_fetch_access
      (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s0) priv)
    (s0, mem) priv (s0, mem) []).
  { rewrite SailBareTranslate.effectivePrivilege_ifetch. constructor. }
  eexists. unfold Sail.fetch_bytes. cbn [Sail.ext_fetch_check_pc].
  rewrite mr_seq_return.
  scalar_fetch_one_reg. scalar_fetch_one_reg.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Heff |].
  cbn beta iota zeta.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Htranslate |].
  cbn beta iota zeta. rewrite mr_bind_return.
  cbn beta iota zeta.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hread |].
  cbn beta iota zeta. rewrite autocast_refl. constructor.
Qed.

Theorem sail_scalar_mem_read2_ifetch_from_checks bcfg s rom ram pa pbmt priv info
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
  exists tr, sail_run handle (Sail.mem_read (ST.InstructionFetch tt) pbmt priv a 2 false false false)
    (s, mem) (Values.Ok (ram_half ram pa)) (s, mem) tr.
Proof.
  intros mem handle a Hrange Hpma Hsplit Hpmp Hmmio.
  pose proof (sail_read_plain_ram_exact (vb_ram_base bcfg) (vb_ram_size bcfg)
    PlainFetch pa W2 s ram Hrange) as Hread.
  pose proof (ram_read_run_embeds_into_scalar_board bcfg rom _ _ _ _ _ _ Hread) as Hread_board.
  assert (Hchecked : exists tr, sail_run handle
    (Sail.checked_mem_read (ST.InstructionFetch tt) pbmt priv a 2 false false false false)
    (s, mem) (Values.Ok (sail_plain_ram_payload ram pa W2, tt)) (s, mem) tr).
  { unfold a in *. eexists. unfold Sail.checked_mem_read.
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
    rewrite (RvcFetchPhysical2.sail_update_full_width_2 W2). constructor. }
  destruct Hchecked as [tr Hchecked].
  rewrite sail_plain_ram_payload_half in Hchecked.
  eexists. unfold Sail.mem_read, Sail.mem_read_priv_meta.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hchecked |].
    cbn [Sail.MemoryOpResult_drop_meta]. constructor.
  - constructor.
Qed.

Theorem sail_scalar_ifetch2_from_permissions bcfg cs s rom ram pa priv region :
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let sp := pmp_sail_priv priv in
  Z.rem (bv_unsigned pa) 2 = 0 ->
  range_contains base size pa W2 = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) 2 = Some region ->
  ST.PMA_executable (ST.PMA_Region_attributes region) = true ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size < bv_unsigned pa + 2 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size < bv_unsigned pa + 2 ->
  exists tr, sail_run handle
    (Sail.mem_read (ST.InstructionFetch tt) ST.PBMT_PMA sp (ST.Physaddr pa) 2 false false false)
    (s, mem) (Values.Ok (ram_half ram pa)) (s, mem) tr.
Proof.
  intros base size mem handle sp Halign Hrange Hrelated Hlegal Hperm Hregion Hexec Hhtif Hclint Hsig.
  destruct (sail_check_pma_ifetch_aligned_width base size s ram sp pa 2 region Halign Hregion Hexec)
    as [tpma Hpma].
  destruct (sail_within_mmio_readable_non_mmio_width base size s ram pa 2 ltac:(lia) Hhtif Hclint Hsig)
    as [tmmio Hmmio].
  pose proof (ram_read_run_embeds_into_scalar_board bcfg rom _ _ _ _ _ _ Hpma) as Hpma_board.
  pose proof (ram_read_run_embeds_into_scalar_board bcfg rom _ _ _ _ _ _ Hmmio) as Hmmio_board.
  destruct (sail_scalar_pmp_scan_from_table_on_board bcfg rom cs s ram pa 2 priv AccFetch
    Hrelated Hlegal ltac:(change (0 <= 2 < 18446744073709551616); lia)) as [tpmp Hpmp].
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 2 (ST.InstructionFetch tt) sp)
    (s, mem) (scalar_pmp_result AccFetch (pmp_check (csr_pmp cs) priv pa W2 AccFetch))
    (s, mem) tpmp) in Hpmp.
  rewrite Hperm in Hpmp.
  eapply sail_scalar_mem_read2_ifetch_from_checks with (info :=
    {| ST.Phys_Mem_Access_Info_splittable := ST.CannotSplit;
       ST.Phys_Mem_Access_Info_granule_size_exp := 0 |})
    (t_pma := tpma) (t_pmp := tpmp) (t_mmio := tmmio).
  - exact Hrange.
  - exact Hpma_board.
  - exact (sail_split_misaligned_aligned pa W2 0 ST.CannotSplit Halign).
  - exact Hpmp.
  - exact Hmmio_board.
Qed.
