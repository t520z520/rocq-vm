(** * Word-aligned compressed fetch on the concrete Sail board *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PCBridge ClockBridge
  SailFetchControl JumpAlignment FetchWordAgreement BareFetch RamChunks FenceEquiv
  ScalarAccessPmaRangeComposition Bitfield RvcDecode RvcFetch RvcFetchPhysical2
  ScalarAccessBoardTranslationProfile ScalarAccessBoardHalfFetchFromSource ScalarAccessDirectTranslationCache
  ScalarAccessBoardFetchPermissions ScalarAccessFetchHalfPermissions ScalarAccessBootPma
  ScalarAccessPaging ScalarAccessSourceTranslation ScalarAccessBoardSourceWalk
  ScalarAccessPagedFetch ScalarAccessPagedFetchDirect ScalarAccessTranslatedAlignment
  PmpEquiv Sv39EquivWalkBody ScalarAccessFetchWordProtection
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan.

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

Theorem sail_scalar_fetch_aligned_rvc_from_bytes bcfg mem s s' (word : word32) tb trv :
  let handle := sail_scalar_physical_effects bcfg in
  let pc := sail_pc s in
  Z.rem (bv_unsigned pc) 4 = 0 ->
  sail_run handle (Sail.isRVC (@subrange_vec_dec 32 word 15 0))
    (s', mem) true (s', mem) trv ->
  sail_run handle (Sail.fetch_bytes pc pc 4) (s, mem)
    (ST.FetchBytes_Success (width := 4) word) (s', mem) tb ->
  exists tr, sail_run handle (Sail.fetch tt) (s, mem) (ST.F_RVC (@subrange_vec_dec 32 word 15 0)) (s', mem) tr.
Proof.
  intros handle pc Hrem Hrvc Hread.
  destruct (FetchWordAgreement.aligned4_low_bits pc Hrem) as (Hb0 & Hb1 & Halign).
  unfold pc, sail_pc, sail_pc_reg in *.
  unfold Sail.fetch. cbn [Sail.get_config_rvfi].
  eexists.
  scalar_fetch_one_reg. scalar_fetch_one_reg.
  cbn [Sail.ext_fetch_check_pc]. rewrite mr_seq_return.
  unfold ST.Defs.or_boolM, ST.Defs.and_boolM.
  scalar_fetch_prefix_reg. rewrite Hb0, mr_bind_return.
  cbn beta iota zeta.
  scalar_fetch_prefix_reg. rewrite Hb1, mr_bind_return, mr_bind_returnm.
  cbn beta iota zeta.
  scalar_fetch_prefix_reg. rewrite Halign, mr_bind_return.
  rewrite sail_ziccif_enabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  scalar_fetch_one_reg. scalar_fetch_one_reg.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hread |].
  cbn beta iota zeta.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hrvc | constructor].
Qed.

Theorem scalar_sail_board_aligned_rvc_fetch_from_source ram_size hid h s rom ram pa tlb' walk :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let lo := ram_half ram pa in
  let ic := icache_insert_half (hart_icache h) pa lo in
  let txns := walk ++ [ram_read_txn ram RFetch (pa, W2)] in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  sail_misa_c_enabled s ->
  is_compressed lo = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  range_contains base size pa W4 = true ->
  pmp_check (csr_pmp cs) priv pa W4 AccFetch = true ->
  fetch_instr_direct cfg h txns (FetchOk 2 (BitOps.zext32 lo) (decode16 lo) tlb' ic) /\
  bus_txns_step (ram_bus_step base size) txns ram ram /\
  exists fetched trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_RVC lo) (fetched, mem) trace /\
    R_hart (set_tlb h tlb') fetched /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv base size mem lo ic txns Hsize Hrel Hcache Hpaging Hsatp
    [Hpma Hhtif Hukte Hsse Hpbmt] Hlegal Halign HC Hcomp Hsource Hwalk Hrange Hpmp.
  assert (Hnonnegative : 0 <= bv_unsigned pc) by apply bv_unsigned_in_range.
  assert (Hmod : bv_unsigned pc mod 4 = 0)
    by (rewrite <- Z.rem_mod_nonneg by lia; exact Halign).
  assert (Hbit : bv_bit pc 0 = false).
  { unfold bv_bit. change (Z.testbit (bv_unsigned pc) 0 = false).
    rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 2 0) by lia.
    change (2 ^ 2) with 4. now rewrite Hmod. }
  assert (Hvirt : is_aligned pc W4 = true) by (unfold is_aligned; now apply bool_decide_true).
  assert (Hphys : Z.rem (bv_unsigned pa) 4 = 0).
  { apply (ScalarAccessTranslatedAlignment.scalar_is_aligned_remainder pa W4).
    eapply translate_addr_direct_success_preserves_alignment; eassumption. }
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 4 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  assert (Hjson : pma_check_access sail_rva20s64_platform pa W4 AccFetch false false <> None).
  { apply ScalarAccessFetchHalfPermissions.scalar_configured_fetch_ram_allow;
      [reflexivity|exact Hlo|].
    change (bv_unsigned pa + 4 <= 0x100000000). lia. }
  destruct (scalar_source_direct_translation_runs_sail board cfg h s rom ram AccFetch
    pc walk pa tlb' Hrel Hcache (scalar_paging_registers_from_hart h s priv Hrel Hpaging Hsatp)
    Sv39PermFetch (fun _ => Hukte) Hsse Hpbmt
    (scalar_sail_board_ram_pte_reads_paired ram_size hid cs pc s ram Hsize
      (R_hart_pmp _ _ Hrel) Hlegal Hpma Hhtif) Hsource Hwalk)
    as (fetched & tv & Htranslate & Hhart & Hcache' & Hframe).
  assert (Hpma' : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) fetched =
    sail_rva20s64_pma_regions) by (now rewrite Hframe by discriminate).
  assert (Hhtif' : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) fetched =
    None) by (now rewrite Hframe by discriminate).
  destruct (scalar_sail_board_fetch_word_permissions ram_size hid cs priv pa fetched
    Hsize Hvalid Hlo Hhi Hpmp Hjson Hpma') as ([Hhalf_pmp Hhalf_pma] & _ & region & Hpma_reg & Hexec).
  destruct (scalar_fetch_word_range_halves base size pa Hvalid Hrange) as [Hhalf_range _].
  split.
  { apply Fetch_Compressed; [exact Hbit| |exact Hcomp].
    unfold txns, lo, ic, ram_half, ram_read_txn.
    eapply FetchHalf_BusOk with (txns := walk) (pa := pa); eassumption. }
  split.
  { eapply bus_txns_step_append; [exact Hwalk|].
    cbn [ram_read_txn]. econstructor; [now apply Ram_Load|constructor]. }
  destruct (sail_scalar_ifetch4_from_permissions board cs fetched rom ram pa priv region
    Hphys Hrange (R_hart_pmp _ _ Hhart) Hlegal Hpmp Hpma_reg Hexec Hhtif'
    ltac:(change (34340864 < bv_unsigned pa + 4); lia)
    ltac:(change (201326624 < bv_unsigned pa + 4); lia)) as (tm & Hread).
  assert (Hp : ST.register_lookup sail_priv_reg s = pmp_sail_priv priv).
  { rewrite (R_hart_privilege _ _ Hrel). unfold priv. now destruct (hart_priv h). }
  destruct (sail_scalar_fetch_bytes4_from_read board mem pc pc s fetched fetched
    (ST.Physaddr pa) ST.PBMT_PMA (ram_word32 ram pa) tv tm
    ltac:(rewrite Hp; exact Htranslate) ltac:(rewrite Hp; exact Hread)) as (tb & Hbytes).
  assert (HC' : sail_misa_c_enabled fetched).
  { unfold sail_misa_c_enabled in *. now rewrite Hframe by discriminate. }
  assert (Hlow : bv_extract 0 2 lo <> Z_to_bv 2 3).
  { intro Hlow. unfold is_compressed in Hcomp. rewrite Hlow in Hcomp. discriminate. }
  destruct (sail_isRVC_rvc_runs reject_effects fetched lo HC' Hlow) as (tr & Hrvc_reg).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hrvc_reg) as Hrvc.
  assert (Hhalf : @subrange_vec_dec 32 (ram_word32 ram pa) 15 0 = lo).
  { rewrite sail_fetch_low16. unfold ram_word32, lo.
    rewrite (extract_concat_low 16 16), extract_all by lia. reflexivity. }
  assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
  destruct (sail_scalar_fetch_aligned_rvc_from_bytes board mem s fetched (ram_word32 ram pa) tb tr
    ltac:(now rewrite Hpc) ltac:(now rewrite Hhalf) ltac:(now rewrite Hpc)) as (trace & Hfetch).
  rewrite Hhalf in Hfetch. exists fetched, trace. split; [exact Hfetch|]. split; [exact Hhart|].
  now split.
Qed.

Corollary scalar_sail_board_aligned_rvc_fetch_from_source_half_permissions ram_size hid h s rom ram pa tlb' walk :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let lo := ram_half ram pa in
  let ic := icache_insert_half (hart_icache h) pa lo in
  let txns := walk ++ [ram_read_txn ram RFetch (pa, W2)] in
  0 < ram_size <= 0x80000000 ->
  ram_size mod 4 = 0 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  sail_misa_c_enabled s ->
  is_compressed lo = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  range_contains base size pa W2 = true ->
  pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
  fetch_instr_direct cfg h txns (FetchOk 2 (BitOps.zext32 lo) (decode16 lo) tlb' ic) /\
  bus_txns_step (ram_bus_step base size) txns ram ram /\
  exists fetched trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_RVC lo) (fetched, mem) trace /\
    R_hart (set_tlb h tlb') fetched /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv base size mem lo ic txns Hsize Hsize4 Hrel Hcache Hpaging Hsatp
    Hcontrols Hlegal Halign HC Hcomp Hsource Hwalk Hrange Hpmp.
  assert (Hvirt : is_aligned pc W4 = true).
  { unfold is_aligned. apply bool_decide_true.
    change (bv_unsigned pc mod 4 = 0).
    rewrite <- Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pc); lia). exact Halign. }
  assert (Hphys : is_aligned pa W4 = true).
  { eapply translate_addr_direct_success_preserves_alignment; eassumption. }
  assert (Hphys4 : bv_unsigned pa mod 4 = 0).
  { unfold is_aligned in Hphys. exact (bool_decide_eq_true_1 _ Hphys). }
  assert (Hrange4 : range_contains base size pa W4 = true).
  { change (range_contains 0x80000000 ram_size pa W4 = true).
    now rewrite scalar_board_word_range_matches_low_half by assumption. }
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\
    bv_unsigned pa + 4 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange4. exact (bool_decide_eq_true_1 _ Hrange4). }
  assert (Hnowrap : bv_unsigned pa + 4 < bv_modulus 64).
  { change (bv_unsigned pa + 4 < 18446744073709551616). lia. }
  destruct (scalar_pmp_word_fetch_matches_halves (csr_pmp cs) priv pa Hphys4 Hnowrap)
    as [Hperm _].
  exact (scalar_sail_board_aligned_rvc_fetch_from_source ram_size hid h s rom ram pa tlb' walk
    Hsize Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Halign HC Hcomp Hsource Hwalk Hrange4
    (eq_trans Hperm Hpmp)).
Qed.
