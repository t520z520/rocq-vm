(** * High-half instruction fetch faults after successful address translation *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed SailCheckedRamRead
  ScalarAccessFetchProtectionFault ScalarAccessSailPmaFault ScalarAccessPmpScan
  Sv39EquivPmpScan HartStateEquiv PmpEquiv ClockBridge PCBridge FenceEquiv
  MemComposition ScalarAccessGeometry
  RvcFetchPhysical2 RvcFetchBaseHalfwordPC JumpAlignment BareFetch RamChunks
  ScalarAccessBoardTranslationProfile ScalarAccessSourceTranslation ScalarAccessBoardSourceWalk
  ScalarAccessBoardHalfFetchFromSource ScalarAccessBoardSplitFetch
  ScalarAccessBoardTranslatedFetchProtection
  ScalarAccessBoardSourceFetchTotal ScalarAccessTranslatedAlignment
  ScalarAccessDirectTranslationCache ScalarAccessBootPma ScalarFetchPma
  ScalarAccessSailPma SailBareTranslate
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivWalkBody
  BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import ScalarAccessHalfwordFetch.

Import ListNotations.
Open Scope Z_scope.

Local Ltac scalar_ifetch_reject_extra :=
  intros T e [regs memory]; reflexivity.

Lemma sail_checked_ifetch2_pmp_denied board mem s (pa : paddr) priv info t_pma t_pmp :
  let handle := sail_scalar_physical_effects board in
  sail_run handle (Sail.check_pma_with_pmp_priority (ST.InstructionFetch tt)
    ST.PBMT_PMA priv (ST.Physaddr pa) 2 false) (s, mem) (Values.Ok info) (s, mem) t_pma ->
  Sail.split_misaligned (ST.Physaddr pa) 2
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 2) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 2 (ST.InstructionFetch tt) priv)
    (s, mem) (Some (ST.E_Fetch_Access_Fault tt)) (s, mem) t_pmp ->
  exists tr, sail_run handle (Sail.checked_mem_read (ST.InstructionFetch tt)
    ST.PBMT_PMA priv (ST.Physaddr pa) 2 false false false false)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Fetch_Access_Fault tt)) (s, mem) tr.
Proof.
  intros handle Hpma Hsplit Hpmp.
  eexists. unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [scalar_ifetch_reject_extra|exact Hpma|].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite SailCheckedRamRead.assert_true_returns, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr].
  change (0 * 2) with 0. rewrite !SailCheckedRamRead.add_addr_zero.
  eapply run_lift_then_catch3; [scalar_ifetch_reject_extra|exact Hpmp|].
  cbn beta iota zeta. unfold ST.Defs.bind0.
  cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind].
  constructor.
Qed.

Lemma sail_scalar_ifetch2_protection_denied board cs s rom ram pa priv :
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let sp := pmp_sail_priv priv in
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pa) 2 = 0 ->
  (pmp_check (csr_pmp cs) priv pa W2 AccFetch = false \/ sail_fetch_pma_denied s pa 2) ->
  exists tr, sail_run handle (Sail.mem_read (ST.InstructionFetch tt)
    ST.PBMT_PMA sp (ST.Physaddr pa) 2 false false false)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Fetch_Access_Fault tt)) (s, mem) tr.
Proof.
  intros mem handle sp Hrelated Hlegal Halign Hdenied.
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa 2 priv AccFetch
    Hrelated Hlegal ltac:(change (0 <= 2 < 18446744073709551616); lia)) as [t_pmp Hpmp].
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 2 (ST.InstructionFetch tt) sp)
    (s, mem) (scalar_pmp_result AccFetch (pmp_check (csr_pmp cs) priv pa W2 AccFetch))
    (s, mem) t_pmp) in Hpmp.
  assert (Hpma_fault : sail_fetch_pma_denied s pa 2 ->
    exists tr, sail_run handle (Sail.mem_read (ST.InstructionFetch tt)
      ST.PBMT_PMA sp (ST.Physaddr pa) 2 false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Fetch_Access_Fault tt)) (s, mem) tr).
  { intros Hfault.
    destruct (sail_instruction_pma_check_denied board mem s pa 2 Hfault) as [t_pma Hpma].
    pose proof (sail_pma_fault_checks_pmp _ _ _ _ _ _ _ _ _ _
      _ _ _ _ Hpma Hpmp) as Hchecks.
    assert (Hvalue : (match scalar_pmp_result AccFetch
        (pmp_check (csr_pmp cs) priv pa W2 AccFetch) with
      | Some e => e | None => ST.E_Fetch_Access_Fault tt
      end) = ST.E_Fetch_Access_Fault tt).
    { destruct (pmp_check (csr_pmp cs) priv pa W2 AccFetch); reflexivity. }
    rewrite Hvalue in Hchecks.
    exact (sail_mem_read_ifetch_early_denial board s mem (ST.Physaddr pa) 2
      ST.PBMT_PMA sp _ _ Hchecks). }
  destruct (Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
      (ST.Physaddr pa) 2) as [region|] eqn:Hregion.
  2: { apply Hpma_fault. unfold sail_fetch_pma_denied. now rewrite Hregion. }
  destruct (ST.PMA_executable (ST.PMA_Region_attributes region)) eqn:Hexec.
  2: { apply Hpma_fault. unfold sail_fetch_pma_denied. now rewrite Hregion. }
  destruct Hdenied as [Hdenied|Hfault].
  2: { unfold sail_fetch_pma_denied in Hfault. rewrite Hregion, Hexec in Hfault. discriminate. }
  rewrite Hdenied in Hpmp.
  destruct (sail_check_pma_ifetch_aligned_width (vb_ram_base board) (vb_ram_size board)
    s ram sp pa 2 region Halign Hregion Hexec) as [t_pma Hpma].
  pose proof (ram_read_run_embeds_into_scalar_board board rom _ _ _ _ _ _ Hpma) as Hpma_board.
  destruct (sail_checked_ifetch2_pmp_denied board mem s pa sp _ t_pma t_pmp Hpma_board
    (sail_split_misaligned_aligned pa W2 0 ST.CannotSplit Halign) Hpmp) as [tr Hchecked].
  exact (sail_mem_read_ifetch_denied_from_checked board s mem
    (ST.Physaddr pa) 2 ST.PBMT_PMA sp _ tr Hchecked).
Qed.

Local Lemma scalar_sail_pma_range_start_too_high (pa width base size : word64) :
  bv_unsigned base + bv_unsigned size < bv_unsigned pa ->
  @Sail.range_subset 64 pa width base size = false.
Proof.
  intro Hhigh. apply Bool.not_true_iff_false. intro Hfits.
  unfold Sail.range_subset, Sail.zopz0zIzJ_u in Hfits.
  apply andb_true_iff in Hfits as [Hstart _].
  rewrite !ScalarAccessSailPma.pma_uint64 in Hstart.
  unfold Operators_mwords.add_vec, Operators_mwords.sub_vec,
    Operators_mwords.word_binop, MachineWord.add, MachineWord.sub in Hstart.
  rewrite !bv_sub_unsigned, bv_add_unsigned in Hstart.
  change ((bv_wrap 64 (bv_unsigned pa - bv_unsigned base) <=?
    bv_wrap 64 (bv_wrap 64 (bv_unsigned base + bv_unsigned size) - bv_unsigned base)) = true)
    in Hstart.
  pose proof (bv_unsigned_in_range 64 pa) as Hpa.
  pose proof (bv_unsigned_in_range 64 base) as Hbase.
  pose proof (bv_unsigned_in_range 64 size) as Hsize.
  rewrite (bv_wrap_small 64 (bv_unsigned base + bv_unsigned size)) in Hstart by lia.
  rewrite (bv_wrap_small 64 (bv_unsigned pa - bv_unsigned base)) in Hstart by lia.
  replace (bv_unsigned base + bv_unsigned size - bv_unsigned base)
    with (bv_unsigned size) in Hstart by lia.
  rewrite bv_wrap_small in Hstart by exact Hsize.
  apply Z.leb_le in Hstart. lia.
Qed.

Lemma scalar_sail_ifetch_invalid_paddr_denied s pa width :
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  paddr_valid pa = false ->
  sail_fetch_pma_denied s pa width.
Proof.
  intros Htable Hinvalid.
  unfold paddr_valid in Hinvalid. apply bool_decide_eq_false_1 in Hinvalid.
  change (~ bv_unsigned pa < 72057594037927936) in Hinvalid.
  unfold sail_fetch_pma_denied. rewrite Htable.
  unfold Sail.matching_pma_region. cbn [Sail.bits_of_physaddr].
  rewrite SailBareTranslate.zero_extend_64_id.
  cbn [sail_rva20s64_pma_regions Sail.matching_pma_region_bits_range].
  repeat match goal with
  | |- context [@Sail.range_subset 64 pa ?len ?base ?size] =>
      rewrite (scalar_sail_pma_range_start_too_high pa len base size)
        by (change (bv_unsigned base + bv_unsigned size < bv_unsigned pa);
            let limit := eval vm_compute in (bv_unsigned base + bv_unsigned size) in
            change (limit < bv_unsigned pa); lia)
  end.
  exact I.
Qed.

Lemma scalar_full_sail_board_fetch_pma_denied hid pa w s :
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  pma_check_access (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) hid)
    pa w AccFetch false false = None ->
  sail_fetch_pma_denied s pa (width_bytes_Z w).
Proof.
  intros Htable Hsource.
  destruct (paddr_valid pa) eqn:Hvalid;
    [|exact (scalar_sail_ifetch_invalid_paddr_denied s pa (width_bytes_Z w) Htable Hvalid)].
  pose proof (scalar_full_sail_board_fetch_pma_denial_reflects hid pa w Hsource) as Hjson.
  assert (Hwidth : 0 < width_bytes_Z w) by (destruct w; reflexivity).
  assert (Hmax : width_bytes_Z w <= 8) by (destruct w; vm_compute; congruence).
  assert (Hbounds : bv_unsigned pa + width_bytes_Z w < 2 ^ 64).
  { unfold paddr_valid in Hvalid. apply bool_decide_eq_true_1 in Hvalid.
    change (bv_unsigned pa < 72057594037927936) in Hvalid.
    change (bv_unsigned pa + width_bytes_Z w < 18446744073709551616).
    lia. }
  destruct scalar_configured_pma_regions_agree as (_ & Hregions & _).
  exact (sail_instruction_pma_denial_from_table sail_rva20s64_platform s pa (width_bytes_Z w)
    ltac:(now rewrite Htable) (Z.lt_le_incl _ _ Hwidth) Hbounds Hvalid Hjson).
Qed.

(** If the second translation is Bare, so is the first. Its successful
    RAM read puts PC+2 below the physical-address ceiling. An Sv39 hit or
    walk already composes a physical address of at most 56 bits. *)
Lemma scalar_sail_board_high_fetch_paddr_valid hid cs priv pc low_pa high_pa
    tlb tlb1 tlb2 low_walk high_walk :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board hid in
  translate_addr_direct cfg cs tlb priv AccFetch pc low_walk (TransOk low_pa tlb1) ->
  translate_addr_direct cfg cs tlb1 priv AccFetch (bv_add_Z pc 2) high_walk
    (TransOk high_pa tlb2) ->
  range_contains (vb_ram_base board) (vb_ram_size board) low_pa W2 = true ->
  paddr_valid high_pa = true.
Proof.
  intros board cfg Hlow Hhigh Hrange.
  inversion Hhigh as [eff Hbare| |e eff Hactive Hcanon Hhit Hperm| |
    txns level pte eff Hactive Hcanon Hmiss Hptw|]; subst high_pa.
  - change (translation_active cs priv = false) in Hbare.
    assert (Hpa : low_pa = pc).
    { inversion Hlow as [eff0 Hbare0| |e eff0 Hactive0 Hcanon0 Hhit0 Hperm0| |
        txns0 level0 pte0 eff0 Hactive0 Hcanon0 Hmiss0 Hptw0|]; subst low_pa.
      - reflexivity.
      - change (translation_active cs priv = true) in Hactive0. congruence.
      - change (translation_active cs priv = true) in Hactive0. congruence. }
    rewrite Hpa in Hrange. unfold range_contains in Hrange.
    apply bool_decide_eq_true_1 in Hrange as [Hlo Hhi].
    change (bv_unsigned pc + 2 <= 0x100000000) in Hhi.
    unfold paddr_valid. apply bool_decide_true.
    rewrite bv_add_Z_unsigned, bv_wrap_small
      by (change (0 <= bv_unsigned pc + 2 < 18446744073709551616);
          pose proof (bv_unsigned_in_range 64 pc); lia).
    change (bv_unsigned pc + 2 < 72057594037927936). lia.
  - apply ScalarAccessBoardTranslatedFetchProtection.scalar_paged_fetch_physical_address_valid.
  - apply ScalarAccessBoardTranslatedFetchProtection.scalar_paged_fetch_physical_address_valid.
Qed.

(** Low-half fetch and both walks are preserved. The denied high-half
    instruction read itself makes no RAM access. *)
Theorem scalar_sail_board_high_fetch_protection_fault hid h s rom ram
    low_pa high_pa tlb1 tlb2 low_walk high_walk :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let mem := mkSailPhysicalMemory rom ram in
  let lo := ram_half ram low_pa in
  let txns := (low_walk ++ [ram_read_txn ram RFetch (low_pa, W2)]) ++ high_walk in
  let context := Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) hi in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  is_compressed lo = false ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc low_walk (TransOk low_pa tlb1) ->
  translate_addr_direct cfg cs tlb1 priv AccFetch hi high_walk (TransOk high_pa tlb2) ->
  bus_txns_step bus low_walk ram ram ->
  bus_txns_step bus high_walk ram ram ->
  range_contains (vb_ram_base board) (vb_ram_size board) low_pa W2 = true ->
  pmp_check (csr_pmp cs) priv low_pa W2 AccFetch = true ->
  (pmp_check (csr_pmp cs) priv high_pa W2 AccFetch = false \/
    pma_check_access cfg high_pa W2 AccFetch false false = None) ->
  fetch_instr_direct cfg h txns (FetchFault ExcInstrAccessFault hi tlb2) /\
  bus_txns_step bus txns ram ram /\
  exists fetched trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (s, mem) (ST.F_Error context) (fetched, mem) trace /\
    sail_exception_outcome context = HTrap false (exception_code ExcInstrAccessFault) hi /\
    R_hart (set_tlb h tlb2) fetched /\
    R_scalar_direct_translation_cache tlb2 fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc hi cs priv bus mem lo txns context Hrel Hcache Hpaging Hsatp
    Hcontrols Hlegal Hrem HC Hbase Hlow Hhigh Hlow_bus Hhigh_bus Hrange Hpmp Hdenial.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  destruct (ScalarAccessBoardSplitFetch.scalar_split_fetch_half_alignment pc Hrem)
    as (Hbit & Hlow_align & Hhigh_align).
  destruct (scalar_sail_board_half_fetch_from_source 0x80000000 hid h s rom ram
    (hart_icache h) pc low_pa tlb1 low_walk Hsize Hrel Hcache Hpaging Hsatp Hcontrols
    Hlegal Hlow_align Hlow Hlow_bus Hrange Hpmp)
    as (Hsource_low & Hbus_low & first & t_low & Hfetch_low & Hfirst & Hcache1 & Hframe1).
  split.
  { unfold txns. eapply Fetch_HiFault; [exact Hbit|exact Hsource_low|exact Hbase|].
    apply FetchHalf_PmpPmaFault with (pa := high_pa); [exact Hhigh|].
    exact Hdenial. }
  split; [eapply bus_txns_step_append; eassumption|].
  assert (Hcontrols1 : scalar_board_sv39_controls first).
  { destruct Hcontrols. constructor; rewrite Hframe1 by discriminate; assumption. }
  destruct Hcontrols1 as [Hpma_table Hhtif Hukte Hsse Hpbmt].
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg
    (set_tlb h tlb1) first rom ram AccFetch hi high_walk high_pa tlb2
    Hfirst Hcache1 (scalar_paging_registers_from_hart (set_tlb h tlb1) first priv
      Hfirst Hpaging Hsatp) Sv39PermFetch (fun _ => Hukte) Hsse Hpbmt
    (scalar_sail_board_ram_pte_reads_paired 0x80000000 hid cs hi first ram Hsize
      (R_hart_pmp _ _ Hfirst) Hlegal Hpma_table Hhtif) Hhigh Hhigh_bus)
    as (fetched & tv & Htranslate & _ & Hfetched & Hcache2 & Hframe2).
  assert (Hphysical : Z.rem (bv_unsigned high_pa) 2 = 0).
  { apply (ScalarAccessTranslatedAlignment.scalar_is_aligned_remainder high_pa W2).
    eapply translate_addr_direct_success_preserves_alignment; eassumption. }
  assert (Hdenied : pmp_check (csr_pmp cs) priv high_pa W2 AccFetch = false \/
      sail_fetch_pma_denied fetched high_pa 2).
  { destruct Hdenial as [Hdeny|Hdeny]; [now left|right].
    apply (scalar_full_sail_board_fetch_pma_denied hid high_pa W2 fetched).
    - now rewrite Hframe2 by discriminate.
    - exact Hdeny. }
  destruct (sail_scalar_ifetch2_protection_denied board cs fetched rom ram high_pa priv
    (R_hart_pmp _ _ Hfetched) Hlegal Hphysical Hdenied) as [tm Hread].
  assert (Hpriv1 : ST.register_lookup sail_priv_reg first = pmp_sail_priv priv).
  { exact (R_hart_privilege _ _ Hfirst). }
  assert (Hpriv2 : ST.register_lookup sail_priv_reg fetched = pmp_sail_priv priv).
  { now rewrite Hframe2 by discriminate. }
  destruct (sail_fetch_bytes_early_access_fault board mem first fetched priv pc hi high_pa
    2 ST.PBMT_PMA tv tm Hpriv1 Hpriv2 Htranslate Hread) as [t_high Hfetch_high].
  assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
  assert (Hpc_first : ST.register_lookup sail_pc_reg first = pc)
    by exact (eq_sym (R_hart_pc _ _ Hfirst)).
  assert (Hword : bv_extract 0 2 lo = Z_to_bv 2 3)
    by now apply RvcFetchBaseHalfwordPC.ram_half_not_compressed_low2.
  destruct (sail_scalar_fetch_halfword_base board mem s first fetched lo
    (ST.FetchBytes_Exception (width := 2) context) t_low t_high
    ltac:(now rewrite Hpc) HC Hword ltac:(now rewrite Hpc)
    ltac:(now rewrite Hpc) ltac:(now rewrite Hpc, sail_scalar_address_offset))
    as (trace & Hfetch).
  exists fetched, trace. split; [exact Hfetch|]. split; [reflexivity|].
  split; [exact Hfetched|]. split; [exact Hcache2|].
  intros r Hneq. now rewrite Hframe2, Hframe1.
Qed.
