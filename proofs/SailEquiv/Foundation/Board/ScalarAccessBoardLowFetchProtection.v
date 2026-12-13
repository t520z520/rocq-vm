(** * Low-half instruction fetch protection after successful direct translation *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus PCBridge ClockBridge HartStateEquiv
  PmpEquiv FetchWordAgreement SailFetchControl BoundaryOutcomeAgreement
  JumpAlignment RvcFetchPhysical2 ScalarAccessPmaRangeComposition FenceEquiv
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessBoardSourceWalk ScalarAccessSourceTranslation ScalarAccessTranslatedAlignment
  ScalarAccessBoardLowFetchFault ScalarAccessBoardHighFetchProtection
  ScalarAccessBoardSplitFetch ScalarAccessFetchProtectionFault ScalarAccessFetchPmpFault
  ScalarAccessBootPma
  ScalarAccessFetchWordProtection ScalarAccessBoardSourceFetchTotal
  Sv39EquivPmpScan Sv39EquivWalkBody ScalarPagingProfilePreservation SatpModePreservation.

Import ListNotations.
Open Scope Z_scope.

Local Ltac scalar_fetch_reject_extra :=
  intros T e [regs memory]; reflexivity.

Local Ltac scalar_fetch_one_reg :=
  eapply run_lift_then_catch;
    [scalar_fetch_reject_extra | econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Local Ltac scalar_fetch_prefix_reg :=
  eapply run_lift_then_catch3;
    [scalar_fetch_reject_extra | econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Theorem sail_scalar_fetch_halfword_error_after_translation board mem s fetched context t_bytes :
  let pc := sail_pc s in
  let handle := sail_scalar_physical_effects board in
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  sail_run handle (Sail.fetch_bytes pc pc 2) (s, mem)
    (ST.FetchBytes_Exception (width := 2) context) (fetched, mem) t_bytes ->
  exists trace, sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Error context) (fetched, mem) trace.
Proof.
  intros pc handle Hrem Hcm Hread.
  destruct (RvcFetchPhysical2.mod4_two_low_bits pc Hrem) as (_ & Hb0 & Hb1 & Halign).
  destruct (sail_zca_check_runs reject_effects s Hcm) as (tz & Hz).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hz) as Hzca.
  unfold pc, sail_pc, sail_pc_reg in *.
  unfold Sail.fetch. cbn [Sail.get_config_rvfi].
  eexists.
  scalar_fetch_one_reg. scalar_fetch_one_reg.
  cbn [Sail.ext_fetch_check_pc]. rewrite mr_seq_return.
  unfold ST.Defs.or_boolM, ST.Defs.and_boolM.
  scalar_fetch_prefix_reg. rewrite Hb0, mr_bind_return.
  cbn beta iota zeta.
  scalar_fetch_prefix_reg. rewrite Hb1, mr_bind_return.
  cbn beta iota zeta.
  eapply run_lift_then_catch2; [scalar_fetch_reject_extra | exact Hzca |].
  cbn beta iota zeta. change (sail_riscv_types.not true) with false.
  rewrite mr_bind_return.
  cbn beta iota zeta.
  scalar_fetch_prefix_reg. rewrite Halign, mr_bind_return.
  cbn beta iota zeta.
  scalar_fetch_one_reg. scalar_fetch_one_reg.
  eapply run_lift_then_catch; [scalar_fetch_reject_extra | exact Hread |].
  cbn beta iota zeta.
  constructor.
Qed.

Theorem scalar_sail_board_low_fetch_protection_fault hid h s rom ram pa tlb' walk :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board hid in
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let context := Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (Z.rem (bv_unsigned pc) 4 = 0 \/ Z.rem (bv_unsigned pc) 4 = 2) ->
  sail_misa_c_enabled s ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  (pmp_check (csr_pmp cs) priv pa W2 AccFetch = false \/
    pma_check_access cfg pa W2 AccFetch false false = None) ->
  fetch_instr_direct cfg h walk (FetchFault ExcInstrAccessFault pc tlb') /\
  exists fetched trace,
    sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Error context) (fetched, mem) trace /\
    sail_exception_outcome context = HTrap false (exception_code ExcInstrAccessFault) pc /\
    R_hart (set_tlb h tlb') fetched /\
    R_scalar_direct_translation_cache tlb' fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r s).
Proof.
  intros board cfg pc cs priv bus mem handle context Hrel Hcache Hpaging Hsatp
    [Hpma_table Hhtif Hukte Hsse Hpbmt] Hlegal Hrem HC Hsource Hbus Hdenial.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h s rom ram AccFetch
    pc walk pa tlb' Hrel Hcache (scalar_paging_registers_from_hart h s priv Hrel Hpaging Hsatp)
    Sv39PermFetch (fun _ => Hukte) Hsse Hpbmt
    (scalar_sail_board_ram_pte_reads_paired 0x80000000 hid cs pc s ram Hsize
      (R_hart_pmp _ _ Hrel) Hlegal Hpma_table Hhtif) Hsource Hbus)
    as (fetched & tv & Htranslate & _ & Hfetched & Hcache' & Hframe).
  assert (Hfetched_base : R_hart h fetched)
    by exact (R_hart_frame_tlb _ _ _ Hrel Hframe).
  assert (Htable : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) fetched =
      sail_rva20s64_pma_regions).
  { now rewrite Hframe by discriminate. }
  destruct Hrem as [Hrem | Hrem].
  - assert (Hvirt : is_aligned pc W4 = true).
    { unfold is_aligned. apply bool_decide_true.
      change (bv_unsigned pc mod 4 = 0).
      rewrite <- Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pc); lia).
      exact Hrem. }
    assert (Hphys : Z.rem (bv_unsigned pa) 4 = 0).
    { apply (ScalarAccessTranslatedAlignment.scalar_is_aligned_remainder pa W4).
      eapply translate_addr_direct_success_preserves_alignment; eassumption. }
    assert (Hpmod : bv_unsigned pa mod 4 = 0).
    { rewrite <- Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pa); lia).
      exact Hphys. }
    assert (Hpaired : fetch_instr_direct cfg h walk (FetchFault ExcInstrAccessFault pc tlb') /\
        exists trace, sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Error context)
          (fetched, mem) trace /\
          sail_exception_outcome context = HTrap false (exception_code ExcInstrAccessFault) pc).
    { destruct (paddr_valid pa) eqn:Hvalid.
      2: { apply (scalar_fetch_aligned_early_pma_fault board cfg h s fetched rom ram pa tlb' walk
             tv Hrel Hfetched_base Hlegal Hrem Hsource Htranslate Hdenial).
           exact (scalar_sail_ifetch_invalid_paddr_denied fetched pa 4 Htable Hvalid). }
      destruct Hdenial as [Hpmp|Hpma].
      - assert (Hbounds : bv_unsigned pa + 4 < bv_modulus 64).
        { unfold paddr_valid in Hvalid. apply bool_decide_eq_true_1 in Hvalid.
          change (bv_unsigned pa < 72057594037927936) in Hvalid.
          change (bv_unsigned pa + 4 < 18446744073709551616). lia. }
        apply (scalar_fetch_aligned_pmp_denial board cfg h s fetched rom ram pa tlb' walk
          tv Hrel Hfetched_base Hlegal Hrem Hphys Hbounds Hsource Htranslate).
        exact (eq_trans (proj1 (scalar_pmp_word_fetch_matches_halves
          (csr_pmp cs) priv pa Hpmod Hbounds)) Hpmp).
      - apply (scalar_fetch_aligned_early_pma_fault board cfg h s fetched rom ram pa tlb' walk
          tv Hrel Hfetched_base Hlegal Hrem Hsource Htranslate (or_intror Hpma)).
        apply (scalar_full_sail_board_fetch_pma_denied hid pa W4 fetched Htable).
        change (pma_check_access cfg pa W4 AccFetch false false = None).
        destruct (pma_check_access cfg pa W4 AccFetch false false) as [attrs|] eqn:Hword;
          [exfalso|reflexivity].
        assert (Hword_ok : pma_check_access cfg pa W4 AccFetch false false <> None) by congruence.
        pose proof (proj1 (scalar_sail_board_fetch_pma_allows_iff_range
          0x80000000 hid pa W4 Hsize) Hword_ok) as Hrange.
        change (range_contains 0x80000000 0x80000000 pa W4 = true) in Hrange.
        rewrite (scalar_board_word_range_matches_low_half 0x80000000 pa eq_refl Hpmod) in Hrange.
        exact (proj2 (scalar_sail_board_fetch_pma_allows_iff_range
          0x80000000 hid pa W2 Hsize) Hrange Hpma). }
    destruct Hpaired as (Hfetch & trace & Hrun & Hcause).
    split; [exact Hfetch|]. exists fetched, trace.
    exact (conj Hrun (conj Hcause (conj Hfetched (conj Hcache' Hframe)))).
  - destruct (ScalarAccessBoardSplitFetch.scalar_split_fetch_half_alignment pc Hrem)
      as (Hbit & Hvirt & _).
    split.
    { apply Fetch_LoFault; [exact Hbit|].
      now apply FetchHalf_PmpPmaFault with (pa := pa). }
    assert (Hphys : Z.rem (bv_unsigned pa) 2 = 0).
    { apply (ScalarAccessTranslatedAlignment.scalar_is_aligned_remainder pa W2).
      eapply translate_addr_direct_success_preserves_alignment; eassumption. }
    assert (Hdenied : pmp_check (csr_pmp cs) priv pa W2 AccFetch = false \/
        sail_fetch_pma_denied fetched pa 2).
    { destruct Hdenial as [Hpmp|Hpma]; [now left|right].
      exact (scalar_full_sail_board_fetch_pma_denied hid pa W2 fetched Htable Hpma). }
    destruct (sail_scalar_ifetch2_protection_denied board cs fetched rom ram pa priv
      (R_hart_pmp _ _ Hfetched) Hlegal Hphys Hdenied) as [tm Hread].
    assert (Hpriv : ST.register_lookup sail_priv_reg s = pmp_sail_priv priv).
    { exact (R_hart_privilege _ _ Hrel). }
    assert (Hpriv' : ST.register_lookup sail_priv_reg fetched = pmp_sail_priv priv)
      by (now rewrite Hframe by discriminate).
    assert (Hpc : sail_pc s = pc) by exact (eq_sym (R_hart_pc _ _ Hrel)).
    destruct (sail_fetch_bytes_early_access_fault board mem s fetched priv pc pc pa
      2 ST.PBMT_PMA tv tm Hpriv Hpriv' Htranslate Hread) as [t_bytes Hbytes].
    destruct (sail_scalar_fetch_halfword_error_after_translation board mem s fetched context t_bytes
      ltac:(now rewrite Hpc) HC ltac:(now rewrite Hpc)) as [trace Hrun].
    exists fetched, trace. split; [exact Hrun|]. split; [reflexivity|].
    exact (conj Hfetched (conj Hcache' Hframe)).
Qed.
