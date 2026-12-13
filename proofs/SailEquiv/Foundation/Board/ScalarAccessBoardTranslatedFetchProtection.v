(** * A protection fault after successful translation preserves the installed TLB *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv ClockBridge FenceEquiv
  SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  ScalarAccessBoardTranslationProfile ScalarAccessSourceRamTrace ScalarAccessDirectTranslationCache
  ScalarAccessOrdinaryTrapHandler ScalarAccessBoardFaultBoundary ScalarAccessFetchPmpFault
  ScalarAccessSourceTranslation ScalarAccessBoardSourceWalk ScalarAccessTranslatedAlignment
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan Sv39EquivWalkBody
  IrqEquivTimerProfile ScalarAccessFetchProtectionFault ScalarAccessFetchHalfPermissions
  ScalarAccessBoardFetchPermissions ScalarAccessBootPma ScalarFetchPma.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_paged_fetch_physical_address_valid lvl pte va :
  paddr_valid (pte_compose_paddr lvl pte va) = true.
Proof.
  pose proof (bv_unsigned_in_range 12 (bv_extract 0 12 va)) as Hoff.
  pose proof (bv_unsigned_in_range 44 (bv_extract 10 44 pte)) as Hppn.
  pose proof (bv_unsigned_in_range 35 (bv_extract 19 35 pte)) as Hppn1.
  pose proof (bv_unsigned_in_range 26 (bv_extract 28 26 pte)) as Hppn2.
  pose proof (bv_unsigned_in_range 9 (bv_extract 12 9 va)) as Hvpn0.
  pose proof (bv_unsigned_in_range 18 (bv_extract 12 18 va)) as Hvpn1.
  unfold paddr_valid. apply bool_decide_true.
  change (bv_unsigned (pte_compose_paddr lvl pte va) < bv_modulus 56).
  destruct lvl; unfold pte_compose_paddr, pte_ppn; cbn beta iota zeta.
  all: rewrite Z_to_bv_unsigned, !Z.shiftl_mul_pow2 by lia.
  all: unfold bv_modulus in *; cbn [Z.of_N] in *.
  all: rewrite bv_wrap_small by (unfold bv_modulus; cbn [Z.of_N]; lia); lia.
Qed.

Local Lemma scalar_board_full_fetch_pma_denial pa fetched :
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) fetched =
    sail_rva20s64_pma_regions ->
  paddr_valid pa = true ->
  bv_unsigned pa + 4 < bv_modulus 64 ->
  pma_check_access (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa W2 AccFetch false false = None ->
  sail_fetch_pma_denied fetched pa 4.
Proof.
  intros Htable Hvalid Hnowrap Hsource.
  assert (Hjson : pma_check_access sail_rva20s64_platform pa W4 AccFetch false false = None).
  { destruct (pma_check_access sail_rva20s64_platform pa W4 AccFetch false false)
      as [attrs|] eqn:Hallow; [|reflexivity].
    destruct (ScalarAccessFetchHalfPermissions.scalar_configured_fetch_ram_range
      sail_rva20s64_platform pa W4 eq_refl ltac:(congruence)) as [Hlo Hhi].
    change (bv_unsigned pa + 4 <= 0x100000000) in Hhi.
    pose proof (ScalarAccessBoardFetchPermissions.scalar_board_ram_fetch_pma_allow 0x80000000 0 pa 2
      ltac:(lia) ltac:(lia) Hlo ltac:(lia) Hvalid) as Hhalf.
    change (pma_check_range
      (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
      pa 2 AccFetch false false = None) in Hsource.
    congruence. }
  destruct scalar_configured_pma_regions_agree as (_ & Hregions & _).
  exact (sail_instruction_pma_denial_from_table sail_rva20s64_platform fetched pa 4
    ltac:(now rewrite Htable) ltac:(lia) Hnowrap Hvalid Hjson).
Qed.

Theorem scalar_sail_board_translated_protection_fetch_trap `{FloatOps}
    ram_size sys h s step_no pa walk tlb' :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let pc := hart_pc h in
  let code := exception_code ExcInstrAccessFault in
  let outcome := HTrap false code pc in
  let delegated := (negb (bool_decide (priv = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target_priv := if delegated then ST.Supervisor else ST.Machine in
  let htrap := apply_trap (set_tlb h tlb') false code pc in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  translation_active cs priv = true ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccFetch pc walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  (pmp_check (csr_pmp cs) priv pa W4 AccFetch = false \/
    (ram_size = 0x80000000 /\ pma_check_access cfg pa W2 AccFetch false false = None)) ->
  legalize_epc pc = pc ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    target_priv = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome walk) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_board_boundary sys_final htrap final.
Proof.
  intros board cfg irqs mtime ram rom handle mem bus cs priv pc code outcome delegated vec
    target_priv htrap sys_final Hsize Hboundary HS Hwait Hnone Hpaging Hsatp Hlegal Hpaged
    Halign Hsource Hbus Hdenial HEPC Hsd Hmachine Hvec Hclock.
  assert (Hvalid : paddr_valid pa = true).
  { inversion Hsource as [eff Hbare| | e eff Hactive Hcanon Hhit Hperm | |
      txns lvl pte eff Hactive Hcanon Hmiss Hptw|]; subst pa.
    - change (translation_active cs priv = false) in Hbare. congruence.
    - apply scalar_paged_fetch_physical_address_valid.
    - apply scalar_paged_fetch_physical_address_valid. }
  assert (Hnowrap : bv_unsigned pa + 4 < bv_modulus 64).
  { unfold paddr_valid in Hvalid. apply bool_decide_eq_true_1 in Hvalid.
    change (bv_unsigned pa < 72057594037927936) in Hvalid.
    change (bv_unsigned pa + 4 < 18446744073709551616). lia. }
  assert (Hvirt : is_aligned pc W4 = true).
  { unfold is_aligned. apply bool_decide_true. change (bv_unsigned pc mod 4 = 0).
    rewrite <- Z.rem_mod_nonneg by (pose proof (bv_unsigned_in_range 64 pc); lia). exact Halign. }
  assert (Hphys : Z.rem (bv_unsigned pa) 4 = 0).
  { apply (ScalarAccessTranslatedAlignment.scalar_is_aligned_remainder pa W4).
    eapply translate_addr_direct_success_preserves_alignment; eassumption. }
  eapply (scalar_sail_board_fetch_fault_macro_from_fetch ram_size sys h s step_no walk
    ExcInstrAccessFault (ST.E_Fetch_Access_Fault tt) pc tlb' Hboundary HS Hwait Hnone ScalarAccessFetch);
    try eassumption.
  - intros sampled Hsample Hcache [Hpma Hhtif Hukte Hsse Hpbmt].
    destruct (scalar_source_direct_translation_runs_sail board cfg h sampled rom ram AccFetch
      pc walk pa tlb' Hsample Hcache
      (scalar_paging_registers_from_hart h sampled priv Hsample Hpaging Hsatp)
      Sv39PermFetch (fun _ => Hukte) Hsse Hpbmt
      (scalar_sail_board_ram_pte_reads_paired ram_size 0 cs pc sampled ram Hsize
        (R_hart_pmp _ _ Hsample) Hlegal Hpma Hhtif) Hsource Hbus)
      as (fetched & tv & Htranslate & Hrelated & Hcache' & Hframe).
    pose proof (R_hart_frame_tlb _ _ _ Hsample Hframe) as Hfetched.
    assert (Hfault : fetch_instr_direct cfg h walk (FetchFault ExcInstrAccessFault pc tlb') /\
      exists trace, sail_run handle (Sail.fetch tt)
        (sampled, mem) (ST.F_Error (Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc))
        (fetched, mem) trace /\ sail_exception_outcome
          (Sail.make_instr_exception_context (ST.E_Fetch_Access_Fault tt) pc) = outcome).
    { destruct Hdenial as [Hpmp | [Hsize_full Hpma_source]].
      - exact (scalar_fetch_aligned_pmp_denial board cfg h sampled fetched rom ram pa tlb' walk
          tv Hsample Hfetched Hlegal Halign Hphys Hnowrap Hsource Htranslate Hpmp).
      - assert (Hpma_fetched : sail_fetch_pma_denied fetched pa 4).
        { apply scalar_board_full_fetch_pma_denial; [now rewrite Hframe by discriminate|exact Hvalid|exact Hnowrap|].
          unfold cfg, board in Hpma_source. now rewrite Hsize_full in Hpma_source. }
        exact (scalar_fetch_aligned_early_pma_fault board cfg h sampled fetched rom ram pa tlb' walk
          tv Hsample Hfetched Hlegal Halign Hsource Htranslate (or_intror Hpma_source) Hpma_fetched). }
    destruct Hfault as (Hsource_fetch & trace & Hfetch & _).
    split; [exact Hsource_fetch|]. split; [exact Hbus|].
    exists fetched, trace. exact (conj Hfetch (conj Hrelated (conj Hcache' Hframe))).
  - eapply scalar_direct_success_translation_load_store_trace; exact Hsource.
Qed.
