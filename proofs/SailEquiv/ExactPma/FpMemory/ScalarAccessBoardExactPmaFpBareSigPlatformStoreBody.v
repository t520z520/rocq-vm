(** * Generated bare execution of any admitted SIG platform store *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  HartStateEquiv PmpEquiv Sv39EquivPmpScan ScalarAccessPmaRangeComposition
  ScalarAccessBoardExactPma ScalarAccessExecuteStore ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaCheckedMmioStoreAt ScalarAccessBoardExactPmaSigPlatformStoreAccepted
  ScalarAccessBoardExactPmaClintTranslatedAlignedStoreSuccessVirtual SigEquiv IrqEquivTimerProfile.

From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv FenceEquiv
  ScalarAccessPointerMask ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessBoardExactPma
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreAcceptedFromWalk
  ScalarAccessSetupPmm ScalarAccessExecuteStore ScalarAccessVirtualEntry
  ScalarAccessFpStoreExecution ScalarAccessFpLoadExecution ScalarAccessPmaRangeComposition
  FloatEquiv_Freg IrqEquivTimerProfile BoardMmioTrace ScalarAccessSourceBoardMacro SigEquiv SailBoardInputs ScalarAccessBoardCachePostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBareTranslation ScalarAccessPaging
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreSource ScalarAccessBoardSigHartFrame.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition pa : paddr := scalar_board_sig_platform_write_pa_focused.

Local Lemma sail_sig_bare_aligned_platform_store_accepted va (source : word64)
    sig' cs priv sys pre translated ai ttrans tpage :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  is_aligned va W4 = true ->
  sail_sig_platform_write (sys_sig sys) (zext64 (scalar_store_payload W4 source)) = Some sig' ->
  R_sail_sig (sys_sig sys) translated ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000 ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa translated)) ('b"1") = true ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, mem) false (pre, mem) tpage ->
  exists written trace,
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) 4 (scalar_store_payload W4 source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem) (Values.Ok true) (written, mem) trace /\
    R_sail_sig sig' written /\
    (forall r,
      r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
      r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
      ST.register_lookup r written = ST.register_lookup r translated).
Proof.
  intros mem eff Halign Hword Hsig Hallow Hpriv Hid Hregions Hsupervisor Hpmp Hlegal Htranslate Hpage.
  assert (Hmmio : exists trace, sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 4)
      (translated, mem) true (translated, mem) trace).
  { eexists. unfold Sail.within_mmio_writable, ST.Defs.or_boolM.
    change (Sail.get_config_rvfi tt) with false.
    eapply sail_run_bind with (v := false).
    - unfold Sail.within_clint.
      change (ST.not Sail.plat_have_clint) with false.
      eapply SailRunNext; [reflexivity|]. cbn beta iota zeta. rewrite Hid. constructor.
    - cbn beta iota zeta.
      change (Sail.within_sig (ST.Physaddr pa) 4) with (ST.returnM true).
      eapply sail_run_bind with (v := true); constructor. }
  destruct (scalar_sig_platform_accepted_word_runs (scalar_store_payload W4 source)
    (sys_sig sys) sig' translated Hword Hsig Hsupervisor)
    as (written & tdevice & Hdevice & Hwritten & Hframe).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hdevice) as Hphysical.
  assert (Hwrite : exists trace,
    sail_run handle (Sail.mmio_write (ST.Physaddr pa) 4 (scalar_store_payload W4 source))
      (translated, mem) (Values.Ok true) (written, mem) trace).
  { now exists tdevice. }
  destruct (scalar_exact_board_checked_mmio_store_success_at pa W4 source cs priv sys translated written
    ltac:(reflexivity) ltac:(reflexivity) Hmmio Hregions Hpmp Hlegal Hallow Hwrite)
    as (tea & tchecked & Hea & Hchecked).
  fold eff mem in Hea, Hchecked. rewrite <- Hpriv in Hea, Hchecked.
  destruct (scalar_exact_board_clint_translated_aligned_store_success_run
    pre translated written mem mem va pa W4 source ai false tpage ttrans tea tchecked
    Halign Hpage Htranslate Hea Hchecked) as (trace & Hrun).
  exists written, trace. exact (conj Hrun (conj Hwritten Hframe)).
Qed.

Theorem scalar_exact_board_bare_aligned_sig_platform_fsw_body h sys imm rs src sig :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let pa := scalar_board_sig_platform_write_pa_focused in
  let value := read_freg h src in
  let txn := (BusStore pa W4 (zext64 (scalar_store_payload W4 value)), BusOk (Z_to_bv 64 0)) in
  let post := BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys)
    sig in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  va = pa ->
  sail_sig_platform_write (sys_sig sys) (zext64 (scalar_store_payload W4 value)) = Some sig ->
  translation_active cs eff = false ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  scalar_source_single_hart sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  forall entry,
    R_hart h entry ->
    R_sail_board_devices sys entry ->
    R_scalar_direct_translation_cache tlb entry ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa entry)) ('b"1") = true ->
    scalar_pmm_disabled entry eff ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    exists written trace,
      sail_run handle (Sail.execute (scalar_sail_fp_store Fp32 imm rs src))
        (entry, mem) Sail.RETIRE_SUCCESS (written, mem) trace /\
      R_hart (set_tlb h tlb) written /\
      R_sail_board_devices post written /\
      R_scalar_direct_translation_cache tlb written /\
      (forall r, r <> sail_tlb_reg ->
        r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
        r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
        ST.register_lookup r written = ST.register_lookup r entry) /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W4 (word_to_le_bytes W4 value)
        [txn] (StoreOk [] tlb) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys post /\
      board_mmio_trace board [txn] = [txn].
Proof.
  intros board cfg handle cs priv tlb eff va pa value txn post mem Hva Hword Hbare
    Hallow Hsingle Hpaging Hsatp Hstatus Hlegal entry Hhart Hdevices Hcache HS Hpmm Hhartid Hcontrols.
  pose proof (scalar_paging_registers_from_hart h entry eff Hhart Hpaging Hsatp) as Hregisters.
  destruct (sail_scalar_access_setup_from_pmm_profile board h entry mem true W4 rs imm
    Hhart Hstatus Hregisters HS Hpmm) as (t_info & t_addr & t_paging & Hinfo & Haddr & Hpage).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (entry, mem) (translation_active cs eff) (entry, mem) t_paging) in Hpage.
  rewrite Hbare in Hpage.
  destruct (sail_scalar_translate_bare board cs eff va (ST.Store ST.Data) entry mem
    Hregisters Hbare eq_refl) as (ttranslation & Htranslation).
  assert (Htranslate_run : sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (entry, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (entry, mem) ttranslation).
  { rewrite <- Hva. exact Htranslation. }
  assert (Halign : is_aligned va W4 = true) by (rewrite Hva; reflexivity).
  destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
  destruct (sail_sig_bare_aligned_platform_store_accepted va value sig cs priv sys entry entry ai
    ttranslation t_paging Halign Hword (sail_board_signals_agree _ _ Hdevices) Hallow eq_refl
    Hhartid Hpma HS (R_hart_pmp _ _ Hhart) Hlegal Htranslate_run Hpage)
    as (written & t_write & Hwrite & Hsig & Hwrite_frame).
  assert (Hwritten_cache : R_scalar_direct_translation_cache tlb written).
  { eapply scalar_direct_cache_lookup_frame; [apply Hwrite_frame; discriminate | exact Hcache]. }
  assert (Hrelated : R_hart (set_tlb h tlb) written).
  { replace (set_tlb h tlb) with h by (unfold tlb; destruct h; reflexivity).
    exact (R_hart_frame_sig _ _ _ Hhart Hwrite_frame). }
  assert (Hdevices' : R_sail_board_devices post written).
  { constructor.
    - destruct Hdevices as [[Hmsip Hcmp Htime] _].
      constructor; rewrite Hwrite_frame by discriminate; assumption.
    - exact Hsig. }
  assert (Htranslate : translate_addr_direct cfg cs tlb priv AccStore va [] (TransOk pa tlb)).
  { rewrite Hva. now apply TransDirect_Bare. }
  pose proof (scalar_exact_board_translated_aligned_sig_platform_store_source va value cs priv
    tlb tlb [] sys Halign Htranslate (BusTxns_Nil _ _) Hsingle Hallow) as Hsource.
  cbv beta iota zeta in Hsource. fold pa value in Hsource.
  rewrite Hword in Hsource.
  destruct Hsource as (Hstore & Hroute & Hproject).
  assert (Hexpl : sail_run handle
    (Sail.vmem_write_explicit (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) 4
      (scalar_store_payload W4 value) (ST.Store ST.Data) ai false false false)
    (entry, mem) (Values.Ok true) (written, mem) (t_addr ++ t_write)).
  { eapply sail_vmem_write_explicit_success;
      [intros T e [regs physical]; reflexivity | exact Haddr | exact Hwrite]. }
  assert (Hvirt : sail_run handle
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) 4
      (scalar_store_payload W4 value) (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Ok true) (written, mem) (t_info ++ (t_addr ++ t_write))).
  { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo | exact Hexpl]. }
  destruct (fp_rF_bits_runs reject_effects entry src) as (t_read & Hread).
  pose proof (R_hart_freg _ _ src Hhart) as Hfreg.
  change (value = sail_fread2 entry src) in Hfreg.
  rewrite <- Hfreg in Hread.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hread) as Hfread.
  assert (Hexec : exists trace,
    sail_run handle (Sail.execute (scalar_sail_fp_store Fp32 imm rs src))
      (entry, mem) Sail.RETIRE_SUCCESS (written, mem) trace).
  { eexists.
    cbn [scalar_sail_fp_store Sail.execute Sail.execute_STORE_FP].
    eapply sail_run_bind; [apply assert_true_run |].
    cbn beta. eapply sail_run_bind; [exact Hfread |].
    cbn beta zeta. eapply sail_run_bind; [exact Hvirt | constructor]. }
  destruct Hexec as [trace Hexecute].
  exists written, trace.
  exact (conj Hexecute (conj Hrelated (conj Hdevices' (conj Hwritten_cache (conj (fun r _ => Hwrite_frame r)
    (conj Hstore (conj Hroute Hproject))))))).
Qed.
