(** * Generated aligned FSW to the SIG platform register *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv FenceEquiv
  ScalarAccessPointerMask ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessBoardExactPma
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreAcceptedFromWalk
  ScalarAccessSetupPmm ScalarAccessExecuteStore ScalarAccessVirtualEntry
  ScalarAccessFpStoreExecution ScalarAccessFpLoadExecution ScalarAccessPmaRangeComposition
  FloatEquiv_Freg IrqEquivTimerProfile BoardMmioTrace ScalarAccessSourceBoardMacro SigEquiv SailBoardInputs ScalarAccessBoardCachePostlude.

Import ListNotations.
Open Scope Z_scope.


Theorem scalar_exact_board_translated_aligned_sig_platform_fsw_body h sys imm rs src sig walk tlb' :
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
  is_aligned va W4 = true ->
  sail_sig_platform_write (sys_sig sys) (zext64 (scalar_store_payload W4 value)) = Some sig ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  scalar_source_single_hart sys ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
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
      R_hart (set_tlb h tlb') written /\
      R_sail_board_devices post written /\
      R_scalar_direct_translation_cache tlb' written /\
      (forall r, r <> sail_tlb_reg ->
        r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
        r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
        ST.register_lookup r written = ST.register_lookup r entry) /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W4 (word_to_le_bytes W4 value)
        (walk ++ [txn]) (StoreOk [] tlb') /\
      bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ [txn]) sys post /\
      board_mmio_trace board (walk ++ [txn]) = [txn].
Proof.
  intros board cfg handle cs priv tlb eff va pa value txn post mem Halign Hword Hactive Hsource
    Hallow Hsingle Hram Hpaging Hsatp Hstatus Hlegal entry Hhart Hdevices Hcache HS Hpmm Hhartid Hcontrols.
  destruct (scalar_exact_board_translated_aligned_sig_platform_store_accepted_from_walk
    va value sig h entry tlb' walk sys Halign Hword Hdevices HS Hactive Hsource Hram Hsingle
    Hallow Hhart Hcache Hpaging Hsatp Hcontrols Hhartid Hlegal)
    as (translated & written & t_walk & t_write & _ & _ & Hcache' & Htranslation_frame & Hwrite &
      Hrelated & Hdevices' & Hwrite_frame & Hstore & Hroute & Hproject).
  assert (Hframe : forall r, r <> sail_tlb_reg ->
    r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
    r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
    ST.register_lookup r written = ST.register_lookup r entry).
  { intros r Htlb Hssip Hmsip Hseip Hmeip.
    rewrite Hwrite_frame by assumption. now apply Htranslation_frame. }
  assert (Hwritten_cache : R_scalar_direct_translation_cache tlb' written).
  { eapply scalar_direct_cache_lookup_frame; [apply Hwrite_frame; discriminate | exact Hcache']. }
  pose proof (scalar_paging_registers_from_hart h entry eff Hhart Hpaging Hsatp) as Hregisters.
  destruct (sail_scalar_access_setup_from_pmm_profile board h entry mem true W4 rs imm
    Hhart Hstatus Hregisters HS Hpmm) as (t_info & t_addr & t_paging & Hinfo & Haddr & _).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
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
  exact (conj Hexecute (conj Hrelated (conj Hdevices' (conj Hwritten_cache (conj Hframe
    (conj Hstore (conj Hroute Hproject))))))).
Qed.
