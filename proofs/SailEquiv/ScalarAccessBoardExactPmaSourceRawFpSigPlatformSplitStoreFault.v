(** * Source-driven raw FSD with a low SIG write and a high fault *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs ClintEquiv_Profile ClockBridge PCBridge
  ScalarAccessSourceBoardMacro
  HartStateEquiv SigEquiv ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchCoherence
  ICacheBoundary
  ScalarAccessUpdateMip IrqEquivUpdateFull ScalarAccessPointerMask
  ScalarAccessRawFpMemoryEncoding ScalarAccessFpStoreExecution
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitStoreFromWalk ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessSetupPmm ScalarAccessPaging ScalarAccessVirtualEntry ScalarAccessExecuteStore
  ScalarAccessFpStoreExecution ScalarAccessBoardExactPmaFp64VirtualWriteFaultExecute
  ScalarAccessOrdinaryTrapHandler SailEarlyReturn MacroSchedule ScalarAccessBoardCachePostlude
  BoundaryOutcomeAgreement ScalarAccessBoardMisaProfile SeqMacroOutcome FenceEquiv SailIrqUpdate ScalarPagingProfilePreservation PmpEquiv.
From RocqVMProofs.SailEquiv Require ScalarAccessBoardExactPmaRawFpRoutedWrittenDevicesFault.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_source_raw_fp_sig_platform_split_store_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace
    (raw : bv 32) txns tlb ic walk tlb_data fetched t_fetch :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let rs := bv_extract 15 5 raw in
  let src := bv_extract 20 5 raw in
  let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let pa := scalar_board_sig_platform_write_pa_focused in
  let value := read_freg h src in
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  hart_wait h = false ->
  select_pending_interrupt cs priv (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  fp_enabled cs = true ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bv_extract 0 7 raw = Z_to_bv 7 0x27 ->
  bv_extract 12 3 raw = scalar_fp_mem_funct3 Fp64 ->
  bus_txns_step ram_bus txns (sys_ram sys) (sys_ram sys) ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    (sys_rom sys) (sys_ram sys) txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb fetched t_fetch ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
  bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = true ->
  (exists sig, sail_sig_platform_write (sys_sig sys)
    (zext64 (scalar_store_payload W4 value)) = Some sig) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros cs priv eff rs src imm va pa value Hmachine Hexit Htick Hwait Hnone Hfs
    Hfetch Hopcode Hwidth Hbus Hmatch Htranslation Hwalk Hallow Hafter Hupdate Hrun.
  destruct Hmachine as [(Hreach & Hcoherent & Hboundary) HpmmM].
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  pose proof (Hpmm eff (fun _ => HpmmM)) as Heffective_pmm.
  destruct Hupdate as [sig_written Hsig_update].
  set (update := sail_sig_platform_write (sys_sig sys) (zext64 (scalar_store_payload W4 value))).
  assert (Hupdate' : update = Some sig_written) by exact Hsig_update.
  unfold update in Hupdate'.
  set (fault_va := bv_add_Z va 4).
  set (written := BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
      (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) sig_written).
  set (data_shape := fun (_ : list BusTxn) => True).
  assert (Hcallback : forall entry,
    let postfetch := set_icache (set_tlb h tlb) ic in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    scalar_pmm_disabled entry eff ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry))
      (MachineWord.N_to_word 1 1) = true ->
    R_clint_hart_zero (sys_clint sys) entry ->
    R_sail_sig (sys_sig sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tlb2 exception data_txns t_read,
      data_shape data_txns /\
      scalar_address_exception ExcStoreAccessFault exception /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
        (word_to_le_bytes W8 value) data_txns
        (StoreFault ExcStoreAccessFault fault_va [] tlb2) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_txns sys written /\
      R_hart (set_tlb postfetch tlb2) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      R_clint_hart_zero (sys_clint written) body /\
      R_sail_sig (sys_sig written) body /\
      (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
        r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
        r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
        ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
        (entry, board_memory sys)
        (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception fault_va, sail_pc body)) (ST.Virtaddr va))
        (body, board_memory sys) t_read).
  { intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hsig Hhartid.
    assert (Hdevices : R_sail_board_devices sys entry) by (constructor; assumption).
    destruct (scalar_exact_board_sig_platform_split_store_from_walk va value postfetch entry
      tlb_data walk sys Hdevices HS Htranslation Hwalk Hsingle Hallow Hafter
      Hentry Hcache Hpaging Hsatp Hentrycontrols Hhartid Hpmp)
      as (translated & body & ttrans & t_store & _ & _ & Hcache' & Hframe & Hwrite
        & Hrelated & Hwritten & Hsigframe & Hstore & Hbusroute & _).
    rewrite Hupdate' in Hwrite, Hstore, Hbusroute, Hwritten.
    assert (Hdata_cache : R_scalar_direct_translation_cache tlb_data body).
    { exact (scalar_direct_cache_lookup_frame _ _ _
        (Hsigframe sail_tlb_reg ltac:(discriminate) ltac:(discriminate)
          ltac:(discriminate) ltac:(discriminate)) Hcache'). }
    destruct Hwritten as [Hclint' Hsig'].
    set (mem := board_memory sys).
    pose proof (scalar_paging_registers_from_hart postfetch entry eff Hentry Hpaging Hsatp) as Hregisters.
    destruct (sail_scalar_access_setup_from_pmm_profile board postfetch entry mem true W8 rs imm
      Hentry Hstatus Hregisters HS Hpmm') as (t_info & t_addr & _ & Hinfo & Haddr & _).
    set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
    assert (Hno_extra : forall T (error : ST.exception) st, handle T (SI.ExtraOutcome error) st = None).
    { intros T error [regs memory]. reflexivity. }
    set (error := ST.Trap (ST.register_lookup sail_priv_reg body,
      scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc body)).
    change (sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 value)
        (ST.Store ST.Data) ai false false false)
      (entry, mem) (Values.Err error) (body, mem) t_store) in Hwrite.
    set (data_txns := walk ++
      (BusStore pa W4 (zext64 (scalar_store_payload W4 value)),
        BusOk (Z_to_bv 64 0)) ::
      [(BusStore (bv_add_Z pa 4) W4
          (le_bytes_to_word64 (skipn 4 (word_to_le_bytes W8 value))), BusFault)]).
    change (store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
      (word_to_le_bytes W8 value) data_txns
      (StoreFault ExcStoreAccessFault fault_va [] tlb_data)) in Hstore.
    change (bus_txns_step (bus_route_step board (MasterHart 0)) data_txns sys written) in Hbusroute.
    pose proof (sail_vmem_write_explicit_fault handle Hno_extra (ST.Regidx rs)
      (@Sail.sign_extend' 12 64 imm) 8 ai (ST.Virtaddr va)
      (scalar_store_payload W8 value) error
      (entry, mem) (entry, mem) (body, mem) t_addr t_store Haddr Hwrite) as Hexplicit.
    assert (Hvirtual : sail_run handle
      (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) 8
        (scalar_store_payload W8 value) (ST.Store ST.Data) false false false)
      (entry, mem) (Values.Err (Sail.with_excinst_offset error (ST.Virtaddr va)))
      (body, mem) (t_info ++ t_addr ++ t_store)).
    { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
      cbn beta. exact Hexplicit. }
    destruct (scalar_exact_board_fp64_execute_from_virtual_write_fault
      postfetch entry body mem mem rs src imm _ _ Hentry Hvirtual) as (tr & Hexec).
    exists body, tlb_data, (ST.E_SAMO_Access_Fault tt), data_txns, tr.
    split; [exact I|]. split; [constructor|].
    split; [exact Hstore|]. split; [exact Hbusroute|].
    split; [exact Hrelated|]. split; [exact Hdata_cache|].
    split; [exact Hclint'|]. split; [exact Hsig'|].
    split; [intros r Htlb _ _ _ Hssip Hmsip Hseip Hmeip;
      rewrite Hsigframe by assumption; exact (Hframe r Htlb)|].
    exact Hexec. }
  destruct (@ScalarAccessBoardExactPmaRawFpRoutedWrittenDevicesFault.scalar_exact_board_raw_fp_store_from_routed_written_devices_fault SailFloatOps
    sys h s (input_step_no i) raw Fp64 ExcStoreAccessFault fault_va
    (sys_clint written) (sys_sig written) data_shape tlb ic txns fetched t_fetch
    waiting final final_mem trace
    Hopcode Hwidth Hfs Hboundary Hwait Hnone Hmatch Heffective_pmm
    ltac:(intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hsig Hhartid;
      destruct (Hcallback entry Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hsig Hhartid)
        as (body & tlb2 & exception & data_txns & tr & Hproof);
      exists body, tlb2, exception, data_txns, tr; exact Hproof)
    Hepc Hsd (fun _ => conj (fun _ => Hgva) (Hvec (exception_code ExcStoreAccessFault))) Hfixed)
    as (trapped & data_txns & Hobserved & Hdata & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped written (sys_ram sys))).
  set (obs := mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault_va)
    (txns ++ data_txns)).
  exists sys_final, trapped, obs.
  split; [exact Hmem|].
  split.
  - split.
    + split.
      * destruct Hclocked as [[Hpath _ _] _].
        eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact].
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
        rewrite Hic.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent (proj1 Hmatch) Hbus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * right. exists written. exact Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Definition scalar_exact_board_source_raw_fp_sig_platform_split_store_fault_case sys h s : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists raw txns tlb ic walk tlb_data fetched t_fetch,
    fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
    bv_extract 12 3 raw = scalar_fp_mem_funct3 Fp64 /\
    bus_txns_step ram_bus txns (sys_ram sys) (sys_ram sys) /\
    scalar_exact_board_fetch_match h
      (sample_retirement_state (sail_mip_before_callback s))
      (sys_rom sys) (sys_ram sys) txns (FetchOk 4 raw (decode32 raw) tlb ic)
      (ST.F_Base raw) tlb fetched t_fetch /\
    let cs := hart_csr h in
    let priv := hart_priv h in
    let rs := bv_extract 15 5 raw in
    let src := bv_extract 20 5 raw in
    let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
    let va := bv_add (read_xreg h rs) (sext64 imm) in
    let pa := scalar_board_sig_platform_write_pa_focused in
    let value := read_freg h src in
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) /\
    bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
    pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa W4 AccStore = true /\
    pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) (bv_add_Z pa 4) W4 AccStore = true /\
    exists sig_written,
      sail_sig_platform_write (sys_sig sys) (zext64 (scalar_store_payload W4 value)) = Some sig_written.

Definition scalar_exact_board_source_raw_fp_sig_platform_split_store_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_sig_platform_split_store_fault_case sys h s.

Theorem scalar_exact_board_source_raw_fp_sig_platform_split_store_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_sig_platform_split_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hcase) Hrun.
  pose proof (Hcase sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) as Hsource.
  destruct Hsource as (Hwait & Hnone & Hfs & raw & txns & tlb & ic & walk & tlb_data & fetched & t_fetch
    & Hfetch & Hopcode & Hwidth & Hbus & Hmatch & Htranslation & Hwalk & Hallow & Hsecond & Hupdate).
  exact (scalar_exact_board_source_raw_fp_sig_platform_split_store_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace
    raw txns tlb ic walk tlb_data fetched t_fetch
    Hmachine Hexit Htick Hwait Hnone Hfs Hfetch Hopcode Hwidth Hbus Hmatch
    Htranslation Hwalk Hallow Hsecond Hupdate Hrun).
Qed.
