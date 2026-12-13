(** * Source-driven compressed W8 SIG store with a possible prefix device write *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs ClintEquiv_Profile ClockBridge PCBridge
  HartStateEquiv SigEquiv ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaSourceRvcFpWrittenDevicesStoreFault
  ScalarAccessBoardExactPmaTranslatedSigPlatformSplitStoreFromWalk ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessSetupPmm ScalarAccessPaging ScalarAccessVirtualEntry ScalarAccessExecuteStore
  ScalarAccessFpStoreExecution ScalarAccessBoardExactPmaFp64VirtualWriteFaultExecute
  ScalarAccessOrdinaryTrapHandler SailEarlyReturn MacroSchedule ScalarAccessBoardCachePostlude
  BoundaryOutcomeAgreement ScalarAccessBoardMisaProfile SeqMacroOutcome FenceEquiv SailIrqUpdate ScalarPagingProfilePreservation PmpEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_source_rvc_fp_sig_platform_split_store_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace
    (half : word16) txns tlb ic rs src (imm : bv 12) walk tlb_data :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let pa := scalar_board_sig_platform_write_pa_focused in
  let value := read_freg h src in
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  hart_wait h = false ->
  select_pending_interrupt cs priv (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  fp_enabled cs = true ->
  fetch_instr_direct cfg h txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
  bus_txns_step ram_bus txns (sys_ram sys) (sys_ram sys) ->
  decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
  bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore = true ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros cs priv eff va pa value Hmachine Hexit Htick Hwait Hnone Hfs Hfetch Hbus Hdecode
    Htranslation Hwalk Hallow Hafter Hrun.
  pose proof Hmachine as [(Hreach & Hcoherent & Hboundary) HpmmM].
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & _).
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  set (update := sail_sig_platform_write (sys_sig sys) (zext64 (scalar_store_payload W4 value))).
  set (fault_va := match update with Some _ => bv_add_Z va 4 | None => va end).
  set (written := match update with
    | Some sig => BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
        (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) sig
    | None => sys
    end).
  eapply (scalar_exact_board_source_rvc_fp_store_fault_from_written_devices
    initial_ram disk sectors i sys h s waiting final final_mem trace half txns tlb ic rs src imm
    ExcStoreAccessFault fault_va written
    Hmachine Hexit Htick Hwait Hnone Hfs Hfetch Hbus Hdecode); [| |exact Hrun].
  - unfold written. destruct update; [reflexivity|destruct sys; reflexivity].
  - intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hsig Hhartid.
    assert (Hdevices : R_sail_board_devices sys entry) by (constructor; assumption).
    destruct (scalar_exact_board_sig_platform_split_store_from_walk va value postfetch entry
      tlb_data walk sys Hdevices HS Htranslation Hwalk Hsingle Hallow Hafter
      Hentry Hcache Hpaging Hsatp Hentrycontrols Hhartid Hpmp)
      as (translated & body & ttrans & t_store & _ & _ & Hcache' & Hframe & Hwrite
        & Hrelated & Hwritten & Hsigframe & Hstore & Hbusroute & _).
    assert (Hdata_cache : R_scalar_direct_translation_cache tlb_data body).
    { exact (scalar_direct_cache_lookup_frame _ _ _
        (Hsigframe sail_tlb_reg ltac:(discriminate) ltac:(discriminate)
          ltac:(discriminate) ltac:(discriminate)) Hcache'). }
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
    destruct Hwritten as [Hclint' Hsig'].
    eexists body, tlb_data, (ST.E_SAMO_Access_Fault tt), _, tr.
    split; [constructor|].
    split; [exact Hstore|]. split; [exact Hbusroute|].
    split; [exact Hrelated|]. split; [exact Hdata_cache|].
    split; [exact Hclint'|]. split; [exact Hsig'|].
    split; [intros r Htlb _ _ _ Hssip Hmsip Hseip Hmeip;
      rewrite Hsigframe by assumption; exact (Hframe r Htlb)|].
    exact Hexec.
Qed.
