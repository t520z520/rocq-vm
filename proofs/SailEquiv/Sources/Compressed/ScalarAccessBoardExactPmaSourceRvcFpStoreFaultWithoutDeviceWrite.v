(** * Source-driven compressed W8 store access fault preserving devices *)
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
  ScalarAccessSetupPmm ScalarAccessPaging ScalarAccessVirtualEntry ScalarAccessExecuteStore
  ScalarAccessFpStoreExecution ScalarAccessBoardExactPmaFp64VirtualWriteFaultExecute
  ScalarAccessOrdinaryTrapHandler SailEarlyReturn MacroSchedule
  BoundaryOutcomeAgreement ScalarAccessBoardMisaProfile SeqMacroOutcome FenceEquiv SailIrqUpdate ScalarPagingProfilePreservation PmpEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_source_rvc_fp_store_access_fault_without_device_write
    initial_ram disk sectors i sys h s waiting final final_mem trace
    (half : word16) txns tlb ic rs src (imm : bv 12) fault_va tlb_data :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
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
  (forall entry,
    let postfetch := set_icache (set_tlb h tlb) ic in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body data_trace trace,
      R_hart (set_tlb postfetch tlb_data) body /\
      R_scalar_direct_translation_cache tlb_data body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle
        (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 value)
          (ST.Store ST.Data) {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
            ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} false false false)
        (entry, board_memory sys)
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc body)))
        (body, board_memory sys) trace /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
        (word_to_le_bytes W8 value) data_trace (StoreFault ExcStoreAccessFault fault_va [] tlb_data) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros cs priv eff va value Hmachine Hexit Htick Hwait Hnone Hfs Hfetch Hbus Hdecode
    Haddressed Hrun.
  pose proof Hmachine as [(Hreach & Hcoherent & Hboundary) HpmmM].
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & _).
  eapply (scalar_exact_board_source_rvc_fp_store_fault_from_written_devices
    initial_ram disk sectors i sys h s waiting final final_mem trace half txns tlb ic rs src imm
    ExcStoreAccessFault fault_va sys
    Hmachine Hexit Htick Hwait Hnone Hfs Hfetch Hbus Hdecode); [| |exact Hrun].
  - destruct sys; reflexivity.
  - intros entry postfetch Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hsig Hhartid.
    destruct (Haddressed entry Hentry Hcache Hentrycontrols Hhartid)
      as (body & data_trace & t_store & Hrelated & Hdata_cache & Hframe & Hwrite & Hstore & Hbusroute).
    destruct Hclint as [Hmsip Hmtimecmp Hmtime].
    assert (Hclint' : R_clint_hart_zero (sys_clint sys) body).
    { constructor; rewrite Hframe by discriminate; assumption. }
    assert (Hsig' : R_sail_sig (sys_sig sys) body).
    { unfold R_sail_sig in *. rewrite !Hframe by discriminate. exact Hsig. }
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
    exists body, tlb_data, (ST.E_SAMO_Access_Fault tt), data_trace, tr.
    split; [constructor|].
    split; [exact Hstore|]. split; [exact Hbusroute|].
    split; [exact Hrelated|]. split; [exact Hdata_cache|].
    split; [exact Hclint'|]. split; [exact Hsig'|].
    split; [intros r Htlb _ _ _ _ _ _ _; exact (Hframe r Htlb)|].
    exact Hexec.
Qed.
