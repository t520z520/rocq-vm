(** Raw FSW source replay for a translated misaligned CLINT store fault. *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv PCBridge
  IrqEquivTimerProfile IrqEquivUpdateFull FenceEquiv MacroSchedule ICacheBoundary SeqMacroOutcome
  BoundaryOutcomeAgreement ScalarAccessSourceRamTrace
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

From Stdlib Require Import Lia.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls SailRunDeterminism
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBaseAluSchedule
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaFetchCoherence SailMacroOutcome.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedFpAlignedLoad
  ScalarAccessFpLoadExecution ScalarAccessRawFpMemoryEncoding ScalarPagingProfilePreservation
  SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetch ICacheBoundary.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveFetchInstructionBits
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaObservedRvcFpRoutedWrittenClintFault
  ScalarAccessFpStoreExecution ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaFp32VirtualWriteFaultExecute
  ScalarAccessSetupPmm ScalarAccessVirtualEntry ScalarAccessBoardMisaProfile
  ScalarAccessWriteRangeSource SailEarlyReturn
  ClintEquiv_Profile PmpEquiv
  ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardMachinePmmFramedChain.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaBareMisalignedClintStoreFaultBody
  ScalarAccessBoardExactPmaSourceRvcFpWrittenDevicesStoreFault
  ScalarAccessBoardExactPmaBareFpStoreWriteAddrExecute SigEquiv.

Import ListNotations.
From RocqVMProofs.SailEquiv Require Import PmpEquiv ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect ScalarAccessDirectTranslationCache MemComposition.
From RocqVM.ISA Require Import PMP.

Open Scope Z_scope.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder SailIrqUpdate.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaKnownCompressedSourceFetchMatch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaSourceRawFpWrittenDevicesStoreFault ScalarAccessRawFpMemoryEncoding
  ScalarAccessBoardExactPmaFp32VirtualWriteFaultExecute
  ScalarAccessBoardExactPmaClintTranslatedMisalignedW4SingletonStoreBody
  ScalarAccessBoardExactPmaFp32VirtualWriteFaultExecute ScalarAccessExecuteStore.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_translated_w4_misaligned_clint_store_fault_case sys h : Prop :=
    hart_wait h = false /\
    select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None /\
    fp_enabled (hart_csr h) = true /\
    exists raw fetch_txns tlb ic pa walk final_tlb,
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
      bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
      bv_extract 12 3 raw = scalar_fp_mem_funct3 Fp32 /\
      let rs := bv_extract 15 5 raw in
      let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccStore in
      is_aligned va W4 = false /\
      translation_active cs eff = true /\
      scalar_virtual_ranges true va W4 = [(va, 4%nat)] /\
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) /\
      bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
      scalar_clint_window pa 4.

Definition scalar_exact_board_source_raw_fp_translated_w4_misaligned_clint_store_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_translated_w4_misaligned_clint_store_fault_case sys h.

Theorem scalar_exact_board_source_raw_fp_translated_w4_misaligned_clint_store_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_translated_w4_misaligned_clint_store_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick
    (Hwait & Hnone & Hfs & raw & txns & tlb & ic & pa & walk & final_tlb
      & Hfetch & Hbus & Hopcode & Hwidth & Hva & Hactive & Hplan & Htranslation & Hwalk & Hwindow) Hrun.
  destruct (proj1 Hmachine) as (Hreach & _ & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & _).
  set (rs := bv_extract 15 5 raw).
  set (src := bv_extract 20 5 raw).
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)).
  set (postfetch := set_icache (set_tlb h tlb) ic).
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (value := read_freg h src).
  set (eff := effective_priv (hart_csr h) (hart_priv h) AccStore).
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  destruct (scalar_exact_board_clint_translated_misaligned_w4_singleton_store_body
    va pa value postfetch final_tlb walk sys Hwindow Hva Hactive Hplan Htranslation Hwalk
    Hsingle Hpaging Hsatp Hpmp) as (fault_va & written & Hwritten & Haddressed).
  assert (Hsig_written : sys_sig written = sys_sig sys).
  { rewrite Hwritten at 1. reflexivity. }
  assert (Hwritten' : written = BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (sys_clint written) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig written)).
  { now rewrite Hsig_written. }
  eapply (scalar_exact_board_source_raw_fp_store_fault_from_written_devices
    initial_ram disk sectors i sys h s waiting final final_mem trace
    raw Fp32 txns tlb ic ExcStoreAccessFault fault_va written (fun data => exists suffix, data = walk ++ suffix)
    Hmachine Hexit Htick Hwait Hnone Hfs Hfetch Hbus Hopcode Hwidth Hwritten');
    [|exact Hrun].
  intros entry fetched Hentry Hcache Hcontrols Hpmm HS Hclint Hsig Hid.
  destruct (Haddressed entry Hentry Hclint Hcache Hcontrols Hid)
    as (body & t_store & suffix & Hrelated & Hcache' & Hclint' & Hframe & Hstore & Hroute & Hwrite).
  set (exception := ST.E_SAMO_Access_Fault tt).
  set (mem := board_memory sys).
  pose proof (scalar_paging_registers_from_hart fetched entry eff Hentry Hpaging Hsatp) as Hregisters.
  destruct (sail_scalar_access_setup_from_pmm_profile board fetched entry mem true W4 rs imm
    Hentry Hstatus Hregisters HS Hpmm) as (t_info & t_addr & _ & Hinfo & Haddr & _).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hno_extra : forall T (error : ST.exception) st, handle T (SI.ExtraOutcome error) st = None).
  { intros T error [regs memory]. reflexivity. }
  set (error := ST.Trap (ST.register_lookup sail_priv_reg body,
    scalar_address_exception_context exception fault_va, sail_pc body)).
  pose proof (sail_vmem_write_explicit_fault handle Hno_extra (ST.Regidx rs)
    (@Sail.sign_extend' 12 64 imm) 4 ai (ST.Virtaddr va)
    (scalar_store_payload W4 value) error
    (entry, mem) (entry, mem) (body, mem) t_addr t_store Haddr Hwrite) as Hexplicit.
  assert (Hvirtual : sail_run handle
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) 4
      (scalar_store_payload W4 value) (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Err (Sail.with_excinst_offset error (ST.Virtaddr va)))
    (body, mem) (t_info ++ t_addr ++ t_store)).
  { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
    cbn beta. exact Hexplicit. }
  destruct (scalar_exact_board_fp32_execute_from_virtual_write_fault
    fetched entry body mem mem rs src imm _ _ Hentry Hvirtual) as (tr & Hexec).
  exists body, final_tlb, exception, (walk ++ suffix), tr.
  split; [now exists suffix|]. split; [constructor|].
  refine (conj Hstore (conj Hroute (conj Hrelated (conj Hcache' (conj Hclint' _))))).
  split.
  - rewrite Hsig_written. unfold R_sail_sig in *. now rewrite !Hframe by discriminate.
  - split; [intros; apply Hframe; assumption|exact Hexec].
Qed.

Theorem scalar_exact_board_source_raw_fp_translated_w4_misaligned_clint_store_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_translated_w4_misaligned_clint_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_fp_translated_w4_misaligned_clint_store_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.
