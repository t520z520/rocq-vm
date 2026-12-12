(** * Source-driven fault replay of a bare, misaligned CLINT store *)
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcFpEnabledDecode.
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
  ScalarAccessBoardExactPmaFp64VirtualWriteFaultExecute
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
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_rvc_fp_bare_misaligned_clint_store_fault_case sys h : Prop :=
    hart_wait h = false /\
    select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None /\
    fp_enabled (hart_csr h) = true /\
    exists half fetch_txns tlb ic rs src (imm : bv 12),
      fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
      bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
      decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccStore in
      is_aligned va W8 = false /\
      translation_active cs eff = false /\
      scalar_clint_window va 8.

Definition scalar_exact_board_source_rvc_fp_bare_misaligned_clint_store_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_rvc_fp_bare_misaligned_clint_store_fault_case sys h.

Theorem scalar_exact_board_source_rvc_fp_bare_misaligned_clint_store_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_rvc_fp_bare_misaligned_clint_store_fault_case sys h ->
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
    (Hwait & Hnone & Hfs & half & txns & tlb & ic & rs & src & imm
      & Hfetch & Hbus & Hdecode & Halign & Hbare & Hwindow) Hrun.
  destruct (proj1 Hmachine) as (Hreach & _ & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & _).
  set (postfetch := set_icache (set_tlb h tlb) ic).
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (value := read_freg h src).
  set (eff := effective_priv (hart_csr h) (hart_priv h) AccStore).
  destruct (scalar_exact_board_bare_misaligned_clint_store_fault_body
    va value postfetch sys Hwindow Halign Hbare Hpaging Hsatp Hpmp)
    as (fault & written & Hwritten & Hsig_written & Haddressed).
  eapply (scalar_exact_board_source_rvc_fp_store_fault_from_written_devices
    initial_ram disk sectors i sys h s waiting final final_mem trace
    half txns tlb ic rs src imm ExcStoreAccessFault fault written
    Hmachine Hexit Htick Hwait Hnone Hfs Hfetch Hbus Hdecode Hwritten);
    [|exact Hrun].
  intros entry fetched Hentry Hcache Hcontrols Hpmm HS Hclint Hsig Hid.
  pose proof (scalar_exact_board_sv39_pma _ _ Hcontrols) as Hpma.
  destruct (Haddressed entry Hentry Hclint Hcache Hpma Hid)
    as (body & t_write & data & Hstore & Hroute & Hrelated & Hcache'
      & Hclint' & Hframe & Hwrite).
  pose proof (scalar_paging_registers_from_hart fetched entry eff Hentry Hpaging Hsatp)
    as Hregisters.
  destruct (sail_scalar_access_setup_from_pmm_profile board fetched entry (board_memory sys)
    true W8 rs imm Hentry Hstatus Hregisters HS Hpmm)
    as (t_info & t_addr & _ & Hinfo & Haddr & _).
  destruct (scalar_exact_board_bare_fp64_execute_from_write_addr_fault fetched entry body
    (board_memory sys) (board_memory sys) rs src imm va fault
    t_info t_addr t_write Hentry Hinfo Haddr Hwrite) as (tr & Hexec).
  exists body, tlb, (ST.E_SAMO_Access_Fault tt), data, tr.
  split; [constructor|].
  refine (conj Hstore (conj Hroute (conj Hrelated (conj Hcache' (conj Hclint' _))))).
  split.
  - rewrite Hsig_written. unfold R_sail_sig in *. now rewrite !Hframe by discriminate.
  - split; [intros; apply Hframe; assumption|exact Hexec].
Qed.

Theorem scalar_exact_board_source_rvc_fp_bare_misaligned_clint_store_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_rvc_fp_bare_misaligned_clint_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_rvc_fp_bare_misaligned_clint_store_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.
