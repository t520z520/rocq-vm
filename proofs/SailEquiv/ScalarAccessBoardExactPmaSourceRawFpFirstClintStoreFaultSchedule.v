(** * Raw FP store fault in the first translated CLINT fragment *)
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
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaSourceRawFpWrittenDevicesStoreFault ScalarAccessRawFpMemoryEncoding
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeClassifiedFromWalk
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeNonstandardFromWalk
  ScalarAccessBoardExactPmaFp32VirtualWriteFaultExecute
  ScalarAccessGeometry ScalarAccessFaultAddress
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaFp64VirtualWriteFaultExecute ScalarAccessExecuteStore.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_fp_first_clint_store_fault_case sys h : Prop :=
    hart_wait h = false /\
    select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None /\
    fp_enabled (hart_csr h) = true /\
    exists raw fetch_txns tlb ic fmt len second pa walk final_tlb,
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
      bv_extract 0 7 raw = Z_to_bv 7 0x27 /\
      bv_extract 12 3 raw = scalar_fp_mem_funct3 fmt /\
      let rs := bv_extract 15 5 raw in
      let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccStore in
      let w := scalar_fp_access_width fmt in
      is_aligned va w = false /\
      translation_active cs eff = true /\
      scalar_virtual_ranges true va w = [(va, len); second] /\
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) /\
      bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
      scalar_clint_window pa (Z.of_nat len) /\
      let chunk := scalar_uniform_width pa len in
      let permit j := pmp_check (csr_pmp cs) eff
        (bv_add_Z pa (Z.of_nat j * width_bytes_Z chunk)) chunk AccStore in
      (scalar_aligned_odd_range pa len = true \/
       (scalar_aligned_odd_range pa len = false /\ exists denied : option nat,
        match denied with
        | Some i => (i < len / width_bytes chunk)%nat /\
            (forall j, (j < i)%nat -> permit j = true) /\ permit i = false
        | None => (width_bytes chunk <= len)%nat /\
            scalar_clint_native_register_rejected pa chunk /\
            forall j, (j < len / width_bytes chunk)%nat -> permit j = true
        end)).

Definition scalar_exact_board_source_raw_fp_first_clint_store_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_fp_first_clint_store_fault_case sys h.

Theorem scalar_exact_board_source_raw_fp_first_clint_store_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_fp_first_clint_store_fault_case sys h ->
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
    (Hwait & Hnone & Hfs & raw & txns & tlb & ic & fmt & len & second & pa & walk & final_tlb
      & Hfetch & Hbus & Hopcode & Hwidth & Hva & Hactive & Hplan & Htranslation & Hwalk & Hwindow & Hbranch) Hrun.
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
  set (w := scalar_fp_access_width fmt).
  set (mem := board_memory sys).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (scalar_paged_two_range_split va w len second Hplan) as (Hlength & Hsplit & _).
  assert (Haddressed : exists fault_va data, forall entry,
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tr,
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      R_hart (set_tlb postfetch final_tlb) body /\
      R_scalar_direct_translation_cache final_tlb body /\
      store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] tlb va w
        (word_to_le_bytes w value) data (StoreFault ExcStoreAccessFault fault_va [] final_tlb) /\
      bus_txns_step bus data sys sys /\
      sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w)
        (scalar_store_payload w value) (ST.Store ST.Data) ai false false false)
        (entry, mem)
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc body)))
        (body, mem) tr).
  { destruct Hbranch as [Hodd | (Hnative & denied & Hdenied)].
    - exists va, walk. intros entry Hentry Hcache Hcontrols Hid.
      destruct (scalar_exact_board_clint_translated_first_store_range_nonstandard_from_walk
        va pa w len [second] value postfetch entry final_tlb walk sys
        Hlength Hsplit Hplan Hwindow Hodd Hva Hactive Htranslation Hwalk Hsingle
        Hentry Hcache Hpaging Hsatp Hcontrols Hid Hpmp)
        as (body & t_walk & tr & _ & Hframe & Hrelated & Hcache' & _ & Hstore & Hroute & _ & Hwrite).
      exists body, tr. exact (conj Hframe (conj Hrelated (conj Hcache' (conj Hstore (conj Hroute Hwrite))))).
    - set (chunk := scalar_uniform_width pa len).
      set (target := match denied with
        | Some j => scalar_fault_address va pa (bv_add_Z pa (Z.of_nat j * width_bytes_Z chunk))
        | None => va
        end).
      set (suffix := match denied with
        | Some _ => []
        | None => [(BusStore pa chunk
            (le_bytes_to_word64 (firstn (width_bytes chunk) (firstn len (word_to_le_bytes w value)))),
            BusFault)]
        end).
      exists target, (walk ++ suffix). intros entry Hentry Hcache Hcontrols Hid.
      destruct (scalar_exact_board_clint_translated_first_store_range_fault_from_walk
        va pa w len [second] value denied postfetch entry final_tlb walk sys
        Hlength Hsplit Hplan Hwindow Hnative Hva Hactive Htranslation Hwalk Hsingle
        Hdenied Hentry Hcache Hpaging Hsatp Hcontrols Hid Hpmp)
        as (body & t_walk & tr & _ & Hframe & Hrelated & Hcache' & _ & Hstore & Hroute & _ & Hwrite).
      exists body, tr. exact (conj Hframe (conj Hrelated (conj Hcache' (conj Hstore (conj Hroute Hwrite))))). }
  destruct Haddressed as (fault_va & data & Haddressed).
  assert (Hsame : sys = BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))
    by (destruct sys; reflexivity).
  eapply (scalar_exact_board_source_raw_fp_store_fault_from_written_devices
    initial_ram disk sectors i sys h s waiting final final_mem trace
    raw fmt txns tlb ic ExcStoreAccessFault fault_va sys (fun txns => txns = data)
    Hmachine Hexit Htick Hwait Hnone Hfs Hfetch Hbus Hopcode Hwidth Hsame);
    [|exact Hrun].
  intros entry fetched Hentry Hcache Hcontrols Hpmm HS Hclint Hsig Hid.
  destruct (Haddressed entry Hentry Hcache Hcontrols Hid)
    as (body & t_store & Hframe & Hrelated & Hcache' & Hstore & Hroute & Hwrite).
  set (exception := ST.E_SAMO_Access_Fault tt).
  pose proof (scalar_paging_registers_from_hart fetched entry eff Hentry Hpaging Hsatp) as Hregisters.
  destruct (sail_scalar_access_setup_from_pmm_profile board fetched entry mem true w rs imm
    Hentry Hstatus Hregisters HS Hpmm) as (t_info & t_addr & _ & Hinfo & Haddr & _).
  assert (Hno_extra : forall T (error : ST.exception) st, handle T (SI.ExtraOutcome error) st = None).
  { intros T error [regs memory]. reflexivity. }
  set (error := ST.Trap (ST.register_lookup sail_priv_reg body,
    scalar_address_exception_context exception fault_va, sail_pc body)).
  pose proof (sail_vmem_write_explicit_fault handle Hno_extra (ST.Regidx rs)
    (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w) ai (ST.Virtaddr va)
    (scalar_store_payload w value) error
    (entry, mem) (entry, mem) (body, mem) t_addr t_store Haddr Hwrite) as Hexplicit.
  assert (Hvirtual : sail_run handle
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
      (scalar_store_payload w value) (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Err (Sail.with_excinst_offset error (ST.Virtaddr va)))
    (body, mem) (t_info ++ t_addr ++ t_store)).
  { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
    cbn beta. exact Hexplicit. }
  assert (Hexecuted : exists tr,
    sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
      (entry, mem) (Sail.with_excinst_offset error (ST.Virtaddr va)) (body, mem) tr).
  { destruct fmt.
    - eapply scalar_exact_board_fp32_execute_from_virtual_write_fault; eassumption.
    - eapply scalar_exact_board_fp64_execute_from_virtual_write_fault; eassumption. }
  destruct Hexecuted as (tr & Hexec).
  exists body, final_tlb, exception, data, tr.
  split; [reflexivity|]. split; [constructor|].
  refine (conj Hstore (conj Hroute (conj Hrelated (conj Hcache' _)))).
  split.
  - destruct Hclint; constructor; now rewrite Hframe by discriminate.
  - split.
    + unfold R_sail_sig in *. now rewrite !Hframe by discriminate.
    + split; [intros; apply Hframe; assumption | exact Hexec].
Qed.

Theorem scalar_exact_board_source_raw_fp_first_clint_store_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_fp_first_clint_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_fp_first_clint_store_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.
