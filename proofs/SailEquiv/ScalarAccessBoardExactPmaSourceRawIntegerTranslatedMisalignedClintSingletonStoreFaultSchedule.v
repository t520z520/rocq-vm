(** Raw integer STORE source replay for a translated misaligned singleton CLINT store fault. *)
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
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaKnownSourceFetchMatch.

From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaBareMisalignedClintStoreFaultBody
  ScalarAccessBoardExactPmaRawIntegerRoutedWrittenRamFault ScalarAccessPmaRangeComposition
  ScalarAccessBoardExactPmaSourceRvcFpWrittenDevicesStoreFault
  ScalarAccessBoardExactPmaBareFpStoreWriteAddrExecute SigEquiv.
From RocqVMProofs.SailEquiv Require Import XRegBridge.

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
  ScalarAccessBoardExactPmaClintTranslatedMisalignedNarrowSingletonStoreBodyUnchanged
  ScalarAccessBoardExactPmaFp32VirtualWriteFaultExecute ScalarAccessExecuteStore.

Local Definition board := sail_rva20s64_board_config 0x80000000.
#[local] Existing Instance SailFloatOps.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_store_fault_case sys h : Prop :=
    hart_wait h = false /\
    select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None /\
    exists raw fetch_txns tlb ic w pa walk final_tlb,
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
      let rs := bv_extract 15 5 raw in
      let src := bv_extract 20 5 raw in
      let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
      raw = encode_store w imm rs src /\
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccStore in
      (w = W2 \/ w = W4) /\
      is_aligned va w = false /\
      translation_active cs eff = true /\
      scalar_virtual_ranges true va w = [(va, width_bytes w)] /\
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) /\
      bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
      scalar_clint_window pa (width_bytes_Z w).

Definition scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_store_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_store_fault_case sys h.

Theorem scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_store_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_store_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick Hcase Hrun.
  destruct Hmachine as [(Hreach & Hcoherent & Hboundary) HpmmM].
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase
    as (Hwait & Hnone & raw & txns & tlb & ic & w & pa & walk & final_tlb
      & Hfetch & Hbus & Hopcode & Hwidth & Hva & Hactive & Hplan & Htranslation & Hwalk & Hwindow).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  set (rs := bv_extract 15 5 raw) in *.
  set (src := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs priv AccStore) in *.
  set (value := read_xreg h src).
  set (postfetch := set_icache (set_tlb h tlb) ic).
  set (mem := board_memory sys).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hsame : scalar_source_board_ram sys (sys_ram sys) = sys)
    by (destruct sys; reflexivity).
  pose proof (Hpmm eff (fun _ => HpmmM)) as Heffective_pmm.
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  destruct (scalar_exact_board_clint_translated_misaligned_narrow_singleton_store_body_unchanged
    va pa w value postfetch final_tlb walk sys Hwidth Hwindow Hva Hactive Hplan Htranslation Hwalk
    Hsingle Hpaging Hsatp Hpmp) as (fault_va & written_sys & Hwritten_sys & Hsys_same & Haddressed).
  subst written_sys.
  pose proof (scalar_exact_board_raw_integer_store_from_routed_written_ram_fault
    sys h s (input_step_no i) raw w ExcStoreAccessFault fault_va
    (sys_ram sys) (fun data => exists suffix, data = walk ++ suffix)
    tlb ic txns fetched t_fetch waiting final final_mem trace
    Hopcode Hboundary Hwait Hnone Hmatch Heffective_pmm
    ltac:(intros entry postfetch1 Hentry Hcache Hcontrols Hpmm' HS Hclint Hid;
      destruct (Haddressed entry Hentry Hclint Hcache Hcontrols Hid)
        as (body & tstore & suffix & Hrelated & Hcache' & Hclint' & Hframe & Hstore & Hroute & Hwrite);
      rewrite Hsame;
      assert (Hframe_full : forall r, r <> sail_tlb_reg ->
        ST.register_lookup r body = ST.register_lookup r entry) by (intros r Htlb;
        destruct Hclint as [Hentry_msip Hentry_cmp Hentry_time];
        destruct Hclint' as [Hbody_msip Hbody_cmp Hbody_time];
        destruct (Pos.eq_dec (ST.register_encode r) (ST.register_encode r_msip)) as [Emsip|Nmsip];
        [ apply ST.register_encode_inj in Emsip; subst r; now rewrite Hbody_msip, Hentry_msip
        | assert (Hmsip : r <> r_msip) by (intro E; apply Nmsip; now subst r);
          destruct (Pos.eq_dec (ST.register_encode r) (ST.register_encode r_mtimecmp)) as [Ecmp|Ncmp];
          [ apply ST.register_encode_inj in Ecmp; subst r; now rewrite Hbody_cmp, Hentry_cmp
          | assert (Hcmp : r <> r_mtimecmp) by (intro E; apply Ncmp; now subst r);
            destruct (Pos.eq_dec (ST.register_encode r) (ST.register_encode r_mtime)) as [Etime|Ntime];
            [ apply ST.register_encode_inj in Etime; subst r;
              change (ST.register_lookup sail_mtime_reg body = ST.register_lookup sail_mtime_reg entry);
              now rewrite Hbody_time, Hentry_time
            | assert (Htime : r <> r_mtime) by (intro E; apply Ntime; now subst r);
              apply Hframe; assumption ] ] ]);
      pose proof (scalar_paging_registers_from_hart postfetch1 entry eff Hentry Hpaging Hsatp) as Hregisters;
      destruct (sail_scalar_access_setup_from_pmm_profile board postfetch1 entry mem true w rs imm
        Hentry Hstatus Hregisters HS Hpmm') as (ti & ta & _ & Hinfo & Haddr & _);
      destruct (sail_rX_bits_runs reject_effects entry src) as (tr & Hread0);
      rewrite <- (R_hart_xregs postfetch1 entry Hentry src) in Hread0;
      pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
        board mem _ _ _ _ _ _ Hread0) as Hread;
      destruct (sail_execute_store_trap_from_virtual handle
        ltac:(intros T e [regs physical]; reflexivity) imm (ST.Regidx rs) (ST.Regidx src) w value ai
        (ST.Virtaddr va) (ST.register_lookup sail_priv_reg body)
        (scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va) (sail_pc body)
        (entry, mem) (entry, mem) (entry, mem) (body, mem) tr ti ta tstore Hread Hinfo Haddr Hwrite)
        as (reported & Hexec & _ & Hoffset);
      rewrite Hoffset in Hexec;
      exists body, final_tlb, (ST.E_SAMO_Access_Fault tt), (walk ++ suffix), (tr ++ ti ++ ta ++ tstore);
      split; [now exists suffix|]; split; [exact ScalarAccessStore|];
      exact (conj Hstore (conj Hroute (conj Hrelated (conj Hcache' (conj Hframe_full Hexec))))))
    Hepc Hsd (fun _ => conj (fun _ => Hgva) (Hvec (exception_code ExcStoreAccessFault))) Hfixed)
    as (trapped & data & Hobserved & Hdata & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  set (obs := mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault_va)
    (txns ++ data)).
  exists sys_final, trapped, obs.
  split; [exact Hmem|].
  split.
  - split.
    + split.
      * destruct Hclocked as [[Hpath _ _] _].
        change (clos_refl_trans SysState
          (fun before after =>
            sys_step ScalarAccessBoardExactPmaFetchFaultSchedule.board
              before EvSilent after) sys sys_final) in Hpath.
        eapply rt_trans; [exact Hreach|].
        assert (Hsilent_reach : clos_refl_trans SysState
          (fun before after => exists event,
            sys_step ScalarAccessBoardExactPmaFetchFaultSchedule.board before event after)
          sys sys_final).
        { assert (Hconvert : forall before after,
            clos_refl_trans SysState
              (fun before after => sys_step ScalarAccessBoardExactPmaFetchFaultSchedule.board before EvSilent after)
              before after ->
            clos_refl_trans SysState
              (fun before after => exists event,
                sys_step ScalarAccessBoardExactPmaFetchFaultSchedule.board before event after)
              before after).
          { intros before after Hsteps. induction Hsteps as
              [before after Hstep | before | before middle after Hleft IHleft Hright IHright].
            - eapply rt_step. exists EvSilent. exact Hstep.
            - apply rt_refl.
            - eapply rt_trans; [exact IHleft|exact IHright]. }
          exact (Hconvert sys sys_final Hpath). }
        exact Hsilent_reach.
      * split; [|exact Hexact].
        destruct Hmatch as (Hsource & Hsource_fetch_bus & _).
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
        rewrite Hic.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hsource Hsource_fetch_bus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * right. exists (scalar_source_board_ram sys (sys_ram sys)). exact Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_store_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_translated_misaligned_clint_singleton_store_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.
