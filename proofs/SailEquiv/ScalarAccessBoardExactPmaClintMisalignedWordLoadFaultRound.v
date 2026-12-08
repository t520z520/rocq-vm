(** * Clocked replay of an actual misaligned CLINT word LOAD fault *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv RamChunks StoreBuffer XRegBridge IrqEquivTimerProfile PmpEquiv Sv39EquivPmpScan
  MemComposition ScalarAccessPointerMask ScalarAccessPaging ScalarMstatusModePreservation
  ScalarAccessBoardScalarSetup ScalarAccessAlignedRange
  ScalarAccessUpdateMip SailBoardInputs IrqEquivUpdateFull IrqEquivSourceMipBridge
  FenceEquiv IrqEquivActive ICacheBoundary ScalarAccessTranslatedAlignment ScalarAccessSourceTranslation
  ScalarAccessBoardSourceWalk ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessBoardControls ScalarAccessBoardSoftwareMip ScalarAccessBoardTranslationProfile
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardMisaProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardReservationProfile
  ScalarAccessBoardPostlude ScalarAccessLoadState TryStepSuccess PrivEquiv_MretSretMacro
  LrScEquiv WfiBoundary ScalarPagingProfilePreservation SatpModePreservation Sv39EquivWalkBody
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaTwoFragmentRamLoadMacro
  ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetchCoherence.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveLoad
  ScalarAccessOrdinaryTrapHandler ScalarAccessLoadTrapMacro ScalarAccessSetupPmm
  ScalarAccessAlignedLoadFrameMacro ScalarAccessSampledNoIrq
  ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize
  ScalarAccessBoardExactPmaMisalignedRamLoadRound ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessLoadRawDecode ScalarAccessDecodedDataOpcode
  ScalarAccessGeometry MacroSchedule SailRunDeterminism BoardMmioTrace
  ScalarAccessBoardClintMacroSchedule ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintMisalignedWordLoadFault
  ScalarAccessBoardExactPmaClintWordPlusTwoLoadFault ScalarAccessBoardExactPmaClintWordMisalignedLoadData
  ScalarAccessFetchDataFrame
  ScalarAccessBoardExactPmaLoadBoardFinishLength
  ScalarAccessBoardExactPmaObservedTrapFetchMatch ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessSampledActiveInversion
  ScalarAccessBoardExactPmaRetiredNoInterrupt.
From RocqVMProofs.SailEquiv Require SailIrqUpdate SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_word_misaligned_load_fault_from_matched_fetch `{FloatOps}
    initial_ram disk sectors target offset sys h s step_no (signed : bool) (imm : bv 12) (rs rd : reg_id)
    tlb ic fetch_bus fetched t_fetch waiting final final_mem trace cause trap_address :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let addr := scalar_clint_word_misaligned_addr target offset in
  let txn := scalar_clint_word_misaligned_load_txn target offset in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := encode_load W4 signed imm rs rd in
  let code := exception_code ExcLoadAccessFault in
  let h_read := set_icache (set_tlb h tlb) ic in
  let htrap := apply_trap h_read false code addr in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  va = addr ->
  eff = PrivM ->
  pmp_check (csr_pmp cs) eff addr (scalar_clint_word_misaligned_chunk_width offset) AccLoad = true ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  board_mmio_trace board (fetch_bus ++ [txn]) = [txn] /\
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
    (mkHartMacroObservation (HTrap false code addr) (fetch_bus ++ [txn])) htrap sys /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false code addr) /\
  final_mem = mkSailPhysicalMemory (sys_rom sys_final) (sys_ram sys_final) /\
  scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys_final htrap final.
Proof.
  intros irqs mtime rom ram mem cs priv eff addr txn va raw code h_read htrap sys_final
    Hmachine_boundary Hwait Hmatch Haddr Hmachine Hallow Hactual Hobserve.
  destruct Hmachine_boundary as ((Hreach & Hcoherent & Hboundary) & Hpmm_machine).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no waiting final
    final_mem trace cause trap_address Hboundary Hwait Hactual Hobserve) as Hnone.
  pose proof (scalar_exact_boundary_reservation _ _ _ _ Hboundary) as Hreservation.
  set (s_irq := sail_mip_before_callback s).
  set (sampled := sample_retirement_state s_irq).
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  assert (Hpmm : scalar_pmm_disabled s eff) by now rewrite Hmachine.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hstatus_bits & Hvec & _).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hrel.
  pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary) as Hdev.
  pose proof (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) as Hsoftware.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa; reflexivity).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (t_irq & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime Hirq_rel HS_irq Hmip Hmask Hnone)
    as (t_dispatch & Hdispatch).
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct Hmatch as (Hraw_fetch & Hfetch_bus & _ & Hfetch & _ & Hfetched_cache & Hfetch_frame).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched body tlb ic
    Hirq_rel Hfetch_frame ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & _ & Hentry_frame).
  pose proof (scalar_board_sampled_data_register_frame s body Hentry_frame) as Hframe.
  pose proof (scalar_board_controls_from_sampled_data_frame s body Hentry_frame) as Hbody_controls.
  pose proof (scalar_board_controls_frame_pmm s body eff Hbody_controls Hpmm) as Hbody_pmm.
  assert (Hhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0).
  { rewrite (Hframe _) by (reflexivity || discriminate).
    exact (scalar_exact_boundary_mhartid _ _ _ _ Hboundary). }
  assert (Htable : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) body =
      scalar_exact_board_pma_regions 0x80000000).
  { rewrite (Hframe _) by (reflexivity || discriminate).
    exact (scalar_exact_board_sv39_pma _ _ (scalar_exact_boundary_controls _ _ _ _ Hboundary)). }
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
    (MachineWord.N_to_word 1 1) = true).
  { unfold sail_r_misa in *. rewrite Hframe by (reflexivity || discriminate). exact HS. }
  pose proof (scalar_paging_registers_from_hart h_read body eff Hbody Hpaging Hsatp) as Hregs.
  assert (Hbare : translation_active cs eff = false) by (rewrite Hmachine; reflexivity).
  destruct (scalar_exact_board_clint_word_misaligned_load_first_fault target offset cs priv tlb sys body
    Hhartid Hbare Htable (R_hart_pmp _ _ Hbody) Hlegal Hallow) as (tread & Hread & Hdata & Hdata_bus).
  assert (Haligned : is_aligned addr W4 = false).
  { exact (scalar_clint_word_misaligned_addr_unaligned target offset). }
  assert (Hranges : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(addr, 4%nat)]
    [txn] (LoadFault ExcLoadAccessFault addr tlb)).
  { change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges false addr W4) [txn]
      (LoadFault ExcLoadAccessFault addr tlb)).
    change (load_scalar_using translate_addr_direct cfg cs priv [] tlb addr W4 [txn]
      (LoadFault ExcLoadAccessFault addr tlb)) in Hdata.
    unfold load_scalar_using in Hdata. rewrite Haligned in Hdata.
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) addr W4) [txn]
      (LoadFault ExcLoadAccessFault addr tlb)) in Hdata.
    now rewrite Hbare in Hdata. }
  destruct (scalar_exact_board_bare_single_fragment_load_physical_fault 0x80000000
    cs priv tlb body rom ram addr addr W4 [txn] tread
    Haligned Hregs Hbare Hranges Hread) as (tvirtual & _ & Hvirtual).
  destruct (sail_scalar_access_setup_from_pmm_profile board h_read body mem false W4 rs imm
    Hbody Hstatus Hregs HS_body Hbody_pmm) as (tinfo & taddr & _ & Hinfo & Haddress & _).
  assert (Haddr_read : bv_add (read_xreg h_read rs) (sext64 imm) = addr) by exact Haddr.
  change (sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (ST.Load ST.Data)
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} 4)
    (body, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add (read_xreg h_read rs) (sext64 imm))))
    (body, mem) taddr) in Haddress.
  rewrite Haddr_read in Haddress.
  set (ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) addr).
  destruct (sail_run_hart_active_scalar_load_trap_from_virtual board sampled mem fetched mem
    body body mem step_no W4 signed imm rs rd false t_dispatch [] t_fetch _ (ST.Virtaddr addr)
    (ST.register_lookup sail_priv_reg body) ctx (sail_pc body) tinfo taddr tvirtual
    ltac:(discriminate) Hdispatch Hreenter Hfetch Hlanding Hinfo Haddress Hvirtual)
    as (reported & t_active & Hactive & _ & Hoffset).
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hirq_active.
  pose proof Hraw_fetch as Hsource_fetch.
  unfold raw in Hsource_fetch. rewrite vm_decode_load in Hsource_fetch by discriminate.
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb body).
  { apply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_bus _ Hraw_fetch Hfetch_bus)
    as Hfetch_ok.
  assert (Hrequests : scalar_ram_macro_requests board fetch_bus).
  { eapply scalar_successful_ram_transactions_routable; eassumption. }
  assert (Hrange : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_bus).
  { eapply Forall_impl; [|exact Hrequests]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 fetch_bus sys ram
    (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) Hrequests Hfetch_bus) as Hroute.
  replace (scalar_source_board_ram sys ram) with sys in Hroute by (unfold ram; destruct sys; reflexivity).
  assert (Hbus : bus_txns_step bus (fetch_bus ++ [txn]) sys sys).
  { eapply bus_txns_step_append; [exact Hroute|exact Hdata_bus]. }
  assert (Hprojection : board_mmio_trace board (fetch_bus ++ [txn]) = [txn]).
  { assert (Hfetch_device : board_mmio_trace board fetch_bus = []).
    { exact (sail_board_ram_traffic_projects_empty 0x80000000 fetch_bus Hrange). }
    transitivity (board_mmio_trace board fetch_bus ++ board_mmio_trace board [txn]).
    - exact (board_mmio_trace_app board fetch_bus [txn]).
    - rewrite Hfetch_device.
      exact (scalar_clint_word_misaligned_load_txn_projects target offset). }
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  assert (Hload_full : load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb va W4
    [txn] (LoadFault ExcLoadAccessFault addr tlb)).
  { rewrite Hempty, Haddr. exact Hdata. }
  assert (Htrap_empty : hart_sbuf htrap = []).
  { unfold htrap. rewrite hart_sbuf_apply_trap. exact Hempty. }
  assert (Hboard : board_hart_step board 0%nat sys h (HBus (fetch_bus ++ [txn])) htrap).
  { change (hart_step_direct cfg irqs mtime h (HBus (fetch_bus ++ [txn])) htrap).
    exact (@StepUsing_LoadFault H translate_addr_direct HartEvent (fun _ ev => ev) cfg irqs mtime h
      fetch_bus [txn] 4 raw tlb ic W4 signed rd rs (sext64 imm) ExcLoadAccessFault addr tlb
      Hwait Hnone Hsource_fetch Hload_full). }
  assert (Hlabel : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
    (mkHartMacroObservation (HTrap false code addr) (fetch_bus ++ [txn])) htrap sys).
  { pose proof (IrqEquivActive.set_sbuf_nil_of_empty htrap Htrap_empty) as Htrap' .
    rewrite <- Htrap' at 1.
    replace (fetch_bus ++ [txn]) with ((fetch_bus ++ [txn]) ++ map drain_txn (hart_sbuf htrap)) at 1
      by now rewrite Htrap_empty, app_nil_r.
    eapply LabeledMacro with (event := HBus (fetch_bus ++ [txn])) (h1 := htrap) (b1 := sys).
    - exact Hempty.
    - apply LabeledBoundaryBus.
      exact (@StepUsing_LoadFault H translate_addr_direct (HartOutcome * HartEvent)
        SeqMacroOutcome.observe_event cfg irqs mtime h fetch_bus [txn] 4 raw tlb ic W4 signed rd rs
        (sext64 imm) ExcLoadAccessFault addr tlb Hwait Hnone Hsource_fetch Hload_full).
    - exact Hbus.
    - rewrite Htrap_empty. constructor. }
  pose proof (scalar_sail_board_clint_load_macro_schedule 0x80000000 sys h htrap
    (fetch_bus ++ [txn]) (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) Htrap_empty Hboard Hbus) as Hschedule.
  pose proof (scalar_board_controls_through_translation s fetched body Hfetch_frame
    ltac:(reflexivity)) as Hbody_frame.
  assert (Hbody_devices : R_sail_board_devices sys body).
  { exact (scalar_fetch_data_preserves_board_devices sys s fetched body Hfetch_frame
      ltac:(intros; reflexivity) Hdev). }
  assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_read) body).
  { apply (scalar_software_mip_frame_congr cs _ s_irq body); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw, body, put_sail_nextpc.
      rewrite register_lookup_set_other by reflexivity.
      rewrite Hfetch_frame by discriminate.
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hbody_res : R_sail_reservation (hart_reservation h_read) body).
  { unfold R_sail_reservation in *.
    change (ST.register_lookup sail_reservation_addr_reg body = hart_reservation h).
    rewrite (scalar_board_data_register_frame s fetched body sail_reservation_addr_reg
      Hfetch_frame ltac:(intros; reflexivity)) by (reflexivity || discriminate).
    exact Hreservation. }
  destruct (scalar_exact_board_ordinary_trap_finalize_with_excinst_offset_with_controls
    0x80000000 sys h h_read s s_irq body step_no ExcLoadAccessFault (ST.E_Load_Access_Fault tt) addr
    (ST.Virtaddr addr) reported _ t_irq t_active Hboundary Hhartid ltac:(constructor)
    Hbody Hwait Hbody_devices Hbody_mip Hbody_cache Hbody_frame Hbody_res HS_body Hepc Hsd
    (fun _ => Hstatus_bits) (Hvec code) Hirq Hirq_active Hoffset Hactive Hschedule)
    as (expected & expected_trace & Hcanonical & Hobserved & Hclock & Hexact & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst expected.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    fetch_bus 4 raw (decode32 raw) tlb ic ram ltac:(lia) Hcoherent Hraw_fetch Hfetch_bus)) as Hcoherent_fetch.
  split; [exact Hprojection|]. split; [exact Hlabel|].
  split; [now rewrite Hwaiting, Htrace|]. split; [exact Hmemory|].
  split; [exact Hclock|].
  split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
  split.
  - eapply rt_trans; [exact Hreach|]. exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
  - split; [|exact Hexact].
    change (icache_byte_matches_ram ram (hart_icache htrap)).
    unfold htrap, apply_trap, take_trap. cbn beta zeta.
    destruct (negb _ && _)%bool; exact Hcoherent_fetch.
Qed.

Theorem scalar_exact_board_clint_word_plus_two_load_fault_from_matched_fetch `{FloatOps}
    initial_ram disk sectors target sys h s step_no (signed : bool) (imm : bv 12) (rs rd : reg_id)
    tlb ic fetch_bus fetched t_fetch waiting final final_mem trace cause trap_address :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let addr := scalar_clint_word_plus_two_addr target in
  let txn := scalar_clint_word_plus_two_fault_txn target in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := encode_load W4 signed imm rs rd in
  let code := exception_code ExcLoadAccessFault in
  let h_read := set_icache (set_tlb h tlb) ic in
  let htrap := apply_trap h_read false code addr in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  va = addr ->
  eff = PrivM ->
  pmp_check (csr_pmp cs) eff addr W2 AccLoad = true ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  board_mmio_trace board (fetch_bus ++ [txn]) = [txn] /\
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
    (mkHartMacroObservation (HTrap false code addr) (fetch_bus ++ [txn])) htrap sys /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false code addr) /\
  final_mem = mkSailPhysicalMemory (sys_rom sys_final) (sys_ram sys_final) /\
  scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys_final htrap final.
Proof.
  exact (scalar_exact_board_clint_word_misaligned_load_fault_from_matched_fetch
    initial_ram disk sectors target ScalarClintWordPlusTwo sys h s step_no signed imm rs rd
    tlb ic fetch_bus fetched t_fetch waiting final final_mem trace cause trap_address).
Qed.

Theorem scalar_exact_board_clint_misaligned_word_load_fault_from_matched_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no (signed : bool) (imm : bv 12) (rs rd : reg_id)
    tlb ic fetch_bus fetched t_fetch waiting final final_mem trace cause trap_address :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let addr := scalar_clint_misaligned_word_load_addr in
  let txn := scalar_clint_misaligned_word_load_fault_txn in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := encode_load W4 signed imm rs rd in
  let code := exception_code ExcLoadAccessFault in
  let h_read := set_icache (set_tlb h tlb) ic in
  let htrap := apply_trap h_read false code addr in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  va = addr ->
  eff = PrivM ->
  pmp_check (csr_pmp cs) eff addr W2 AccLoad = true ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  board_mmio_trace board (fetch_bus ++ [txn]) = [txn] /\
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
    (mkHartMacroObservation (HTrap false code addr) (fetch_bus ++ [txn])) htrap sys /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false code addr) /\
  final_mem = mkSailPhysicalMemory (sys_rom sys_final) (sys_ram sys_final) /\
  scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys_final htrap final.
Proof.
  exact (scalar_exact_board_clint_word_plus_two_load_fault_from_matched_fetch
    initial_ram disk sectors ScalarClintWordMsip0 sys h s step_no signed imm rs rd
    tlb ic fetch_bus fetched t_fetch waiting final final_mem trace cause trap_address).
Qed.
