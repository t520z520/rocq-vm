(** * Clocked replay of an actual CLINT doubleword STORE after an optional word commit *)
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
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaTwoFragmentRamLoadMacro
  ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetchCoherence.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveLoad
  ScalarAccessOrdinaryTrapHandler ScalarAccessLoadTrapMacro ScalarAccessSetupPmm
  ScalarAccessAlignedLoadFrameMacro ScalarAccessSampledNoIrq
  ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessBoardExactPmaClintStoreTrapFinalize ScalarAccessBoardExactPmaClintW8PlusFourVirtualStore SigEquiv
  ScalarAccessBoardExactPmaMisalignedRamLoadRound ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessLoadRawDecode ScalarAccessDecodedDataOpcode
  ScalarAccessGeometry MacroSchedule SailRunDeterminism BoardMmioTrace
  ScalarAccessBoardClintMacroSchedule ScalarAccessBoardClintWordLoadRoute
  ScalarAccessBoardExactPmaClintWordPlusTwoStoreSource ScalarAccessBoardExactPmaClintWordPlusTwoLoadFault
  ScalarAccessBoardExactPmaClintWordMisalignedLoadData ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessBoardExactPmaClintW8PlusFourStoreSource ScalarAccessBoardExactPmaClintW8PlusFourStoreActive
  ScalarAccessBoardExactPmaClintWordPlusTwoStoreActive
  ScalarAccessBoardExactPmaObservedTrapFetchMatch ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessSampledActiveInversion
  ScalarAccessBoardExactPmaRetiredNoInterrupt.
From RocqVMProofs.SailEquiv Require Import SailIrqUpdate.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Definition scalar_clint_w8_plus_four_store_prefix target source : list BusTxn :=
  match target with
  | Some _ =>
      [(BusStore (scalar_clint_w8_plus_four_load_addr target) W4
        (mmio_store_word W4 (le_bytes_to_word64 (firstn 4 (word_to_le_bytes W8 source)))), BusOk (Z_to_bv 64 0))]
  | None => []
  end.

Definition scalar_clint_w8_plus_four_store_fault_payload (target : option ScalarAccessBoardExactPmaTimerLoad.scalar_board_clint_timer_register) source : word64 :=
  let bytes := word_to_le_bytes W8 source in
  let chunk := match target with Some _ => skipn 4 bytes | None => bytes end in
  mmio_store_word W4 (le_bytes_to_word64 (firstn 4 chunk)).

Lemma scalar_clint_w8_plus_four_store_mmio_projection target source :
  board_mmio_trace board (scalar_clint_w8_plus_four_store_txns target source) =
    scalar_clint_w8_plus_four_store_prefix target source ++
      [(BusStore (scalar_clint_w8_plus_four_fault_addr target) W4
        (scalar_clint_w8_plus_four_store_fault_payload target source), BusFault)].
Proof.
  destruct target as [[|]|]; reflexivity.
Qed.

Theorem scalar_exact_board_clint_w8_plus_four_store_fault_from_matched_fetch `{FloatOps}
    target initial_ram disk sectors sys h s step_no (imm : bv 12) (rs1 rs2 : reg_id)
    tlb ic fetch_bus fetched t_fetch waiting final final_mem trace cause trap_address :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let addr := scalar_clint_w8_plus_four_load_addr target in
  let fault := scalar_clint_w8_plus_four_fault_addr target in
  let txns := scalar_clint_w8_plus_four_store_txns target (read_xreg h rs2) in
  let written := scalar_clint_w8_plus_four_store_sys target sys (read_xreg h rs2) in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let raw := encode_store W8 imm rs1 rs2 in
  let code := exception_code ExcStoreAccessFault in
  let h_read := set_icache (set_tlb h tlb) ic in
  let htrap := apply_trap h_read false code fault in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap written ram) in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  va = addr ->
  eff = PrivM ->
  pmp_check (csr_pmp cs) eff addr W4 AccStore = true ->
  pmp_check (csr_pmp cs) eff (bv_add_Z addr 4) W4 AccStore = true ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false cause trap_address) ->
  board_mmio_trace board (fetch_bus ++ txns) = board_mmio_trace board txns /\
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
    (mkHartMacroObservation (HTrap false code fault) (fetch_bus ++ txns)) htrap written /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (HTrap false code fault) /\
  final_mem = mkSailPhysicalMemory (sys_rom sys_final) (sys_ram sys_final) /\
  scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys_final htrap final.
Proof.
  intros irqs mtime rom ram mem cs priv eff addr fault txns written va raw code h_read htrap sys_final
    Hmachine_boundary Hwait Hmatch Haddr Hmachine Hallowed Hafter Hactual Hobserve.
  destruct Hmachine_boundary as ((Hreach & Hcoherent & Hboundary) & Hpmm_machine).
  assert (Hpmm : scalar_pmm_disabled s eff) by now rewrite Hmachine.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hstatus_bits & Hvec & _).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no waiting final
    final_mem trace cause trap_address Hboundary Hwait Hactual Hobserve) as Hnone.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hrel.
  pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary) as Hdev.
  pose proof (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) as Hsoftware.
  pose proof (scalar_exact_boundary_reservation _ _ _ _ Hboundary) as Hreservation.
  pose proof (scalar_exact_boundary_mhartid _ _ _ _ Hboundary) as Hmhartid.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_reg.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa_reg; reflexivity).
  set (s_irq := sail_mip_before_callback s).
  set (sampled := sample_retirement_state s_irq).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (t_irq & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime Hirq_rel HS_irq Hmip Hmask Hnone)
    as (t_dispatch & Hdispatch).
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hirq_active.
  assert (Hsample_active :
    ST.register_lookup SailPostlude.sail_hart_state_reg sampled = ST.HART_ACTIVE tt).
  { unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_macro_sampled_active_inversion board step_no false (fun _ => true)
    s mem s_irq waiting final final_mem trace t_irq Hirq Hsample_active Hactual)
    as (observed & (active_regs, active_mem) & t_active & Hactive).
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  pose proof Hmatch as (Hraw_fetch & _ & _ & _ & _ & _ & Hfetch_frame).
  destruct (scalar_exact_board_clint_w8_plus_four_store_fault_active_reflects
    target sys h s fetched step_no imm rs1 rs2 tlb ic fetch_bus false t_dispatch [] t_fetch
    observed (active_regs, active_mem) t_active Hboundary Hmatch Hdispatch Hreenter
    Hpaging Hsatp Hstatus Hpmm Hlegal Haddr Hmachine Hallowed Hafter Hactive)
    as (reported & Hsource_fetch & Hfetch_bus & Hobs & Hoffset & Hend & Hbody & Hbody_cache &
      _ & Hstore & Hdata_bus & Hclint_after).
  set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)) in *.
  set (body := scalar_clint_w8_plus_four_store_registers target sys entry (read_xreg h rs2)) in *.
  injection Hend as Hregs Hmem. subst active_regs active_mem observed.
  assert (Hregisters : forall q, q <> r_mtime -> q <> r_mtimecmp ->
    ST.register_lookup q body = ST.register_lookup q entry).
  { unfold body. apply scalar_clint_w8_plus_four_store_register_frame. }
  assert (Hpriv : ST.register_lookup sail_priv_reg body = ST.register_lookup sail_priv_reg entry).
  { apply Hregisters; discriminate. }
  assert (Hpc : sail_pc body = sail_pc entry).
  { unfold sail_pc. exact (Hregisters sail_pc_reg ltac:(discriminate) ltac:(discriminate)). }
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_bus _ Hraw_fetch Hfetch_bus)
    as Hfetch_ok.
  assert (Hrequests : scalar_ram_macro_requests board fetch_bus).
  { eapply scalar_successful_ram_transactions_routable; eassumption. }
  assert (Hrange : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_bus).
  { eapply Forall_impl; [|exact Hrequests]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 fetch_bus sys ram
    (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) Hrequests Hfetch_bus) as Hroute.
  replace (scalar_source_board_ram sys ram) with sys in Hroute by (unfold ram; destruct sys; reflexivity).
  assert (Hbus : bus_txns_step bus (fetch_bus ++ txns) sys written).
  { eapply bus_txns_step_append; [exact Hroute|exact Hdata_bus]. }
  assert (Hprojection : board_mmio_trace board (fetch_bus ++ txns) = board_mmio_trace board txns).
  { assert (Hfetch_device : board_mmio_trace board fetch_bus = []).
    { exact (sail_board_ram_traffic_projects_empty 0x80000000 fetch_bus Hrange). }
    transitivity (board_mmio_trace board fetch_bus ++ board_mmio_trace board txns).
    - exact (board_mmio_trace_app board fetch_bus txns).
    - now rewrite Hfetch_device. }
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  assert (Hstore_full : store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb va W8
    (word_to_le_bytes W8 (read_xreg h rs2)) txns (StoreFault ExcStoreAccessFault fault [] tlb)).
  { now rewrite Hempty. }
  assert (Hread_empty : hart_sbuf h_read = []) by exact Hempty.
  pose proof (IrqEquivActive.set_sbuf_nil_of_empty h_read Hread_empty) as Hread_buf.
  assert (Htrap_empty : hart_sbuf htrap = []).
  { unfold htrap. rewrite hart_sbuf_apply_trap. exact Hempty. }
  assert (Hboard : board_hart_step board 0%nat sys h (HBus (fetch_bus ++ txns)) htrap).
  { change (hart_step_direct cfg irqs mtime h (HBus (fetch_bus ++ txns)) htrap).
    unfold htrap. rewrite <- Hread_buf at 1.
    exact (@StepUsing_StoreFault H translate_addr_direct HartEvent (fun _ ev => ev) cfg irqs mtime h
      fetch_bus txns 4 raw tlb ic W8 rs1 rs2 (sext64 imm) ExcStoreAccessFault fault [] tlb
      Hwait Hnone Hsource_fetch Hstore_full). }
  assert (Hlabel : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
    (mkHartMacroObservation (HTrap false code fault) (fetch_bus ++ txns)) htrap written).
  { pose proof (IrqEquivActive.set_sbuf_nil_of_empty htrap Htrap_empty) as Htrap' .
    rewrite <- Htrap' at 1.
    replace (fetch_bus ++ txns) with ((fetch_bus ++ txns) ++ map drain_txn (hart_sbuf htrap)) at 1
      by now rewrite Htrap_empty, app_nil_r.
    eapply LabeledMacro with (event := HBus (fetch_bus ++ txns)) (h1 := htrap) (b1 := written).
    - exact Hempty.
    - apply LabeledBoundaryBus.
      unfold htrap. rewrite <- Hread_buf at 1.
      exact (@StepUsing_StoreFault H translate_addr_direct (HartOutcome * HartEvent)
        SeqMacroOutcome.observe_event cfg irqs mtime h fetch_bus txns 4 raw tlb ic W8 rs1 rs2
        (sext64 imm) ExcStoreAccessFault fault [] tlb Hwait Hnone Hsource_fetch Hstore_full).
    - exact Hbus.
    - rewrite Htrap_empty. constructor. }
  assert (Hwritten : written = BuildSysState (sys_harts sys) (sys_rom sys) ram (sys_clint written)
    (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)).
  { unfold written, scalar_clint_w8_plus_four_store_sys, ram.
    destruct target; [reflexivity|destruct sys; reflexivity]. }
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys_final).
  { eapply rt_trans with (y := scalar_source_board htrap written ram).
    - apply rt_step. unfold scalar_source_board.
      replace ram with (sys_ram written) by (rewrite Hwritten; reflexivity).
      eapply Sys_HartBus with (hid := 0%nat) (sys1 := written);
        try eassumption. exact (scalar_exact_boundary_hart0 _ _ _ _ Hboundary).
    - apply rt_step. apply Sys_ClintTick. }
  pose proof (scalar_board_controls_through_translation s fetched entry Hfetch_frame
    ltac:(reflexivity)) as Hentry_frame.
  assert (Hbody_frame : scalar_board_controls_preserved s body).
  { intros r Hin. unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      rewrite Hregisters by discriminate; apply Hentry_frame; (simpl; tauto). }
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) body))
      (MachineWord.N_to_word 1 1) = true).
    rewrite Hregisters by discriminate.
    rewrite (scalar_board_data_register_frame s fetched entry (ST.R_bitvector_64 ST.misa) Hfetch_frame
      ltac:(reflexivity)) by (reflexivity || discriminate). exact HS. }
  assert (Hbody_devices : R_sail_board_devices written body).
  { pose proof (scalar_fetch_data_preserves_board_devices sys s fetched entry Hfetch_frame
      ltac:(intros; reflexivity) Hdev) as [_ Hsig].
    constructor; [exact Hclint_after|].
    unfold R_sail_sig in *. rewrite !Hregisters by discriminate.
    unfold written, scalar_clint_w8_plus_four_store_sys.
    destruct target; exact Hsig. }
  assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_read) body).
  { apply (scalar_software_mip_frame_congr cs _ s_irq body); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw. rewrite Hregisters by discriminate.
      unfold entry, put_sail_nextpc.
      rewrite register_lookup_set_other by reflexivity.
      rewrite Hfetch_frame by discriminate.
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hbody_res : R_sail_reservation (hart_reservation h_read) body).
  { unfold R_sail_reservation in *.
    change (ST.register_lookup sail_reservation_addr_reg body = hart_reservation h).
    rewrite Hregisters by discriminate.
    rewrite (scalar_board_data_register_frame s fetched entry sail_reservation_addr_reg
      Hfetch_frame ltac:(intros; reflexivity)) by (reflexivity || discriminate).
    exact Hreservation. }
  assert (Hbody_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0).
  { rewrite Hregisters by discriminate.
    rewrite (scalar_board_data_register_frame s fetched entry (ST.R_bitvector_64 ST.mhartid)
      Hfetch_frame ltac:(intros; reflexivity)) by (reflexivity || discriminate).
    exact Hmhartid. }
  unfold ram in Hwritten.
  rewrite <- Hpriv, <- Hpc in Hactive, Hoffset.
  destruct (scalar_exact_board_clint_store_trap_finalize_with_controls
    0x80000000 sys (sys_clint written) h h_read s s_irq body step_no ExcStoreAccessFault (ST.E_SAMO_Access_Fault tt) fault
    (ST.Virtaddr addr) reported _ t_irq t_active Hboundary Hbody_mhartid ltac:(constructor)
    Hbody Hwait ltac:(cbv zeta; rewrite <- Hwritten; exact Hbody_devices) Hbody_mip Hbody_cache Hbody_frame Hbody_res HS_body Hepc Hsd
    (fun _ => Hstatus_bits) (Hvec code) Hirq Hirq_active Hoffset Hactive ltac:(cbv zeta; rewrite <- Hwritten; exact Hschedule))
    as (expected & expected_trace & Hcanonical & Hobserved & Hclock & Hexact & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  cbv zeta in Hclock, Hexact.
  rewrite <- Hwritten in Hclock, Hexact.
  subst expected.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    fetch_bus 4 raw (decode32 raw) tlb ic ram ltac:(lia) Hcoherent Hraw_fetch Hfetch_bus)) as Hcoherent_fetch.
  split; [exact Hprojection|]. split; [exact Hlabel|].
  split; [now rewrite Hwaiting, Htrace|].
  split.
  { rewrite Hmemory. unfold sys_final. rewrite Hwritten. reflexivity. }
  split; [exact Hclock|].
  split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
  split.
  - eapply rt_trans; [exact Hreach|]. exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
  - split; [|exact Hexact].
    change (icache_byte_matches_ram ram (hart_icache htrap)).
    unfold htrap, apply_trap, take_trap. cbn beta zeta.
    destruct (negb _ && _)%bool; exact Hcoherent_fetch.
Qed.

