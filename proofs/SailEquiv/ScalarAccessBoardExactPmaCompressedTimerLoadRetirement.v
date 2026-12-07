(** * Relate an actual compressed W8 timer LOAD to its exact clocked board step *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome SailPhysicalBus SailScalarPhysicalBus
  PCBridge ClockBridge XRegBridge TryStepSuccess HartStateEquiv IrqEquivTimerProfile
  IrqEquivSourceMipBridge IrqEquivUpdateFull SailIrqUpdate SailBoardInputs ScalarAccessUpdateMip BoardMmioTrace
  ScalarAccessBoardClintMacroSchedule ScalarAccessBoardClintCheckedRead ScalarAccessBoardMtimecmpRead ScalarAccessBoardBoundary
  ScalarAccessBoardControls ScalarAccessBoardCachePostlude ScalarAccessBoardSoftwareMip
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardTranslationProfile
  ScalarAccessCounterGates ScalarAccessDirectTranslationCache ScalarAccessPointerMask
  ScalarAccessLoadState ScalarAccessRetiredState
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace RamChunks StoreBuffer ICacheBoundary
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredFetchWitness
  ScalarAccessRetiredMacroInversion ScalarAccessActiveRvcInversion
  ScalarAccessRvcOrdinaryLoadDecode ScalarAccessBoardExactPmaTimerLoad
  ScalarAccessBoardExactPmaLoadBoardFinishScheduleLength
  ScalarAccessBoardExactPmaCompressedTimerLoadActive.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaCompressedClintWideLoadData.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_compressed_w8_clint_load_retires_from_matched_fetch `{FloatOps}
    timer initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let encoding := rvc_ordinary_load_encoding half in
  let w := rvc_load_width encoding in
  let rs := rvc_load_base encoding in
  let rd := rvc_load_destination encoding in
  let imm := rvc_load_offset encoding in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let addr := scalar_board_clint_w8_load_address timer in
  let device_value := scalar_board_clint_w8_load_value timer (sys_clint sys) in
  let bytes := word_to_le_bytes W8 device_value in
  let value := le_bytes_to_sext64 W8 bytes in
  let txn := scalar_board_clint_w8_load_txn timer (sys_clint sys) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let retired := retire_to (write_xreg h_read rd value) (bv_add_Z (hart_pc h) 2) in
  let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  rvc_ordinary_load_bits half ->
  w = W8 ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) (ST.F_RVC half) tlb1 fetched t_fetch ->
  bv_add (read_xreg h rs) (sext64 imm) = addr ->
  eff = PrivM ->
  pmp_check (csr_pmp cs) eff addr W8 AccLoad = true ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  fetch_instr_direct cfg h fetch_txns
    (FetchOk 2 (zext32 half) (Some (I_Load W8 true rd rs (sext64 imm))) tlb1 ic1) /\
  board_mmio_trace board (fetch_txns ++ [txn]) = [txn] /\
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus
    h sys (mkHartMacroObservation HRetired (fetch_txns ++ [txn])) retired sys /\
  hart_pc retired = bv_add_Z (hart_pc h) 2 /\ hart_tlb retired = tlb1 /\ hart_icache retired = ic1 /\
  waiting = false /\ final_mem = mem /\
  scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys_final retired final /\
  scalar_board_controls_preserved s final.
Proof.
  intros rom ram mem s_irq sampled entry encoding w rs rd imm cs priv eff addr device_value bytes
    value txn h_read retired sys_final irqs mtime Hmachine_boundary Hform Hw Hmatch Haddr
    Hmachine Hallow Hmacro Hretired.
  pose proof Hmachine_boundary as ((Hreach & Hcoherent & Hboundary) & Hpmm_machine).
  assert (Hpmm : scalar_pmm_disabled s eff) by now rewrite Hmachine.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa; reflexivity).
  pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary) as Hdevices.
  pose proof (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) as Hsoftware.
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hhart HS Hdevices Hsoftware) as (t_update & Hupdate & Hirq_rel & Hmip & Hmask).
  destruct (scalar_exact_board_reachable_observed_retirement_fetch_witness
    initial_ram disk sectors sys h s step_no waiting final final_mem trace
    (conj Hreach (conj Hcoherent Hboundary)) Hmacro Hretired)
    as (Hwait & actual_info & executed & t_irq & t_dispatch & t_active & txns & source &
      result_fetch & source_tlb & actual_fetched & actual_t_fetch & _ & Hirq_active &
      Hdispatch & Hactive & _ & _ & _).
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary) as (Hpaging & Hsatp & Hstatus & Hlegal & _).
  destruct (scalar_exact_board_compressed_w8_clint_load_active_reflects timer sys h s fetched
    step_no half tlb1 ic1 fetch_txns false t_dispatch [] t_fetch
    (ST.Step_Execute (ST.Retire_Success tt, actual_info)) executed t_active
    Hboundary Hform Hw Hmatch Hdispatch Hreenter Hpaging Hsatp Hstatus Hpmm Hlegal Haddr Hmachine Hallow Hactive)
    as (Hsource_fetch & Hfetch_bus & _ & Hwritten & Hentry & Hentry_cache & Hnext & Hentry_frame &
      Hsource_data & Hdata_bus & Hdata_mmio).
  change (executed = (sail_xwrite entry rd value, mem)) in Hwritten.
  subst executed.
  set (written := sail_xwrite entry rd value).
  set (source_written := write_xreg h_read rd value).
  pose proof (R_hart_write_xreg h_read entry rd value Hentry) as Hsource_body.
  assert (Hsource_active : hart_wait source_written = false).
  { unfold source_written, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait. }
  pose proof (R_hart_no_trigger_index _ _ Hsource_body) as Hno_trigger.
  pose proof (R_hart_active _ _ Hsource_body Hsource_active) as Hbody_active.
  destruct (sail_scalar_retired_macro_inversion board step_no false s mem s_irq written mem
    final final_mem waiting actual_info t_update t_active trace Hupdate
    (R_hart_active _ _ Hhart Hwait) Hirq_active Hactive Hbody_active Hno_trigger Hmacro)
    as (Hwaiting & Hend & Hfinal_mem & _).
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { pose proof (scalar_exact_boundary_clock _ _ _ _ Hboundary) as [Hcy Hir].
    split; unfold s_irq; rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity;
      assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq
    (ST.register_lookup sail_priv_reg s_irq) Hzero_irq) as [Hcycle Hretire].
  destruct (scalar_counter_gates_after_load_write cs s_irq entry rd value
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcycle Hretire Hentry_frame) as [Hcycle_body Hretire_body].
  assert (Hcsr : hart_csr source_written = cs).
  { unfold source_written, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hnext_written : sail_nextpc written = bv_add_Z (hart_pc h) 2).
  { unfold written. now rewrite xwrite_preserves_sail_nextpc. }
  pose proof (scalar_retire_to_hart_agrees source_written written Hsource_body) as Hrelated.
  rewrite Hcsr, Hnext_written, <- Hend in Hrelated.
  specialize (Hrelated Hcycle_body Hretire_body Hno_trigger).
  assert (Hfinal_cache : R_scalar_direct_translation_cache tlb1 final).
  { rewrite Hend. now apply scalar_ram_load_clock_preserves_direct_cache. }
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final final_mem trace
    Hboundary Hwait Hmacro Hretired) as Hnone.
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  assert (Hload : load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb1
    (bv_add (read_xreg h rs) (sext64 imm)) W8 [txn] (LoadOk bytes tlb1)).
  { rewrite Hempty. exact Hsource_data. }
  assert (Hboard : board_hart_step board 0%nat sys h (HBus (fetch_txns ++ [txn])) retired).
  { change (hart_step_direct cfg irqs mtime h (HBus (fetch_txns ++ [txn])) retired).
    exact (@StepUsing_Load H translate_addr_direct HartEvent (fun _ ev => ev) cfg irqs mtime h
      fetch_txns [txn] 2 (zext32 half) tlb1 ic1 W8 true rd rs (sext64 imm) bytes tlb1
      Hwait Hnone Hsource_fetch Hload). }
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus)
    as Hfetch_ok.
  assert (Hrequests : scalar_ram_macro_requests board fetch_txns).
  { eapply scalar_successful_ram_transactions_routable; eassumption. }
  assert (Hrange : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_txns).
  { eapply Forall_impl; [|exact Hrequests]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 fetch_txns sys ram
    (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) Hrequests Hfetch_bus) as Hroute.
  replace (scalar_source_board_ram sys ram) with sys in Hroute by (unfold ram; destruct sys; reflexivity).
  assert (Hserved : bus_txns_step bus (fetch_txns ++ [txn]) sys sys /\
    board_mmio_trace board (fetch_txns ++ [txn]) = [txn]).
  { split.
    - eapply bus_txns_step_append; [exact Hroute|exact Hdata_bus].
    - assert (Hfetch_device : board_mmio_trace board fetch_txns = []).
      { exact (sail_board_ram_traffic_projects_empty 0x80000000 fetch_txns Hrange). }
      rewrite board_mmio_trace_app, Hfetch_device.
      exact Hdata_mmio. }
  destruct Hserved as [Hbus Hprojection].
  assert (Hretired_empty : hart_sbuf retired = []).
  { exact (R_hart_sbuf_nil _ _ Hrelated). }
  assert (Hlabel : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus
    h sys (mkHartMacroObservation HRetired (fetch_txns ++ [txn])) retired sys).
  { replace (fetch_txns ++ [txn]) with ((fetch_txns ++ [txn]) ++ map drain_txn (hart_sbuf retired))
      by now rewrite Hretired_empty, app_nil_r.
    replace retired with (set_sbuf retired []) at 2.
    - eapply LabeledMacro with (event := HBus (fetch_txns ++ [txn])) (h1 := retired) (b1 := sys).
      + exact Hempty.
      + apply LabeledBoundaryBus.
        exact (@StepUsing_Load H translate_addr_direct (HartOutcome * HartEvent)
          SeqMacroOutcome.observe_event cfg irqs mtime h fetch_txns [txn]
          2 (zext32 half) tlb1 ic1 W8 true rd rs (sext64 imm) bytes tlb1
          Hwait Hnone Hsource_fetch Hload).
      + exact Hbus.
      + rewrite Hretired_empty. constructor.
    - destruct retired; cbn in Hretired_empty. now subst. }
  pose proof (scalar_sail_board_clint_load_macro_schedule 0x80000000 sys h retired
    (fetch_txns ++ [txn]) (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) Hretired_empty Hboard Hbus)
    as Hschedule.
  assert (Hmacro_final : sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace).
  { subst waiting final_mem. exact Hmacro. }
  pose proof (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask) as Hsoftware_irq.
  destruct (scalar_exact_board_load_finish_from_reflected_schedule_at_length
    sys h s step_no 2 entry rd value tlb1 ic1 final trace Hboundary Hwait Hsoftware_irq
    Hentry_frame Hschedule Hrelated Hfinal_cache Hend Hmacro_final) as (Hclock & Hnext_boundary & Hcontrols).
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    fetch_txns 2 (zext32 half) (Some (I_Load W8 true rd rs (sext64 imm))) tlb1 ic1 ram
    ltac:(lia) Hcoherent Hsource_fetch Hfetch_bus)) as Hcoherent_fetch.
  assert (Hretired_regs : hart_pc retired = bv_add_Z (hart_pc h) 2 /\
    hart_tlb retired = tlb1 /\ hart_icache retired = ic1).
  { unfold retired, retire_to, write_xreg. destruct (bool_decide (bv_unsigned rd = 0));
      exact (conj eq_refl (conj eq_refl eq_refl)). }
  destruct Hretired_regs as (Hpc & Htlb & Hic).
  refine (conj Hsource_fetch (conj Hprojection (conj Hlabel (conj Hpc (conj Htlb (conj Hic
    (conj Hwaiting (conj Hfinal_mem (conj Hclock (conj _ Hcontrols)))))))))).
  split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm_machine)].
  split.
  - eapply rt_trans; [exact Hreach|]. exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
  - split; [|exact Hnext_boundary].
    change (icache_byte_matches_ram ram (hart_icache retired)). now rewrite Hic.
Qed.

Theorem scalar_exact_board_compressed_w8_timer_load_retires_from_matched_fetch `{FloatOps}
    timer initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let encoding := rvc_ordinary_load_encoding half in
  let w := rvc_load_width encoding in
  let rs := rvc_load_base encoding in
  let rd := rvc_load_destination encoding in
  let imm := rvc_load_offset encoding in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let addr := scalar_board_clint_timer_address timer in
  let device_value := scalar_board_clint_timer_value timer (sys_clint sys) in
  let bytes := word_to_le_bytes W8 device_value in
  let value := le_bytes_to_sext64 W8 bytes in
  let txn := (BusLoad addr W8 RData, BusOk device_value) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let retired := retire_to (write_xreg h_read rd value) (bv_add_Z (hart_pc h) 2) in
  let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  rvc_ordinary_load_bits half ->
  w = W8 ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) (ST.F_RVC half) tlb1 fetched t_fetch ->
  bv_add (read_xreg h rs) (sext64 imm) = addr ->
  eff = PrivM ->
  pmp_check (csr_pmp cs) eff addr W8 AccLoad = true ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  fetch_instr_direct cfg h fetch_txns
    (FetchOk 2 (zext32 half) (Some (I_Load W8 true rd rs (sext64 imm))) tlb1 ic1) /\
  board_mmio_trace board (fetch_txns ++ [txn]) = [txn] /\
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus
    h sys (mkHartMacroObservation HRetired (fetch_txns ++ [txn])) retired sys /\
  hart_pc retired = bv_add_Z (hart_pc h) 2 /\ hart_tlb retired = tlb1 /\ hart_icache retired = ic1 /\
  waiting = false /\ final_mem = mem /\
  scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys_final retired final /\
  scalar_board_controls_preserved s final.
Proof.
  exact (scalar_exact_board_compressed_w8_clint_load_retires_from_matched_fetch (Some timer)
    initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace).
Qed.
