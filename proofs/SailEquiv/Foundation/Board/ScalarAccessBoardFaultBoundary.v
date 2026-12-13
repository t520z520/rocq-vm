(** * Lifting a matched instruction fetch exception to the full board boundary *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge FenceEquiv
  SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement RamChunks
  IrqEquivTimerProfile ScalarAccessUpdateMip ScalarAccessSampledNoIrq
  IrqEquivUpdateFull SailIrqUpdate MacroSchedule SailBoardInputs ClintEquiv_Profile SigEquiv
  IrqEquivSourceMipBridge IrqEquivTrapBoundary PrivEquiv_MretSretMacro
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardSoftwareMip ScalarAccessBoardCachePostlude ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardFetchFaultMacro
  ScalarAccessSupervisorTrap EcallEbreakEquiv ScalarAccessOrdinaryTrapHandler ScalarAccessOrdinaryTrapState ScalarAccessOrdinaryTrapBoardFrame
  ScalarAccessTrappedMacro LrScEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_fetch_fault_macro_from_fetch_with_frames `{FloatOps}
    ram_size sys h s step_no txns exc exception fva tlb' :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception fva in
  let outcome := HTrap false code fva in
  let delegated := (negb (bool_decide (priv = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target_priv := if delegated then ST.Supervisor else ST.Machine in
  let htrap := apply_trap (set_tlb h tlb') false code fva in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_address_exception exc exception ->
  (forall sampled, R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchFault exc fva tlb') /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Error ctx) (fetched, mem) trace /\
      R_hart (set_tlb h tlb') fetched /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    target_priv = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_board_boundary sys_final htrap final /\
    scalar_board_controls_preserved s final /\
    ST.register_lookup sail_reservation_addr_reg final =
      ST.register_lookup sail_reservation_addr_reg s.
Proof.
  intros board cfg irqs mtime ram rom s_irq handle mem bus cs priv code ctx outcome delegated vec
    target_priv htrap sys_final Hboundary HS Hwait Hnone Hkind Hfetch_op Htrace_success HEPC Hsd
    Hmachine Hvec Hclock.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware].
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  set (sampled := sample_retirement_state s_irq).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  pose proof (scalar_board_controls_through_irq_sample s) as Hsample_frame.
  assert (Hsample_cache : R_scalar_direct_translation_cache (hart_tlb h) sampled).
  { apply (scalar_direct_cache_lookup_frame (hart_tlb h) s); [|exact Hcache].
    unfold sampled. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  destruct (Hfetch_op sampled Hsample Hsample_cache
    (scalar_board_sv39_controls_frame s sampled Hsample_frame Hcontrols))
    as (Hsource & Hbus & fetched & tf & Hfetch & Hfetched & Hfetched_cache & Hframe).
  assert (Hfetched_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r fetched = ST.register_lookup r s).
  { intros r Htlb Hinc Hnot_mip. rewrite Hframe by exact Htlb.
    unfold sampled, s_irq. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (HS_fetch : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa fetched)) ('b"1") = true).
  { now rewrite Hfetched_lookup by (reflexivity || discriminate). }
  assert (Hclock_fetch : Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) fetched) target_priv = ('b"0")).
  { now rewrite Hfetched_lookup by (reflexivity || discriminate). }
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (scalar_address_exception_postlude_agrees board mem (set_tlb h tlb') fetched
    exc exception fva Hkind Hfetched Hwait HS_fetch HEPC Hsd Hmachine Hvec Hclock_fetch)
    as (handler & th & Hhandler & Hhandler_state & Hhandler_active & Htrigger & Hfinal).
  destruct (scalar_fetch_fault_macro_from_runs board cfg irqs mtime h s s_irq fetched handler
    rom ram step_no false txns exc fva tlb' ctx ti td tf th false []
    Hbuffer Hwait Hnone Hsource Hbus Hirq (R_hart_active h s_irq Hirq_rel Hwait) Hdispatch Hreenter Hfetch
    (scalar_address_exception_outcome exc exception fva Hkind) Hhandler Hhandler_active Htrigger)
    as (trace & Hsource_macro & Hmacro & Houtcome).
  set (final := tick_clock_state (interrupt_try_step_state handler)) in *.
  assert (Hfetched_dev : R_sail_board_devices sys fetched).
  { destruct Hdev as [[Hmsip Hcmp Htime] Hsig]. constructor.
    - constructor; rewrite Hfetched_lookup by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hfetched_lookup by (reflexivity || discriminate). }
  destruct (scalar_address_trap_board_frame sys htrap ram fetched priv code fva (hart_pc htrap)
    delegated Hfetched_dev) as (Hdevices_final & Hcontrols_final' & Hcache_final' & Hmip_final').
  change (handler = put_sail_nextpc
    (if delegated then supervisor_sync_store_state fetched priv (sail_pc fetched) (Z_to_bv 6 code) fva
      else sync_write_state fetched (sail_pc fetched) (Z_to_bv 6 code) fva) (hart_pc htrap))
    in Hhandler_state.
  rewrite <- Hhandler_state in Hdevices_final, Hcontrols_final', Hcache_final', Hmip_final'.
  fold final in Hdevices_final, Hcontrols_final', Hcache_final', Hmip_final'.
  assert (Hcontrols_final : scalar_board_controls_preserved s final).
  { intros r Hin. rewrite (Hcontrols_final' r Hin). unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hfetched_lookup; reflexivity || discriminate. }
  assert (Hcache_final : R_scalar_direct_translation_cache (hart_tlb htrap) final).
  { replace (hart_tlb htrap) with tlb'.
    - exact (scalar_direct_cache_lookup_frame tlb' fetched final Hcache_final' Hfetched_cache).
    - unfold htrap, apply_trap. cbn [set_tlb hart_csr hart_priv hart_pc]. fold cs priv.
      destruct (take_trap cs priv (hart_pc h) false code fva) as [[p pc] nextcs]. reflexivity. }
  assert (Hmip_final : scalar_mip_software_frame (hart_csr htrap) final).
  { eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq).
    - unfold htrap, apply_trap. cbn [set_tlb hart_csr hart_priv hart_pc].
      unfold take_trap. fold cs priv code delegated.
      cbn beta zeta. destruct delegated; reflexivity.
    - unfold htrap, apply_trap. cbn [set_tlb hart_csr hart_priv hart_pc].
      unfold take_trap. fold cs priv code delegated.
      cbn beta zeta. destruct delegated; reflexivity.
    - rewrite Hmip_final'. unfold sail_mip_raw. rewrite Hframe by discriminate.
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hrequests : scalar_ram_macro_requests board txns).
  { exact (scalar_successful_ram_transactions_routable board txns ram ram Htrace_success Hbus). }
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
    sys sys_final).
  { eapply scalar_sail_board_source_macro_realizes_sys_steps with
      (observation := mkHartMacroObservation outcome txns); try eassumption.
    exact (scalar_sail_board_ram_trace_routes ram_size). }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final htrap final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s
      htrap final ram trace Hschedule Hmacro (R_hart_sbuf_nil _ _ Hfinal) Hfinal Hdevices_final Hcache_final
      Hcontrols_final Hmip_final). }
  assert (Hreservation : ST.register_lookup sail_reservation_addr_reg final =
      ST.register_lookup sail_reservation_addr_reg s).
  { unfold final.
    rewrite Hhandler_state, scalar_trap_macro_lookup_other by reflexivity.
    transitivity (ST.register_lookup sail_reservation_addr_reg fetched).
    - destruct delegated;
        [apply supervisor_sync_store_state_frame | apply sync_write_state_frame]; discriminate.
    - apply Hfetched_lookup; reflexivity || discriminate. }
  exists final, trace. split; [exact Hsource_macro|]. split; [exact Hmacro|].
  split; [exact Houtcome|]. split; [exact Hexecution|].
  split; [|exact (conj Hcontrols_final Hreservation)].
  apply (scalar_macro_execution_boundary _ _ _ _ _ _ _ _ Hexecution). constructor; assumption.
Qed.

Theorem scalar_sail_board_fetch_fault_macro_from_fetch `{FloatOps}
    ram_size sys h s step_no txns exc exception fva tlb' :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception fva in
  let outcome := HTrap false code fva in
  let delegated := (negb (bool_decide (priv = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let target_priv := if delegated then ST.Supervisor else ST.Machine in
  let htrap := apply_trap (set_tlb h tlb') false code fva in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_address_exception exc exception ->
  (forall sampled, R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchFault exc fva tlb') /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Error ctx) (fetched, mem) trace /\
      R_hart (set_tlb h tlb') fetched /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    target_priv = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_board_boundary sys_final htrap final.
Proof.
  intros board cfg irqs mtime ram rom s_irq handle mem bus cs priv code ctx outcome delegated vec
    target_priv htrap sys_final Hboundary HS Hwait Hnone Hkind Hfetch_op Htrace_success HEPC Hsd
    Hmachine Hvec Hclock.
  destruct (scalar_sail_board_fetch_fault_macro_from_fetch_with_frames ram_size sys h s step_no
    txns exc exception fva tlb' Hboundary HS Hwait Hnone Hkind Hfetch_op Htrace_success
    HEPC Hsd Hmachine Hvec Hclock)
    as (final & trace & Hsource & Hrun & Houtcome & Hexec & Hboundary' & _ & _).
  exists final, trace. exact (conj Hsource (conj Hrun (conj Houtcome (conj Hexec Hboundary')))).
Qed.
