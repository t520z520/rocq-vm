(** * Exact-PMA retirement and replay of MRET and SRET *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPostlude
  PCBridge ClockBridge TryStepSuccess HartStateEquiv MisaPreservation
  PrivEquiv_MretSret PrivEquiv_MretSretMacro ScalarAccessReturnBody
  ScalarAccessCommittedRetirement ScalarAccessBoardIntWrite ScalarAccessUpdateMip
  ScalarAccessPmaRangeComposition
  ScalarAccessSampledNoIrq SailIrqUpdate ScalarAccessBoardBoundary
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls ScalarAccessBoardSoftwareMip
  ScalarAccessDirectTranslationCache ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro
  ScalarAccessFetchDataFrame SailScalarPhysicalBus SailPhysicalBus ScalarAccessBoardPostlude
  ScalarAccessBoardCachePostlude ScalarAccessCounterGates ScalarPagingProfilePreservation
  SatpModePreservation MemComposition IrqEquivUpdateFull IrqEquivTimerProfile
  MachineRegisterEquiv ScalarAccessRetiredMacro ScalarAccessMacroObservation
  SeqMacro SeqMacroOutcome BoundaryOutcomeAgreement StoreBuffer
  ScalarAccessBoardTranslationProfile ScalarAccessSourceRamTrace SigEquiv
  ClintEquiv_Profile IrqEquivSourceMipBridge FenceEquiv SailBoardInputs LrScEquiv WfiBoundary.

From RocqVMProofs.SailEquiv Require Import SailRunDeterminism MacroSchedule ICacheBoundary
  ScalarAccessBoardReturn ScalarAccessBoardDispatchReturn ScalarAccessReachableReturnProfile
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardInitialBare ScalarAccessBoardReachableProfile
  ScalarAccessBoardReachableFetch BoardCurrentPcAlignment JumpAlignment.
From RocqVMProofs.SailEquiv Require ActualResetRHart.
Import ListNotations.
Open Scope Z_scope.

(** A matched MRET/SRET fetch supplies the generated return body, the
    exact target PC, routed source execution, and the full clocked board
    boundary. The cycle filter is tested at the resulting privilege. *)
Theorem scalar_exact_board_xret_from_matched_fetch_with_controls `{FloatOps}
    ram_size sys h s step_no (sret : bool) tlb ic fetch_bus
    fetched fetch_trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let mem := mkSailPhysicalMemory rom ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let h_read := set_icache (set_tlb h tlb) ic in
  let body_in := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let return_hart := scalar_return_hart h_read sret in
  let h_final := set_csr return_hart (bump_counters true (hart_csr return_hart)) in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h fetch_bus
    (FetchOk 4 (scalar_return_raw sret) (Some (scalar_return_source_instruction sret)) tlb ic) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) fetch_bus ram ram ->
  Forall scalar_ram_load_store_success fetch_bus ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
    (sampled, mem) (ST.F_Base (scalar_return_raw sret)) (fetched, mem) fetch_trace /\
    R_scalar_direct_translation_cache tlb fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) ->
  (sret = false ->
    hart_priv h = PrivM /\
    bv_extract 11 2 (csr_mstatus (hart_csr h)) <> Z_to_bv 2 2 /\
    bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
    bv_bit (csr_misa (hart_csr h)) 20 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_mepc (hart_csr h))) ->
  (sret = true ->
    (hart_priv h = PrivM \/
      (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit = false)) /\
    bv_bit (csr_misa (hart_csr h)) 18 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_sepc (hart_csr h))) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HRetired fetch_bus) h_final ram /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) step_no false
      s mem false trace HRetired /\
    sail_pc final = hart_pc return_hart /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary ram_size sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime ram rom mem s_irq sampled h_read body_in return_hart h_final
    sys_final Hboundary Hwait Hpending Hsource_fetch Hram_bus Hsuccess Hmatched Hmret Hsret.
  pose proof (scalar_exact_board_boundary_misa sys h s ram_size Hboundary) as Hmisa_value.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdevices Hcache Hcontrols Hsoftware
    Hwaiting Hreservation Hzero Hmisa Hmhartid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa_value; reflexivity).
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { unfold s_irq. destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  assert (Hmcycle_filter : forall p, Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq) p = ('b"0")).
  { intros p. exact (proj1 (scalar_board_clock_filter_bits_clear _ p Hzero_irq)). }
  assert (Hminstret_filter : forall p, Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq) p = ('b"0")).
  { intros p. exact (proj2 (scalar_board_clock_filter_bits_clear _ p Hzero_irq)). }
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hrel HS Hdevices Hsoftware) as (tirq & Hirq & Hirq_rel & Hmip & Hmask).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hpending) as (td & Hdispatch).
  rename fetch_trace into tf.
  destruct Hmatched as (Hfetch & Hcache_fetch & Hfetch_frame).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched body_in tlb ic
    Hirq_rel Hfetch_frame ltac:(intros; reflexivity))
    as (_ & Hlanding & Hbody_related & Hnext_sequential & Hbody_frame).
  assert (Hbody_related' : R_hart h_read body_in).
  { exact Hbody_related. }
  destruct (scalar_return_body_state_certificate h_read body_in sret Hbody_related'
    Hmret Hsret) as (s_body & t_body & Hcert).
  destruct Hcert as [Hsmall_run [Htarget [Hbody_hart Hreturn_frame]]].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hsmall_run) as Hexecute.
  assert (Hmisa_fetch : ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s).
  { rewrite Hfetch_frame by discriminate. unfold sampled, s_irq.
    rewrite sample_retirement_lookup_other by reflexivity.
    now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  assert (Hdecode : forall sd,
      ST.register_lookup sail_r_misa sd = ST.register_lookup sail_r_misa s ->
      exists tr, sail_run (with_registers reject_effects) (Sail.ext_decode (scalar_return_raw sret))
        sd (scalar_return_sail_instruction sret) sd tr).
  { intros sd _. rewrite scalar_return_decode_sail.
    eexists. constructor. }
  assert (Hactive_run : exists info tr, sail_run (sail_scalar_physical_effects board)
      (Sail.run_hart_active step_no) (sampled, mem)
      (ST.Step_Execute (Sail.RETIRE_SUCCESS, info)) (s_body, mem) tr).
  { destruct (scalar_sail_base_write_active board mem s sampled fetched s_body step_no (scalar_return_raw sret)
      (scalar_return_sail_instruction sret) td tf t_body Hdecode Hmisa_fetch Hlanding
      Hdispatch Hfetch Hexecute) as (info & tr & Hrun). eauto. }
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { exact (R_hart_active h s_irq Hirq_rel Hwait). }
  assert (Hwait_return : hart_wait return_hart = false).
  { unfold return_hart, scalar_return_hart. destruct sret; exact Hwait. }
  assert (Hbody_active : ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt).
  { pose proof (R_hart_active return_hart _ Hbody_hart Hwait_return) as Hactive_pc.
    unfold put_sail_pc in Hactive_pc.
    now rewrite register_lookup_set_other in Hactive_pc by reflexivity. }
  assert (Hbody_no_trigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None).
  { destruct (R_hart_boundary_rel return_hart
      (put_sail_pc s_body (sail_nextpc s_body)) Hbody_hart) as [_ Htrig _ _].
    rewrite <- Htrig. unfold put_sail_pc.
    symmetry. apply register_lookup_set_other. reflexivity. }
  destruct Hactive_run as (info & ta & Hactive_run).
  destruct (sail_scalar_macro_retired_from_active board step_no false s mem s_irq s_body mem
    info tirq ta Hirq Hactive_irq Hactive_run Hbody_active Hbody_no_trigger)
    as (sail_trace & Hmacro).
  assert (Hcounter_inhibit_body : R_counter_inhibit (hart_csr return_hart)
      (put_sail_pc s_body (sail_nextpc s_body))).
  { exact (R_hart_counter_inhibit _ _ Hbody_hart). }
  assert (Hcounter_inhibit_sbody : R_counter_inhibit (hart_csr return_hart) s_body).
  { unfold R_counter_inhibit in *. rewrite Hcounter_inhibit_body.
    unfold put_sail_pc.
    exact (@register_lookup_set_other sail_pc_reg sail_mcountinhibit_reg
      (sail_nextpc s_body) s_body eq_refl). }
  assert (Hmcyclecfg_body : ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_body =
      ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq).
  { rewrite Hreturn_frame with (r := ST.R_bitvector_64 ST.mcyclecfg) by
      (repeat first [reflexivity|discriminate]).
    unfold body_in, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    rewrite Hfetch_frame by discriminate. unfold sampled.
    now rewrite sample_retirement_lookup_other by reflexivity. }
  assert (Hnew_priv_filter : Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_body)
      (ST.register_lookup sail_priv_reg s_body) = ('b"0")).
  { rewrite Hmcyclecfg_body. apply Hmcycle_filter. }
  assert (Hcycle : clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
      negb (bv_bit (csr_mcountinhibit (hart_csr return_hart)) 0)).
  { eapply clock_gate_agrees; eassumption. }
  assert (Hold_inhibit : csr_mcountinhibit (hart_csr h) =
      csr_mcountinhibit (hart_csr return_hart)).
  { unfold return_hart, scalar_return_hart. destruct sret; reflexivity. }
  assert (Hold_inhibit_irq : R_counter_inhibit (hart_csr h) s_irq).
  { exact (R_hart_counter_inhibit h s_irq Hirq_rel). }
  assert (Hold_retire_filter : Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
      (ST.register_lookup sail_priv_reg s_irq) = ('b"0")).
  { apply Hminstret_filter. }
  assert (Hretire : ST.register_lookup sail_minstret_increment_reg s_body =
      negb (bv_bit (csr_mcountinhibit (hart_csr return_hart)) 2)).
  { rewrite Hreturn_frame with (r := sail_minstret_increment_reg) by
      (repeat first [reflexivity|discriminate]).
    unfold body_in, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    rewrite Hfetch_frame by discriminate.
    unfold sampled. rewrite sample_retirement_latch.
    rewrite <- Hold_inhibit.
    exact (retire_gate_agrees (hart_csr h) s_irq (ST.register_lookup sail_priv_reg s_irq)
      Hold_inhibit_irq Hold_retire_filter). }
  assert (Hrelated_final : R_hart h_final (tick_clock_state (successful_try_step_state s_body))).
  { eapply scalar_committed_body_retires; try eassumption. }
  assert (Hsource_step : hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus fetch_bus) h_final).
  { unfold h_final, return_hart, scalar_return_hart.
    destruct sret eqn:Hkind.
    - destruct (Hsret eq_refl) as (Hpriv & _).
      change (hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
        (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus fetch_bus)
        (set_wait (sret_post_state h tlb ic) (hart_wait h))).
      rewrite Hwait.
      replace (set_wait (sret_post_state h tlb ic) false) with (sret_post_state h tlb ic).
      + unfold sret_post_state. eapply StepUsing_SRET; eassumption.
      + unfold sret_post_state. destruct (exec_sret (hart_csr h)) as [[p pc] cs]. reflexivity.
    - destruct (Hmret eq_refl) as (Hpriv & _).
      change (hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
        (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus fetch_bus)
        (set_wait (mret_post_state h tlb ic) (hart_wait h))).
      rewrite Hwait.
      replace (set_wait (mret_post_state h tlb ic) false) with (mret_post_state h tlb ic).
      + unfold mret_post_state. eapply StepUsing_MRET; eassumption.
      + unfold mret_post_state. destruct (exec_mret (hart_csr h)) as [[p pc] cs]. reflexivity. }
  assert (Hempty : hart_sbuf h_final = []) by (unfold h_final, return_hart, scalar_return_hart; destruct sret; exact Hbuffer).
  assert (Hlabel : hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HRetired fetch_bus) h_final ram).
  { assert (Hsame : set_sbuf h_final [] = h_final)
      by (destruct h_final; cbn in Hempty; now subst).
    rewrite <- Hsame.
    replace fetch_bus with (fetch_bus ++ map drain_txn (hart_sbuf h_final))
      by now rewrite Hempty, app_nil_r.
    eapply LabeledMacro with (event := HBus fetch_bus) (h1 := h_final) (b1 := ram).
    - exact Hbuffer.
    - apply LabeledBoundaryBus. exact Hsource_step.
    - exact Hram_bus.
    - rewrite Hempty. constructor. }
  assert (Hram_requests : scalar_ram_macro_requests board fetch_bus).
  { exact (scalar_successful_ram_transactions_routable board fetch_bus ram ram Hsuccess Hram_bus). }
  assert (Hschedule : clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
      sys sys_final).
  { eapply scalar_sail_board_source_macro_realizes_sys_steps with
      (observation := mkHartMacroObservation HRetired fetch_bus).
    - exact (scalar_sail_board_ram_trace_routes ram_size).
    - exact Hsingle.
    - exact Hhart0.
    - exact Hram_requests.
    - exact Hlabel. }
  set (final := tick_clock_state (successful_try_step_state s_body)).
  assert (Hdevices_final : R_sail_board_devices sys_final final).
  { unfold final. apply (scalar_successful_postlude_ticks_board_devices sys).
    assert (Hdevices_in : R_sail_board_devices sys body_in).
    { eapply scalar_fetch_data_preserves_board_devices with (s := s) (fetched := fetched);
        [exact Hfetch_frame|intros; reflexivity|exact Hdevices]. }
    destruct Hdevices_in as [[Hmsip Hcmp Htime] Hsignals]. constructor.
    - constructor; rewrite Hreturn_frame by discriminate; assumption.
    - unfold R_sail_sig in *. now rewrite !Hreturn_frame by discriminate. }
  assert (Htlb_final : hart_tlb h_final = tlb).
  { unfold h_final, return_hart, scalar_return_hart. destruct sret; reflexivity. }
  assert (Hcache_final : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. eapply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hcache_fetch].
    unfold final. rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite Hreturn_frame by discriminate.
    unfold body_in, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hcontrols_final : scalar_board_controls_preserved s final).
  { assert (Hcontrols_in : scalar_board_controls_preserved s body_in).
    { eapply scalar_board_controls_through_translation; [exact Hfetch_frame|intros; reflexivity]. }
    intros r Hin. unfold final. rewrite (scalar_board_controls_through_clock _ r Hin).
    pose proof (Hcontrols_in r Hin) as Hlookup.
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      now rewrite Hreturn_frame by discriminate. }
  assert (Hsoftware_final : scalar_mip_software_frame (hart_csr h_final) final).
  { eapply scalar_software_mip_frame_congr with (cs := hart_csr h) (s := s_irq).
    - unfold h_final, return_hart, scalar_return_hart. destruct sret; reflexivity.
    - unfold h_final, return_hart, scalar_return_hart. destruct sret; reflexivity.
    - unfold final, sail_mip_raw, r_mip.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite Hreturn_frame by discriminate.
      unfold body_in, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
      rewrite Hfetch_frame by discriminate.
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final h_final final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s h_final
      final ram sail_trace Hschedule Hmacro Hempty Hrelated_final Hdevices_final Hcache_final
      Hcontrols_final Hsoftware_final). }
  assert (Houtcome : sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
    step_no false s mem false sail_trace HRetired).
  { eapply sail_scalar_macro_observes_active; try eassumption.
    rewrite (R_hart_active h s Hrel Hwait). reflexivity. }
  assert (Hreservation_final : R_sail_reservation (hart_reservation h_final) final).
  { unfold R_sail_reservation in Hreservation |- *.
    assert (Hsource_reservation : hart_reservation h_final = hart_reservation h).
    { unfold h_final, return_hart, scalar_return_hart. destruct sret; reflexivity. }
    rewrite Hsource_reservation. unfold final.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other, Hreturn_frame
      by (reflexivity || discriminate).
    unfold body_in, put_sail_nextpc.
    rewrite register_lookup_set_other, Hfetch_frame by (reflexivity || discriminate).
    unfold sampled, s_irq.
    rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. exact Hreservation. }
  assert (Hid_final : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
  { unfold final.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other, Hreturn_frame
      by (reflexivity || discriminate).
    unfold body_in, put_sail_nextpc.
    rewrite register_lookup_set_other, Hfetch_frame by (reflexivity || discriminate).
    unfold sampled, s_irq.
    rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. exact Hmhartid. }
  assert (Hclocked : scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final).
  { exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hexecution Hcontrols_final). }
  exists final, sail_trace. split; [exact Hlabel|]. split; [exact Hmacro|].
  split; [exact Houtcome|]. split.
  - symmetry. exact (R_hart_pc _ _ Hrelated_final).
  - split; [exact Hclocked|].
    split; [|exact Hcontrols_final].
    constructor; try assumption.
    + intros hid Hhid.
      change (<[0%nat := h_final]> (sys_harts sys) !! hid = None).
      rewrite lookup_insert_ne by congruence. now apply Hsingle.
    + change (<[0%nat := h_final]> (sys_harts sys) !! 0%nat = Some h_final). apply lookup_insert_eq.
    + eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
      intros r Hin. apply Hcontrols_final.
      unfold scalar_exact_board_sv39_control_registers in Hin.
      unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto.
    + apply R_wfi_boundary_active. exact Hwait_return.
    + exact (scalar_board_clock_filters_preserved s final Hcontrols_final Hzero).
    + exact (scalar_board_silent_schedule_preserves_misa board sys sys_final Hschedule Hmisa).
Qed.

Theorem scalar_exact_board_xret_from_matched_fetch `{FloatOps}
    ram_size sys h s step_no (sret : bool) tlb ic fetch_bus
    fetched fetch_trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let rom := sys_rom sys in
  let mem := mkSailPhysicalMemory rom ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let h_read := set_icache (set_tlb h tlb) ic in
  let body_in := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let return_hart := scalar_return_hart h_read sret in
  let h_final := set_csr return_hart (bump_counters true (hart_csr return_hart)) in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h fetch_bus
    (FetchOk 4 (scalar_return_raw sret) (Some (scalar_return_source_instruction sret)) tlb ic) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) fetch_bus ram ram ->
  Forall scalar_ram_load_store_success fetch_bus ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
    (sampled, mem) (ST.F_Base (scalar_return_raw sret)) (fetched, mem) fetch_trace /\
    R_scalar_direct_translation_cache tlb fetched /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) ->
  (sret = false ->
    hart_priv h = PrivM /\
    bv_extract 11 2 (csr_mstatus (hart_csr h)) <> Z_to_bv 2 2 /\
    bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
    bv_bit (csr_misa (hart_csr h)) 20 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_mepc (hart_csr h))) ->
  (sret = true ->
    (hart_priv h = PrivM \/
      (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit = false)) /\
    bv_bit (csr_misa (hart_csr h)) 18 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_sepc (hart_csr h))) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HRetired fetch_bus) h_final ram /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) step_no false
      s mem false trace HRetired /\
    sail_pc final = hart_pc return_hart /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary ram_size sys_final h_final final.
Proof.
  intros board cfg irqs mtime ram rom mem s_irq sampled h_read body_in return_hart h_final
    sys_final Hboundary Hwait Hpending Hsource_fetch Hram_bus Hsuccess Hmatched Hmret Hsret.
  destruct (scalar_exact_board_xret_from_matched_fetch_with_controls ram_size sys h s step_no
    sret tlb ic fetch_bus fetched fetch_trace Hboundary Hwait Hpending Hsource_fetch Hram_bus
    Hsuccess Hmatched Hmret Hsret) as (final & trace & Hmain & Hrun & Hobserve & Hpc & Hclock & Hnext & _).
  exists final, trace.
  exact (conj Hmain (conj Hrun (conj Hobserve (conj Hpc (conj Hclock Hnext))))).
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_xret_permitted s (sret : bool) : Prop :=
  let priv := ST.register_lookup sail_priv_reg s in
  if sret then priv = ST.Machine \/
    (priv = ST.Supervisor /\
      bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) mstatus_TSR_bit = false)
  else priv = ST.Machine.

Local Lemma scalar_exact_board_xret_permission_reflect h s sret :
  R_hart h s ->
  scalar_exact_board_xret_permitted s sret ->
  scalar_return_permitted h sret.
Proof.
  intro Hrelated.
  pose proof (R_hart_privilege h s Hrelated) as Hpriv.
  change (ST.register_lookup sail_priv_reg s = sail_privilege_of (hart_priv h)) in Hpriv.
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs h s Hrelated)) as Hstatus.
  unfold scalar_exact_board_xret_permitted, scalar_return_permitted.
  rewrite Hpriv, Hstatus.
  destruct sret, (hart_priv h); cbn; intuition discriminate.
Qed.

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_xret_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists sret fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem)
      (ST.F_Base (scalar_return_raw sret)) (fetched, mem) trace /\
    scalar_exact_board_xret_permitted s sret).

Theorem scalar_exact_board_xret_round i sys h s :
  related sys h s ->
  scalar_exact_board_xret_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (_ & _ & Hactive & Hdispatch & sret & actual_fetched & actual_trace & Hactual & Hperm).
  destruct Hrelated as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_board_xret_permission_reflect h s sret
    (scalar_exact_boundary_hart _ _ _ _ Hboundary) Hperm) as Hallowed.
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
  assert (Hwait : hart_wait h = false).
  { exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive). }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  pose proof Hreach as Hprofile. unfold scalar_board_reset_sys in Hprofile.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys h Hprofile Hlookup) as (_ & Hpaging & Hsatp & _ & Hpmp).
  destruct (reachable_board_current_pc_bit0_clear board ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys eq_refl Hprofile) as [_ Hpc].
  pose proof (scalar_pc_half_alignment_of_bit0_clear (hart_pc h) (Hpc 0%nat h Hlookup)) as Haligned.
  destruct (reachable_hart_return_csrs board ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys 0%nat h Hprofile Hlookup)
    as (Hmpp & Hmpv & HU & HS & Hsd & Hmepc & Hsepc).
  assert (Hmret : sret = false ->
    hart_priv h = PrivM /\
    bv_extract 11 2 (csr_mstatus (hart_csr h)) <> Z_to_bv 2 2 /\
    bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
    bv_bit (csr_misa (hart_csr h)) 20 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_mepc (hart_csr h))).
  { intros ->. exact (conj Hallowed (conj Hmpp (conj Hmpv (conj HU (conj Hsd Hmepc))))). }
  assert (Hsret : sret = true ->
    (hart_priv h = PrivM \/
      (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit = false)) /\
    bv_bit (csr_misa (hart_csr h)) 18 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_sepc (hart_csr h))).
  { intros ->. exact (conj Hallowed (conj HS (conj Hsd Hsepc))). }
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hpmp Hcoherent Haligned)
    as (txns & source & result & tlb & fetched & canonical & Htrace & Hmatch).
  destruct Hmatch as (Hsource & Hbus & Hagree & Hcanonical & _ & Hfetched_cache & Hframe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical Hactual) as (Hresult & _ & _).
  rewrite Hresult in Hagree, Hcanonical. inversion Hagree; subst.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 (scalar_return_raw sret) _ tlb ic (sys_ram sys)
    ltac:(lia) Hcoherent Hsource Hbus) as [Hicache _].
  rewrite scalar_return_decode_source in Hsource.
  destruct (scalar_exact_board_xret_from_matched_fetch 0x80000000 sys h s (input_step_no i)
    sret tlb ic txns fetched canonical Hboundary Hwait Hnone Hsource Hbus Htrace
    (conj Hcanonical (conj Hfetched_cache Hframe)) Hmret Hsret)
    as (final & trace & _ & Hrun & _ & _ & [[Hschedule _ _] _] & Hexact).
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (return_hart := scalar_return_hart h_read sret).
  set (h' := set_csr return_hart (bump_counters true (hart_csr return_hart))).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', return_hart, h_read, scalar_return_hart. destruct sret; exact Hicache.
Qed.

End Replay.
