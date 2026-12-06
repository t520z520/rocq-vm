(** * Matched-fetch board wrapper for MRET and SRET *)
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

Import ListNotations.
Open Scope Z_scope.

Definition scalar_return_raw (sret : bool) : word32 :=
  if sret then Z_to_bv 32 0x10200073 else Z_to_bv 32 0x30200073.

Definition scalar_return_source_instruction (sret : bool) : Instr :=
  if sret then I_SRet else I_MRet.

Definition scalar_return_sail_instruction (sret : bool) : ST.instruction :=
  if sret then ST.SRET tt else ST.MRET tt.

Lemma scalar_return_decode_source sret :
  decode32 (scalar_return_raw sret) = Some (scalar_return_source_instruction sret).
Proof. destruct sret; [apply vm_decode_sret|apply vm_decode_mret]. Qed.

Lemma scalar_return_decode_sail sret :
  Sail.ext_decode (scalar_return_raw sret) =
    ST.returnM (scalar_return_sail_instruction sret).
Proof. destruct sret; [apply sail_decode_sret|apply sail_decode_mret]. Qed.

(** A matched MRET/SRET fetch supplies the generated return body, the
    exact target PC, routed source execution, and the full clocked board
    boundary. The cycle filter is tested at the resulting privilege. *)
Theorem scalar_sail_board_return_macro_from_fetch `{FloatOps}
    ram_size sys h s step_no (sret : bool) tlb ic raw fetch_bus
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
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  raw = scalar_return_raw sret ->
  fetch_instr_direct cfg h fetch_bus
    (FetchOk 4 raw (Some (scalar_return_source_instruction sret)) tlb ic) ->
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
  (forall p, Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq) p = ('b"0")) ->
  (forall p, Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq) p = ('b"0")) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HRetired fetch_bus) h_final ram /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) step_no false
      s mem false trace HRetired /\
    sail_pc final = hart_pc return_hart /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final /\
    scalar_board_controls_preserved s final /\
    R_wfi_boundary h_final final /\
    (R_sail_reservation (hart_reservation h) s -> R_sail_reservation (hart_reservation h_final) final).
Proof.
  intros board cfg irqs mtime ram rom mem s_irq sampled h_read body_in return_hart h_final
    sys_final Hboundary HS Hwait Hpending Hraw Hsource_fetch Hram_bus Hsuccess Hmatched
    Hmret Hsret Hmcycle_filter Hminstret_filter.
  subst raw.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdevices Hcache Hcontrols Hsoftware].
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
  exists final, sail_trace. split; [exact Hlabel|]. split; [exact Hmacro|].
  split; [exact Houtcome|]. split.
  - symmetry. exact (R_hart_pc _ _ Hrelated_final).
  - split; [exact Hexecution|]. split.
    + apply (scalar_macro_execution_boundary _ _ _ _ _ _ _ _ Hexecution). constructor; assumption.
    + split; [exact Hcontrols_final|]. split.
      * apply R_wfi_boundary_active. exact Hwait_return.
      * unfold R_sail_reservation. intro Hreservation.
        assert (Hsource_reservation : hart_reservation h_final = hart_reservation h).
        { unfold h_final, return_hart, scalar_return_hart. destruct sret; reflexivity. }
        rewrite Hsource_reservation. unfold final.
        rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other, Hreturn_frame
          by (reflexivity || discriminate).
        unfold body_in, put_sail_nextpc.
        rewrite register_lookup_set_other, Hfetch_frame by (reflexivity || discriminate).
        unfold sampled, s_irq.
        rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
          by reflexivity. exact Hreservation.
Qed.
