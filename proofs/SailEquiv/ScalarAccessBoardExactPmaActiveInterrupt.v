(** * Active interrupts at the exact-PMA board boundary *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailRunDeterminism SailPhysicalBus SailScalarPhysicalBus SailBoardInputs SailIrqUpdate
  ClockBridge PCBridge FenceEquiv HartStateEquiv MachineRegisterEquiv LrScEquiv WfiBoundary
  WfiEquiv_EntryMacro ICacheBoundary ClintEquiv_Profile SigEquiv MacroSchedule
  EcallEbreakEquiv IrqEquivSelect IrqEquivPriorityDispatch IrqEquivUpdateFull
  IrqEquivTimerProfile IrqEquivSourceMipBridge IrqEquivMtiFullState IrqEquivTrapBoundary
  PrivEquiv_MretSretMacro TrapEquivEntry TrapEquivProjection TrapEquivSupervisor
  SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardInitialBare
  ScalarAccessBoardBeforeFetchClockMisa BoardCurrentPcAlignment
  ScalarAccessBoardInterruptMacro ScalarAccessPmaRangeComposition
  ScalarAccessMachineIrqHandler ScalarAccessMachineIrqHart
  ScalarAccessSupervisorInterruptRun ScalarAccessSupervisorIrqHart
  ScalarAccessUpdateMip ScalarAccessBoardSoftwareMip ScalarAccessTrappedMacro
  ScalarAccessSampledNoIrq ScalarAccessNoIrqDispatch
  ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude
  ScalarAccessBoardControls ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require ActualResetRHart SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition irq_frame_registers :=
  scalar_board_control_registers ++
  [r_msip; r_mtimecmp; sail_mtime_reg;
   ST.R_bitvector_1 ST.sig_msip; ST.R_bitvector_1 ST.sig_meip;
   ST.R_bitvector_1 ST.sig_seip; ST.R_bitvector_1 ST.sig_ssip;
   sail_tlb_reg; r_mip; sail_reservation_addr_reg;
   ST.R_bitvector_64 ST.mhartid; SailPostlude.sail_hart_state_reg;
   SailPostlude.sail_written_trigger_index_reg].

Local Ltac irq_frame_member :=
  unfold irq_frame_registers, scalar_board_control_registers; simpl; tauto.

Local Lemma scalar_interrupt_source_frames h irq :
  let next := apply_trap h true (interrupt_code irq) (Z_to_bv 64 0) in
  hart_tlb next = hart_tlb h /\
  hart_icache next = hart_icache h /\
  hart_reservation next = hart_reservation h /\
  csr_mip_sw (hart_csr next) = csr_mip_sw (hart_csr h) /\
  sstc_enabled (hart_csr next) = sstc_enabled (hart_csr h) /\
  hart_wait next = false.
Proof.
  unfold apply_trap, take_trap. cbn beta zeta.
  destruct (_ && _); repeat split; reflexivity.
Qed.

Local Theorem scalar_exact_board_interrupt_from_raw_handler `{FloatOps}
    ram_size sys h s step_no irq raw_handler :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let intr := sail_interrupt_of irq in
  let target := sail_target_of_source_irq (hart_csr h) (hart_priv h) irq in
  let code := interrupt_code irq in
  let next := apply_trap h true code (Z_to_bv 64 0) in
  let handler := put_sail_nextpc raw_handler (hart_pc next) in
  let committed := interrupt_try_step_state handler in
  let final := tick_clock_state committed in
  let sys' := scalar_source_board_tick (scalar_source_board next sys (sys_ram sys)) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = Some irq ->
  (exists tr, sail_run (sail_scalar_physical_effects board) (Sail.handle_interrupt intr target)
    (sampled, mem) tt (handler, mem) tr) ->
  R_hart (trap_body_hart h true code (Z_to_bv 64 0))
    (put_sail_pc raw_handler (hart_pc (trap_body_hart h true code (Z_to_bv 64 0)))) ->
  ST.register_lookup sail_priv_reg raw_handler = target ->
  (forall r, In r irq_frame_registers ->
    ST.register_lookup r raw_handler = ST.register_lookup r sampled) ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation (HTrap true code (Z_to_bv 64 0)) []) next (sys_ram sys) /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem false trace (HTrap true code (Z_to_bv 64 0)) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' next final /\
    R_scalar_exact_board_boundary ram_size sys' next final.
Proof.
  intros board cfg irqs mtime mem bus s_irq sampled intr target code next handler committed
    final sys' Hboundary Hwait Hselected (th & Hhandler) Hbody Hpriv Hframe.
  pose proof (scalar_exact_board_boundary_misa sys h s ram_size Hboundary) as Hmisa_value.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware
    Hsaved Hreserve Hzero Hmisa Hid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa_value; reflexivity).
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { unfold s_irq. rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity.
    exact (R_hart_active h s Hrel Hwait). }
  assert (Hafter : ST.register_lookup SailPostlude.sail_hart_state_reg handler = ST.HART_ACTIVE tt).
  { unfold handler, put_sail_nextpc.
    rewrite register_lookup_set_other by reflexivity.
    rewrite Hframe by irq_frame_member.
    exact (R_hart_active h sampled (R_hart_sample_retirement h s_irq Hirq_rel) Hwait). }
  assert (Htrigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg handler = None).
  { unfold handler, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    rewrite Hframe by irq_frame_member.
    exact (R_hart_no_trigger_index h sampled (R_hart_sample_retirement h s_irq Hirq_rel)). }
  destruct (scalar_sail_sampled_interrupt_dispatch board h s_irq mem irqs mtime irq
    Hirq_rel HS_irq Hmip Hmask Hselected) as (td & Hdispatch).
  destruct (scalar_sail_run_hart_active_pending_interrupt board mem sampled step_no
    intr target td Hdispatch) as (tb & Hactive).
  destruct (scalar_sail_interrupt_macro_from_handler board step_no false
    s mem s_irq handler irq target ti tb th Hirq Hactive_irq Hactive Hhandler Hafter Htrigger)
    as (trace & Hrun & Hobserved & _).
  assert (Hcommitted : forall r, In r irq_frame_registers ->
    ST.register_lookup r committed = ST.register_lookup r sampled).
  { intros r Hin.
    unfold committed, handler, interrupt_try_step_state, put_sail_pc, put_sail_nextpc.
    assert (Hr : ST.register_beq r SailPostlude.sail_written_event_index_reg = false /\
      ST.register_beq r sail_pc_reg = false /\ ST.register_beq r sail_nextpc_reg = false).
    { unfold irq_frame_registers, scalar_board_control_registers in Hin.
      repeat destruct Hin as [<-|Hin]; try contradiction; repeat split; reflexivity. }
    destruct Hr as (Hevent & Hpc & Hnextpc).
    rewrite SailPostlude.sail_postlude_dispatch_lookup_other by exact Hevent.
    rewrite register_lookup_set_other by exact Hpc.
    rewrite register_lookup_set_other by exact Hnextpc.
    now apply Hframe. }
  assert (Hcommitted_before : forall r, In r irq_frame_registers ->
    ST.register_beq r r_mip = false -> ST.register_lookup r committed = ST.register_lookup r s).
  { intros r Hin Hr. rewrite Hcommitted by exact Hin. unfold sampled, s_irq.
    assert (Hinc : ST.register_beq r sail_minstret_increment_reg = false).
    { unfold irq_frame_registers, scalar_board_control_registers in Hin.
      repeat destruct Hin as [<-|Hin]; try contradiction; reflexivity. }
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (Hfinal_before : forall r, In r irq_frame_registers ->
    ST.register_beq r r_mip = false -> ST.register_beq r sail_mtime_reg = false ->
    ST.register_lookup r final = ST.register_lookup r s).
  { intros r Hin Hneq_mip Hneq_time.
    assert (Hneq_cycle : ST.register_beq r sail_mcycle_reg = false).
    { unfold irq_frame_registers, scalar_board_control_registers in Hin.
      repeat destruct Hin as [<-|Hin]; try contradiction; reflexivity. }
    unfold final. rewrite tick_clock_lookup_other by assumption.
    now apply Hcommitted_before. }
  assert (Hcommitted_priv : ST.register_lookup sail_priv_reg committed = target).
  { unfold committed, handler, interrupt_try_step_state, put_sail_pc, put_sail_nextpc.
    now rewrite SailPostlude.sail_postlude_dispatch_lookup_other, !register_lookup_set_other
      by reflexivity. }
  assert (Hrelated : R_hart next final).
  { assert (Hnext : next = tick_waiting_hart (trap_body_hart h true code (Z_to_bv 64 0))).
    { unfold next, apply_trap, trap_body_hart.
      destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) true code
        (Z_to_bv 64 0)) as [[priv' pc'] cs'].
      unfold tick_waiting_hart. now rewrite Hwait. }
    unfold final. rewrite Hnext. apply R_hart_waiting_tick.
    - unfold committed, handler. apply R_hart_nonretiring_pc_commit.
      rewrite Hnext. exact Hbody.
    - rewrite Hcommitted_priv, Hcommitted_before by (first [irq_frame_member | reflexivity]).
      exact (proj1 (scalar_board_clock_filter_bits_clear s target Hzero)). }
  destruct (scalar_interrupt_source_frames h irq) as (Htlb & _ & Hres & Hsw & Hstce & Hactive_source).
  assert (Hdev_final : R_sail_board_devices sys' final).
  { destruct Hdev as [[Hmsip Hcmp Htime] Hsignals]. constructor.
    - change (R_clint_hart_zero (clint_tick (sys_clint sys)) (tick_clock_state committed)).
      apply clint_clock_tick_preserves_R_hart_zero. constructor;
        rewrite Hcommitted_before by (first [irq_frame_member | reflexivity]); assumption.
    - unfold R_sail_sig in *. rewrite !Hfinal_before by (first [irq_frame_member | reflexivity]).
      exact Hsignals. }
  assert (Hcontrols_final : scalar_board_controls_preserved s final).
  { intros r Hin. unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hfinal_before; first [irq_frame_member | reflexivity]. }
  assert (Hcache_final : R_scalar_direct_translation_cache (hart_tlb next) final).
  { change (hart_tlb next = hart_tlb h) in Htlb. rewrite Htlb.
    apply scalar_direct_cache_lookup_frame with (s := s); [|exact Hcache].
    apply Hfinal_before; first [irq_frame_member | reflexivity]. }
  assert (Hsoftware_final : scalar_mip_software_frame (hart_csr next) final).
  { eapply scalar_software_mip_frame_congr with (cs := hart_csr h) (s := s_irq).
    - exact Hsw.
    - exact Hstce.
    - unfold sail_mip_raw, final. rewrite tick_clock_lookup_other by reflexivity.
      rewrite Hcommitted by irq_frame_member. unfold sampled.
      now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hsource : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus
      h (sys_ram sys) (mkHartMacroObservation (HTrap true code (Z_to_bv 64 0)) []) next (sys_ram sys)).
  { exact (scalar_source_interrupt_macro cfg irqs mtime bus h (sys_ram sys) irq Hbuffer Hwait Hselected). }
  assert (Hschedule : clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after) sys sys').
  { eapply scalar_sail_board_source_macro_realizes_sys_steps
      with (observation := mkHartMacroObservation (HTrap true code (Z_to_bv 64 0)) []);
      try eassumption.
    - exact (scalar_sail_board_ram_trace_routes ram_size).
    - constructor. }
  assert (Hclocked : scalar_board_clocked_macro_execution board step_no sys h s sys' next final).
  { apply scalar_board_clocked_macro_from_controls; [|exact Hcontrols_final].
    exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s next final
      (sys_ram sys) trace Hschedule Hrun (R_hart_sbuf_nil _ _ Hrelated) Hrelated Hdev_final
      Hcache_final Hcontrols_final Hsoftware_final). }
  exists trace. split; [exact Hsource|]. split; [exact Hrun|].
  split; [exact Hobserved|]. split; [exact Hclocked|].
  constructor; try assumption.
  - intros hid Hhid.
    change (<[0%nat := next]> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  - change (<[0%nat := next]> (sys_harts sys) !! 0%nat = Some next). apply lookup_insert_eq.
  - exact (R_hart_sbuf_nil _ _ Hrelated).
  - eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hcontrols_final.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; simpl; tauto.
  - now apply R_wfi_boundary_active.
  - change (hart_reservation next = hart_reservation h) in Hres. rewrite Hres.
    unfold R_sail_reservation in *. rewrite Hfinal_before by (first [irq_frame_member | reflexivity]).
    exact Hreserve.
  - exact (scalar_board_clock_filters_preserved s final Hcontrols_final Hzero).
  - exact (scalar_board_silent_schedule_preserves_misa board sys sys' Hschedule Hmisa).
  - rewrite Hfinal_before by (first [irq_frame_member | reflexivity]). exact Hid.
Qed.

Theorem scalar_exact_board_pending_interrupt_macro `{FloatOps} ram_size sys h s step_no irq :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let target := sail_target_of_source_irq cs (hart_priv h) irq in
  let code := interrupt_code irq in
  let outcome := HTrap true code (Z_to_bv 64 0) in
  let next := apply_trap h true code (Z_to_bv 64 0) in
  let sys' := scalar_source_board_tick (scalar_source_board next sys (sys_ram sys)) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = Some irq ->
  (target = ST.Machine ->
    (bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 0 \/
     bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 1) /\
    bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (target = ST.Supervisor ->
    bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 0 \/
    bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 1) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation outcome []) next (sys_ram sys) /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem false trace outcome /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' next final /\
    R_scalar_exact_board_boundary ram_size sys' next final.
Proof.
  intros board cfg irqs mtime mem bus cs target code outcome next sys'
    Hboundary Hwait Hselected Hmachine Hsupervisor Hlegal Hsd.
  set (sampled := sample_retirement_state (sail_mip_before_callback s)).
  set (intr := sail_interrupt_of irq).
  assert (Hsample : R_hart h sampled).
  { unfold sampled, sail_mip_before_callback. apply R_hart_sample_retirement.
    apply R_hart_set_mip. exact (scalar_exact_boundary_hart _ _ _ _ Hboundary). }
  assert (Htarget : target = ST.Machine \/ target = ST.Supervisor).
  { unfold target, sail_target_of_source_irq. destruct (hart_priv h); [| |now left];
      destruct (bv_bit (csr_mideleg cs) (Z.to_N (interrupt_code irq)));
      [now right | now left | now right | now left]. }
  assert (Hraw : exists raw,
    (exists tr, sail_run (sail_scalar_physical_effects board) (Sail.handle_interrupt intr target)
      (sampled, mem) tt (put_sail_nextpc raw (hart_pc next), mem) tr) /\
    R_hart (trap_body_hart h true code (Z_to_bv 64 0))
      (put_sail_pc raw (hart_pc (trap_body_hart h true code (Z_to_bv 64 0)))) /\
    ST.register_lookup sail_priv_reg raw = target /\
    (forall r, In r irq_frame_registers ->
      ST.register_lookup r raw = ST.register_lookup r sampled)).
  { destruct Htarget as [HM|HSp].
    - destruct (Hmachine HM) as (Hvector & Hmpv & Hgva).
      assert (Hnondeleg : (negb (bool_decide (hart_priv h = PrivM)) &&
          bv_bit (csr_mideleg cs) (Z.to_N code))%bool = false).
      { unfold code. destruct (bool_decide (hart_priv h = PrivM)) eqn:Hm; [reflexivity|].
        apply bool_decide_eq_false_1 in Hm. simpl.
        unfold target, sail_target_of_source_irq in HM.
        destruct (hart_priv h); try contradiction;
          destruct (bv_bit (csr_mideleg cs) (Z.to_N (interrupt_code irq)));
          [discriminate HM | reflexivity | discriminate HM | reflexivity]. }
      assert (Hpc : sail_pc sampled = hart_pc h) by exact (eq_sym (rh_pc _ _ Hsample)).
      assert (Hmtvec : ST.register_lookup sail_mtvec_reg sampled = csr_mtvec cs).
      { exact (R_mc_mtvec _ _ (R_hart_machine_csrs _ _ Hsample)). }
      assert (Hvector_run : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg sampled)
          (generated_machine_irq_cause intr sampled) = Some (hart_pc next)).
      { rewrite Hmtvec. unfold next, apply_trap, take_trap. unfold cs in Hnondeleg.
        rewrite Hnondeleg.
        exact (generated_machine_irq_vector_agrees irq sampled (csr_mtvec cs) Hvector). }
      destruct (sail_trap_handler_machine_irq_run intr sampled (sail_pc sampled) (hart_pc next)
        Hvector_run) as (ti & Hinner).
      destruct (sail_handle_machine_interrupt_from_inner sampled intr (hart_pc next)
        (machine_irq_post_state intr sampled (sail_pc sampled)) ti Hinner) as (th & Hhandle).
      rewrite Hpc in Hhandle.
      exists (machine_irq_post_state intr sampled (hart_pc h)). split.
      + exists th. rewrite HM.
        exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
          board mem _ _ _ _ _ _ Hhandle).
      + split.
        * exact (sail_machine_irq_body_R_hart h sampled irq Hsample Hnondeleg Hlegal Hmpv Hgva Hsd).
        * split.
          -- rewrite HM. unfold machine_irq_post_state. cbn beta zeta. apply register_lookup_set_same.
          -- intros r Hin. unfold irq_frame_registers, scalar_board_control_registers in Hin.
             repeat destruct Hin as [<-|Hin]; try contradiction;
               apply machine_irq_post_state_frame; discriminate.
    - assert (Hnotm : hart_priv h <> PrivM).
      { intro Hm. unfold target, sail_target_of_source_irq in HSp. now rewrite Hm in HSp. }
      assert (Hdeleg : bv_bit (csr_mideleg cs) (Z.to_N code) = true).
      { unfold target, sail_target_of_source_irq in HSp. unfold code.
        destruct (hart_priv h); try contradiction;
          destruct (bv_bit (csr_mideleg cs) (Z.to_N (interrupt_code irq)));
          [reflexivity | discriminate HSp | reflexivity | discriminate HSp]. }
      assert (Hdelegated : (negb (bool_decide (hart_priv h = PrivM)) &&
        bv_bit (csr_mideleg cs) (Z.to_N code))%bool = true).
      { rewrite bool_decide_eq_false_2 by exact Hnotm. exact Hdeleg. }
      assert (Hpriv : ST.register_lookup (ST.R_Privilege ST.cur_privilege) sampled =
        TrapEquivProjection.sail_privilege_of (hart_priv h)).
      { exact (R_hart_privilege _ _ Hsample). }
      assert (HS_sample : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa sampled))
        ('b"1") = true).
      { unfold sampled. rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
          by reflexivity.
        rewrite (scalar_exact_board_boundary_misa sys h s ram_size Hboundary). reflexivity. }
      assert (Hstvec : ST.register_lookup TrapEquivSupervisor.sail_stvec_reg sampled = csr_stvec cs).
      { exact (R_sc_stvec _ _ (R_hart_supervisor_csrs _ _ Hsample)). }
      assert (Hvector_run : Sail.tvec_addr (ST.register_lookup TrapEquivSupervisor.sail_stvec_reg sampled)
        (supervisor_interrupt_cause intr) = Some (hart_pc next)).
      { rewrite Hstvec. unfold next, apply_trap, take_trap. unfold cs in Hdelegated.
        rewrite Hdelegated.
        replace (supervisor_interrupt_cause intr) with (generated_machine_irq_cause intr sampled).
        - exact (generated_machine_irq_vector_agrees irq sampled (csr_stvec cs) (Hsupervisor HSp)).
        - unfold intr. rewrite generated_machine_irq_cause_agrees. destruct irq;
            apply bv_eq; vm_compute; reflexivity. }
      set (raw := supervisor_interrupt_store_state sampled (hart_priv h) (sail_pc sampled)
        (Sail.interruptType_bits_forwards intr)).
      destruct (sail_supervisor_interrupt_inner_runs intr sampled (hart_priv h) (sail_pc sampled)
        (hart_pc next) Hnotm Hpriv HS_sample Hvector_run) as (ti & Hinner).
      destruct (sail_supervisor_interrupt_handle_from_inner sampled intr (hart_pc next)
        raw ti Hinner) as (th & Hhandle).
      exists raw. split.
      + exists th. rewrite HSp.
        exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
          board mem _ _ _ _ _ _ Hhandle).
      + split.
        * exact (sail_supervisor_irq_body_R_hart h sampled irq Hsample Hnotm Hdeleg Hlegal Hsd).
        * split.
          -- rewrite HSp. unfold raw, supervisor_interrupt_store_state. cbn beta zeta.
             apply register_lookup_set_same.
          -- intros r Hin. unfold irq_frame_registers, scalar_board_control_registers in Hin.
             repeat destruct Hin as [<-|Hin]; try contradiction;
               apply supervisor_interrupt_store_state_frame; discriminate. }
  destruct Hraw as (raw & Hhandler & Hbody & Hpriv & Hframe).
  destruct (scalar_exact_board_interrupt_from_raw_handler ram_size sys h s step_no irq raw
    Hboundary Hwait Hselected Hhandler Hbody Hpriv Hframe) as (trace & Hround).
  do 2 eexists. exact Hround.
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_interrupt_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists intr target trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) (Some (intr, target)) (sampled, mem) trace).

Local Lemma scalar_exact_board_sampled_interrupt_reflect sys h s intr target trace :
  let mem := board_memory sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) (Some (intr, target)) (sampled, mem) trace ->
  exists irq,
    select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) = Some irq /\
    intr = sail_interrupt_of irq /\
    target = sail_target_of_source_irq (hart_csr h) (hart_priv h) irq.
Proof.
  intros mem sampled Hboundary Hactual.
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s 0 false Hboundary)
    as (_ & Hmip & Hmask & Hhart & _ & _ & _ & Hmisa).
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa sampled)) ('b"1") = true).
  { change (ST.register_lookup sail_r_misa sampled = rva20s64_misa) in Hmisa.
    rewrite Hmisa. reflexivity. }
  assert (Hmask_sampled : six_irq_mask (sail_mip_raw sampled)).
  { unfold sampled, sail_mip_raw. rewrite sample_retirement_lookup_other by reflexivity.
    exact Hmask. }
  assert (Hmip_sampled : source_sail_mip_boundary (hart_csr h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) sampled).
  { unfold sampled. now apply scalar_sample_retirement_mip_boundary. }
  destruct (sail_scalar_dispatch_interrupt_agrees board h sampled mem (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) Hhart HS Hmip_sampled Hmask_sampled) as (expected & Hdispatch).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hdispatch Hactual) as (Hresult & _ & _).
  destruct (select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys))) as [irq|]; [|discriminate Hresult].
  inversion Hresult; subst. now exists irq.
Qed.

Theorem scalar_exact_board_interrupt_round `{FloatOps} initial_ram disk sectors i sys h s :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_interrupt_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary) (_ & _ & Hactive & intr & target & td & Hdispatch).
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
  assert (Hwait : hart_wait h = false).
  { exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive). }
  destruct (scalar_exact_board_sampled_interrupt_reflect sys h s intr target td Hboundary Hdispatch)
    as (irq & Hselected & _ & _).
  pose proof Hreach as Hprofile. unfold scalar_board_reset_sys in Hprofile.
  destruct (reachable_board_current_pc_bit0_clear board ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys eq_refl Hprofile) as [_ Hpc].
  pose proof (legalize_epc_of_bit0_clear (hart_pc h) (Hpc 0%nat h Hlookup)) as Hepc.
  destruct (scalar_board_reachable_before_fetch_trap_conditions board ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys h Hprofile Hlookup Hepc irq)
    as (Hmachine & Hsupervisor & _ & Hsd).
  destruct (scalar_exact_board_pending_interrupt_macro 0x80000000 sys h s (input_step_no i)
    irq Hboundary Hwait Hselected Hmachine Hsupervisor Hepc Hsd)
    as (final & trace & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
  set (next := apply_trap h true (interrupt_code irq) (Z_to_bv 64 0)).
  set (sys' := scalar_source_board_tick (scalar_source_board next sys (sys_ram sys))).
  exists sys', next, final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    destruct (scalar_interrupt_source_frames h irq) as (_ & Hic & _).
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache next)).
    change (hart_icache next = hart_icache h) in Hic. now rewrite Hic.
Qed.
