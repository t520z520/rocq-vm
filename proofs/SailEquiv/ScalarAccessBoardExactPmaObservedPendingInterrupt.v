(** * Replay the actual selected interrupt and retain board controls *)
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
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaActiveInterrupt
  ScalarAccessBoardExactPmaObservedActive ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardMachinePmmFramedChain.
From RocqVMProofs.SailEquiv Require ActualResetRHart SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Theorem scalar_exact_board_pending_interrupt_macro_with_controls `{FloatOps} ram_size sys h s step_no irq :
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
    R_scalar_exact_board_boundary ram_size sys' next final /\
    scalar_board_controls_preserved s final.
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
    (forall r, In r ScalarAccessBoardExactPmaActiveInterrupt.irq_frame_registers ->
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
          -- intros r Hin. unfold ScalarAccessBoardExactPmaActiveInterrupt.irq_frame_registers, scalar_board_control_registers in Hin.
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
          -- intros r Hin. unfold ScalarAccessBoardExactPmaActiveInterrupt.irq_frame_registers, scalar_board_control_registers in Hin.
             repeat destruct Hin as [<-|Hin]; try contradiction;
               apply supervisor_interrupt_store_state_frame; discriminate. }
  destruct Hraw as (raw & Hhandler & Hbody & Hpriv & Hframe).
  destruct (ScalarAccessBoardExactPmaActiveInterrupt.scalar_exact_board_interrupt_from_raw_handler
    ram_size sys h s step_no irq raw Hboundary Hwait Hselected Hhandler Hbody Hpriv Hframe)
    as (trace & Hsource & Hrun & Hobserve & Hclock & Hnext).
  do 2 eexists.
  split; [exact Hsource|]. split; [exact Hrun|]. split; [exact Hobserve|].
  split; [exact Hclock|]. split; [exact Hnext|].
  intros r Hin. unfold scalar_board_control_registers in Hin.
  repeat destruct Hin as [<-|Hin]; try contradiction.
  all: rewrite scalar_trap_macro_lookup_other by reflexivity.
  all: rewrite Hframe by (unfold ScalarAccessBoardExactPmaActiveInterrupt.irq_frame_registers,
    scalar_board_control_registers; simpl; tauto).
  all: unfold sampled; rewrite sample_retirement_lookup_other,
    ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; reflexivity.
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_reachable_observed_pending_interrupt_round `{FloatOps}
    initial_ram disk sectors sys h s step_no irq waiting final final_mem trace :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let outcome := HTrap true (interrupt_code irq) (Z_to_bv 64 0) in
  let next := apply_trap h true (interrupt_code irq) (Z_to_bv 64 0) in
  let sys' := scalar_source_board_tick (scalar_source_board next sys ram) in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = Some irq ->
  (hart_wait h = false \/
   sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace outcome) ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  waiting = false /\
  final_mem = board_memory sys' /\
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation outcome []) next ram /\
  sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace outcome /\
  scalar_board_clocked_macro_execution board step_no sys h s sys' next final /\
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' next final /\
  scalar_board_controls_preserved s final.
Proof.
  intros irqs mtime ram outcome next sys' ((Hreach & Hcoherent & Hboundary) & Hpmm)
    Hselected Hactive_or_observed Hactual.
  assert (Hwait : hart_wait h = false).
  { destruct Hactive_or_observed as [Hwait | Hobserve]; [exact Hwait|].
    eapply (scalar_exact_board_observation_except_wfi_starts_active 0x80000000 sys h s step_no
      waiting final final_mem trace outcome Hboundary Hactual Hobserve); discriminate. }
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
  pose proof Hreach as Hprofile. unfold scalar_board_reset_sys in Hprofile.
  destruct (reachable_board_current_pc_bit0_clear board ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys eq_refl Hprofile) as [_ Hpc].
  pose proof (legalize_epc_of_bit0_clear (hart_pc h) (Hpc 0%nat h Hlookup)) as Hepc.
  destruct (scalar_board_reachable_before_fetch_trap_conditions board ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys h Hprofile Hlookup Hepc irq)
    as (Hmachine & Hsupervisor & _ & Hsd).
  destruct (scalar_exact_board_pending_interrupt_macro_with_controls 0x80000000 sys h s step_no
    irq Hboundary Hwait Hselected Hmachine Hsupervisor Hepc Hsd)
    as (expected & expected_trace & Hsource & Hrun & Hobserve & Hclock & Hexact & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (Hwaiting & Hend & Hmemory & Htrace).
  subst expected expected_trace.
  split; [exact Hwaiting|]. split; [exact Hmemory|]. split; [exact Hsource|].
  split; [now rewrite Hwaiting|]. split; [exact Hclock|]. split; [|exact Hcontrols].
  split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)].
  split.
  - destruct Hclock as [[Hschedule _ _] _]. eapply rt_trans; [exact Hreach|].
    now apply scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    destruct (ScalarAccessBoardExactPmaActiveInterrupt.scalar_interrupt_source_frames h irq) as (_ & Hic & _).
    change (icache_byte_matches_ram ram (hart_icache next)).
    change (hart_icache next = hart_icache h) in Hic. now rewrite Hic.
Qed.

Definition scalar_exact_board_observed_pending_interrupt_input `{FloatOps}
    initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists irq,
      select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) = Some irq /\
      (hart_wait h = false \/
       sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
         s mem waiting trace (HTrap true (interrupt_code irq) (Z_to_bv 64 0))).

Theorem scalar_exact_board_observed_pending_interrupt_input_round `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_pending_interrupt_input initial_ram disk sectors i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h',
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys'.
Proof.
  intros Hboundary (Hexit & Htick & Hadmit) Hactual.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hactual)
    as (irq & Hselected & Hactive_or_observed).
  rewrite Hexit, Htick in Hactual. rewrite Hexit in Hactive_or_observed.
  destruct (scalar_exact_board_reachable_observed_pending_interrupt_round initial_ram disk sectors
    sys h s (input_step_no i) irq waiting final final_mem trace Hboundary Hselected
    Hactive_or_observed Hactual)
    as (_ & Hmemory & _ & _ & [[Hschedule _ _] _] & Hnext & _).
  do 2 eexists. exact (conj Hschedule (conj Hnext Hmemory)).
Qed.
