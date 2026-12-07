(** * Recover a WFI base fetch from the actual entry observation *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs SailPostlude MacroSchedule HartStateEquiv
  ClockBridge PCBridge FenceEquiv PrivEquiv_MretSretMacro TrapEquivProjection SailIrqUpdate IrqEquivTimerProfile IrqEquivUpdateFull WfiEquiv_ActiveBody
  ScalarAccessSampledNoIrq ScalarAccessUpdateMip ScalarAccessSampledActiveInversion ScalarAccessActiveFetchInversion
  ScalarAccessActiveFetchInstructionBits ScalarAccessActiveBaseInversion ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaObservedActive
  ScalarAccessBoardExactPmaObservedTrapFetchMatch ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaWfiEntry ScalarAccessBoardControls ScalarAccessSourceBoardMacro
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardExactPmaMixedRawDataTrapReplay.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_observed_wfi_entry_has_base_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info :
  let mem := board_memory sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info))) ->
  ST.instr_info_instbits info = wfi_base_word ->
  hart_wait h = false /\
  (hart_priv h = PrivM \/ hart_priv h = PrivS) /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  exists fetched fetch_trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base wfi_base_word)
      (fetched, mem) fetch_trace.
Proof.
  intros mem sampled initial (Hreach & Hcoherent & Hboundary) Hactual Htyped Hbits.
  assert (Hobserve : sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HWfiEntered).
  { eexists. split; [exact Htyped|reflexivity]. }
  assert (Hwait : hart_wait h = false).
  { eapply (scalar_exact_board_observation_except_wfi_starts_active 0x80000000 sys h s step_no
      waiting final final_mem trace HWfiEntered Hboundary Hactual Hobserve); discriminate. }
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) = None).
  { eapply (scalar_exact_board_observed_has_no_interrupt sys h s step_no waiting final final_mem trace
      HWfiEntered Hboundary Hwait Hactual Hobserve). intros intr Htrap. discriminate Htrap. }
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @Operators_mwords.eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
      (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa; reflexivity).
  set (irq := sail_mip_before_callback s).
  destruct (sail_scalar_update_mip_and_sampled_dispatch_none 0x80000000 sys step_no false
    h s mem Hhart HS (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) Hnone)
    as (t_irq & t_dispatch & Hirq & Hdispatch & Hsampled).
  pose proof (R_hart_active h sampled Hsampled Hwait) as Hactive.
  assert (Hirq_active : ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt).
  { unfold sampled in Hactive. now rewrite sample_retirement_lookup_other in Hactive by reflexivity. }
  destruct (sail_macro_sampled_active_inversion board step_no false (fun _ => true)
    s mem irq waiting final final_mem trace t_irq Hirq Hactive Hactual)
    as (observed & (active_regs, active_mem) & t_active & Hactive_run).
  destruct (ScalarAccessBoardExactPmaObservedTrapFetchMatch.scalar_active_dispatch_prefix_from_observed_body
    board step_no false s mem irq mem active_regs active_mem observed t_irq t_active
    Hirq Hirq_active Hactive_run) as (prefix & Hcanonical_prefix).
  destruct Htyped as (_ & old_step & middle & before & after & Hprefix & _ & Hstep).
  assert (Heq : old_step = ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info)).
  { exact (eq_sym (f_equal smo_raw_step Hstep)). }
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hprefix Hcanonical_prefix) as (Hobserved & _).
  rewrite Hobserved in Heq. subst observed.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hlegal Hcoherent Haligned)
    as (fetch_txns & source & result & tlb & fetched & t_fetch & _ & Hmatch).
  pose proof Hmatch as (_ & _ & _ & Hfetch & _ & _ & Hframe).
  pose proof (sail_scalar_run_hart_active_fetch_bits board step_no sampled mem fetched mem
    result t_dispatch t_fetch (active_regs, active_mem) t_active
    (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info)) Hdispatch Hfetch Hactive_run)
    as Horigin.
  assert (Hbase : result = ST.F_Base wfi_base_word).
  { destruct Horigin as [(word & Hbase & _ & Hword) | (half & _ & _ & Hword)].
    - rewrite Hbits in Hword. now rewrite Hword.
    - exfalso. rewrite Hbits in Hword.
      apply (f_equal (fun word : word32 => bv_unsigned word)) in Hword.
      change (bv_unsigned wfi_base_word = bv_unsigned (bv_zero_extend 32 half)) in Hword.
      rewrite bv_zero_extend_unsigned in Hword by (change (16 <= 32)%N; lia).
      change (0x10500073 = bv_unsigned half) in Hword.
      pose proof (bv_unsigned_in_range 16 half) as Hrange.
      change (0 <= bv_unsigned half < 65536) in Hrange. lia. }
  subst result.
  assert (Hpriv : hart_priv h = PrivM \/ hart_priv h = PrivS).
  { destruct (hart_priv h) eqn:Hpriv; try tauto. exfalso.
    assert (Hreenter : sail_run handle
      (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) false (sampled, mem) []).
    { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
    assert (Hdecode : sail_run handle (Sail.ext_decode wfi_base_word)
      (fetched, mem) (ST.WFI tt) (fetched, mem) []).
    { rewrite sail_decode_wfi_base_word. constructor. }
    pose proof (R_hart_frame_tlb _ _ _ Hsampled Hframe) as Hfetched.
    pose proof (R_hart_no_landing_pad _ _ Hfetched) as Hlanding.
    destruct (sail_run_hart_active_matched_base_execution_inversion board step_no sampled mem
      fetched mem fetched mem wfi_base_word (ST.WFI tt) false t_dispatch [] t_fetch []
      (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info)) (active_regs, active_mem) t_active
      Hdispatch Hreenter Hfetch Hdecode Hlanding Hactive_run)
      as (executed & outcome & te & Hexecute & Htail).
    set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
    assert (Hrelated : R_hart h body) by now apply R_hart_put_sail_nextpc.
    assert (Huser : ST.register_lookup sail_priv_reg body = ST.User).
    { pose proof (R_hart_privilege _ _ Hrelated) as Hlookup.
      change (ST.register_lookup sail_priv_reg body = sail_privilege_of (hart_priv h)) in Hlookup.
      now rewrite Hpriv in Hlookup. }
    assert (Hillegal : exists tr, sail_run handle (Sail.execute (ST.WFI tt))
      (body, mem) (ST.Illegal_Instruction tt) (body, mem) tr).
    { change (exists tr, sail_run handle (Sail.execute_WFI tt)
        (body, mem) (ST.Illegal_Instruction tt) (body, mem) tr).
      unfold Sail.execute_WFI.
      change (ST.register_lookup (ST.R_Privilege ST.cur_privilege) body = ST.User) in Huser.
      eexists. econstructor; [reflexivity|]. cbn beta. rewrite Huser. constructor. }
    destruct Hillegal as (ti & Hillegal).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexecute Hillegal) as (-> & _).
    destruct Htail as [Hbad _]. discriminate Hbad. }
  split; [exact Hwait|]. split; [exact Hpriv|]. split; [exact Hnone|].
  now exists fetched, t_fetch.
Qed.

Theorem scalar_exact_board_reachable_observed_wfi_entry_round `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info :
  let mem := board_memory sys in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info))) ->
  ST.instr_info_instbits info = wfi_base_word ->
  waiting = true /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HWfiEntered /\
  exists txns tlb ic,
    let h' := enter_wfi cfg (set_icache (set_tlb h tlb) ic) 4 in
    let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HWfiEntered txns) h' (sys_ram sys) /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys' /\ scalar_board_controls_preserved s final.
Proof.
  intros mem initial (Hinv & Hpmm) Hactual Htyped Hbits.
  destruct (scalar_exact_board_observed_wfi_entry_has_base_fetch initial_ram disk sectors sys h s
    step_no waiting final final_mem trace info Hinv Hactual Htyped Hbits)
    as (Hwait & Hpriv & Hnone & Hfetch).
  destruct Hinv as (Hreach & Hcache & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_wfi_entry_actual_sampled_fetch_with_controls sys h s step_no
    Hboundary Hwait Hnone Hpriv Hpaging Hsatp Hlegal Hcache Haligned Hfetch)
    as (txns & tlb & ic & expected & expected_trace & Hsource & Hrun & Hobserve & Hschedule &
      Hnext & Hcoherent & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (Hwaiting & Hend & Hmem & Htrace).
  subst expected expected_trace.
  split; [exact Hwaiting|]. split; [now rewrite Hwaiting|].
  exists txns, tlb, ic. split; [exact Hsource|]. split; [exact Hschedule|].
  split.
  - split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)].
    split; [|exact (conj Hcoherent Hnext)].
    eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - exact (conj Hmem Hcontrols).
Qed.

Definition scalar_exact_board_observed_wfi_entry_input i s (mem : SailPhysicalMemory) : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info))) /\
      ST.instr_info_instbits info = wfi_base_word.

Theorem scalar_exact_board_observed_wfi_entry_input_round `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_wfi_entry_input i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h',
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys'.
Proof.
  intros Hboundary (Hexit & Htick & Hadmit) Hactual.
  destruct (Hadmit waiting final final_mem trace Hactual)
    as (info & Htyped & Hbits).
  rewrite Hexit, Htick in Hactual. rewrite Hexit in Htyped.
  destruct (scalar_exact_board_reachable_observed_wfi_entry_round initial_ram disk sectors
    sys h s (input_step_no i) waiting final final_mem trace info Hboundary Hactual
    Htyped Hbits)
    as (_ & _ & txns & tlb & ic & _ & Hschedule & Hnext & Hmem & _).
  do 2 eexists. exact (conj Hschedule (conj Hnext Hmem)).
Qed.
