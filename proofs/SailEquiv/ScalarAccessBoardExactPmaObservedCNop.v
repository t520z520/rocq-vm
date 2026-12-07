(** * Match actual typed C.NOP and CI x0 hint retirements *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast Hart CSR Sv39 Decode IntArith FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailRunDeterminism BoundaryOutcomeAgreement SeqMacroOutcome SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardExactPmaCNop ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredFetchWitness
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessActiveFetchInstructionBits RvcDecode
  IrqEquivUpdateFull MacroSchedule ClockBridge ScalarAccessPmaRangeComposition
  IrqEquivTimerProfile PCBridge
  ScalarAccessBoardInitialBare ScalarAccessBoardReachableProfile
  ScalarAccessBoardReachableFetch BoardCurrentPcAlignment
  ScalarAccessBoardExactPmaIntWrite SailIrqUpdate SailEarlyReturn JumpAlignment RvcComposition
  ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardControls HartStateEquiv XRegBridge.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Lemma exact_cnop_pending_trigger_disabled p :
  Sail.find_highest_priority_pending_trigger p = ST.returnM None.
Proof. unfold Sail.find_highest_priority_pending_trigger. rewrite SailPostlude.sail_sdtrig_disabled. reflexivity. Qed.

Local Lemma exact_cnop_memory_trigger_disabled p payload gva :
  Sail.match_memory_trigger_before p payload gva = ST.returnM None.
Proof. unfold Sail.match_memory_trigger_before. rewrite SailPostlude.sail_sdtrig_disabled. reflexivity. Qed.

Local Ltac exact_cnop_no_extra := intros T e st; destruct st as [registers memory]; reflexivity.
Local Ltac exact_cnop_active_step H := eapply run_lift_then_catch; [exact_cnop_no_extra | exact H | cbn beta iota zeta].
Local Ltac exact_cnop_active_reg := eapply run_lift_then_catch; [exact_cnop_no_extra | econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Local Lemma observed_run_hart_active_c_nop board mem sampled fetched step_no half imm t_irq t_reenter t_fetch :
  rvc_ci_fields half imm rvc_x0 -> sail_misa_c_enabled fetched ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_irq ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) t_reenter ->
  sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
    (sampled, mem) (ST.F_RVC half) (fetched, mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  exists info tr, sail_run (sail_scalar_physical_effects board)
    (Sail.run_hart_active step_no) (sampled, mem)
    (ST.Step_Execute (ST.Retire_Success tt, info)) (active_c_nop_body_state fetched, mem) tr.
Proof.
  intros Hfields Hc Hirq Hreenter Hfetch Help.
  destruct (sail_decode_c_nop_runs reject_effects fetched half imm Hc Hfields) as [td Hd].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hd) as Hdec.
  destruct (sail_zca_check_runs reject_effects fetched Hc) as [tz Hz].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hz) as Hzca.
  set (s_pc := active_c_nop_body_state fetched).
  assert (Hlanding : exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.is_landing_pad_expected tt) (fetched, mem) false (fetched, mem) tr).
  { eexists. unfold Sail.is_landing_pad_expected. econstructor; [reflexivity |]. cbn beta. rewrite Help. constructor. }
  destruct Hlanding as [tlp Hlp].
  assert (Hexec : exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (ST.C_NOP imm)) (s_pc, mem) Sail.RETIRE_SUCCESS (s_pc, mem) tr).
  { destruct (sail_execute_c_nop_body reject_effects s_pc imm) as [te He].
    exists te. exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ He). }
  destruct Hexec as [te He]. unfold Sail.run_hart_active. do 2 eexists.
  exact_cnop_active_reg. rewrite exact_cnop_pending_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  exact_cnop_active_reg. exact_cnop_active_step Hirq. try rewrite mr_seq_return.
  exact_cnop_active_reg. exact_cnop_active_reg. unfold Sail.inVirtualPrivilege. exact_cnop_active_reg.
  rewrite exact_cnop_memory_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return. exact_cnop_active_reg.
  exact_cnop_active_step Hreenter. exact_cnop_active_step Hfetch.
  cbn [Sail.ext_fetch_hook Sail.sail_instr_announce Sail.fetch_callback].
  exact_cnop_active_reg. exact_cnop_active_reg. exact_cnop_active_reg.
  unfold Sail.inVirtualPrivilege. exact_cnop_active_reg.
  rewrite exact_cnop_memory_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return. exact_cnop_active_step Hdec.
  cbn [Sail.get_config_print_instr]. repeat rewrite mr_seq_return.
  exact_cnop_active_step Hlp. cbn beta iota zeta. exact_cnop_active_step Hzca.
  cbn beta iota zeta. exact_cnop_active_reg.
  eapply run_lift_then_catch2; [exact_cnop_no_extra | |].
  { econstructor; [reflexivity | constructor]. }
  cbn beta iota zeta. exact_cnop_active_step He. constructor.
Qed.

Local Lemma observed_c_nop_discards_write s value :
  sail_xwrite s rvc_x0 value = s.
Proof.
  unfold sail_xwrite.
  assert (Hnone : sail_xreg rvc_x0 = None).
  { apply (proj2 (sail_xreg_none rvc_x0)). reflexivity. }
  now rewrite Hnone.
Qed.

Section ObservedCNop.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).
Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

(** `rvc_ci_fields half imm rvc_x0` is the complete CI encoding slice with
    quadrant 1, funct3 000, and rd=x0.  Immediate zero is canonical C.NOP;
    every nonzero immediate in this slice is the corresponding C.ADDI hint. *)
Definition scalar_exact_board_observed_c_nop_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys -> boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info half imm,
      waiting = false /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.register_lookup SailPostlude.sail_hart_state_reg s) s mem waiting trace
        (observe_sail_macro_outcome
          (ST.register_lookup SailPostlude.sail_hart_state_reg s)
          (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = true /\
      ST.instr_info_instbits info = bv_zero_extend 32 half /\
      rvc_ci_fields half imm rvc_x0.

Theorem scalar_exact_board_observed_c_nop_input_to_c_nop_admissible i s mem :
  scalar_exact_board_observed_c_nop_input i s mem ->
  forall sys h waiting final final_mem trace,
    mem = board_memory sys -> boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    scalar_exact_board_c_nop_admissible i s (board_memory sys).
Proof.
  intros (Hexit & Hticks & Hactive & Hobserved) sys h waiting final final_mem trace
    Hmem Hboundary Hrun.
  subst mem. pose (mem := board_memory sys).
  destruct (Hobserved sys h waiting final final_mem trace eq_refl Hboundary Hrun)
    as (info & half & imm & Hwaiting & Htyped & Hcompressed & Hbits & Hfields).
  subst waiting. rewrite Hexit in Htyped.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s mem false final final_mem trace Hexit Hticks Hrun) as Hfixed.
  assert (Hretired : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s mem false trace HRetired).
  { eexists. split; [exact Htyped|].
    change (sail_architectural_outcome
      (ST.register_lookup SailPostlude.sail_hart_state_reg s)
      (ST.Step_Execute (ST.Retire_Success tt, info)) = Some HRetired).
    unfold sail_architectural_outcome. now rewrite Hactive. }
  destruct (scalar_exact_board_reachable_observed_retirement_fetch_witness
    initial_ram disk sectors sys h s (input_step_no i) false final final_mem trace
    Hboundary Hfixed Hretired)
    as (Hwait & observed_info & executed & t_irq & t_dispatch & t_active & txns & source & result &
      tlb & fetched & tf & Hupdate & Hirq_active & Hdispatch & Hrun_active & Hobservation &
      Hsafe & Hmatch).
  pose proof (sail_macro_observation_unique handle (input_step_no i) false (fun _ => true)
    (ST.register_lookup SailPostlude.sail_hart_state_reg s) s mem
    false final final_mem trace false final final_mem trace Hfixed Hfixed _ _
    Hobservation Htyped) as Hobservation_eq.
  pose proof (f_equal smo_raw_step Hobservation_eq) as Hstep_eq.
  assert (Hinfo_eq : observed_info = info).
  { change (ST.Step_Execute (ST.Retire_Success tt, observed_info) =
      ST.Step_Execute (ST.Retire_Success tt, info)) in Hstep_eq.
    now inversion Hstep_eq. }
  subst observed_info.
  pose proof Hmatch as (Hfetch_source & Hfetch_bus & _ & Hfetch_run & _ & _ & _).
  destruct (sail_scalar_run_hart_active_fetch_bits board (input_step_no i)
    (sample_retirement_state (sail_mip_before_callback s)) mem fetched mem result
    t_dispatch tf executed t_active (ST.Step_Execute (ST.Retire_Success tt, info))
    Hdispatch Hfetch_run Hrun_active)
    as [(_ & _ & Hbase & _) | (half' & Hresult & Hcompressed' & Hbits')].
  - congruence.
  - assert (Hhalf : half' = half).
    { apply bv_eq.
      pose proof (f_equal (fun w : word32 => bv_unsigned w)
        (eq_trans (eq_sym Hbits') Hbits)) as Hvalue.
      now rewrite !bv_zero_extend_unsigned in Hvalue by (change (16 <= 32)%N; lia). }
    subst half'. subst result.
    unfold scalar_exact_board_c_nop_admissible.
    repeat split; try assumption.
    + exists t_dispatch. exact Hdispatch.
    + exists half, imm, fetched, tf. split; [exact Hfields|exact Hfetch_run].
Qed.

Theorem scalar_exact_board_observed_c_nop_labeled_round i sys h s :
  boundary sys h s ->
  scalar_exact_board_c_nop_admissible i s (board_memory sys) ->
  exists txns final expected_trace sys' h',
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      h (sys_ram sys) (mkHartMacroObservation HRetired txns)
      h' (sys_ram sys') /\
    sail_macro_step handle (input_step_no i) false (fun _ => true) s (board_memory sys)
      false final (board_memory sys') expected_trace /\
    sail_macro_observes_hart_outcome handle (input_step_no i) false s
      (board_memory sys) false expected_trace HRetired /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final /\
    boundary sys' h' final /\
    scalar_board_controls_preserved s final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hdispatch & half & imm & fetched_actual & fetch_actual_trace & Hfields & Hfetch_actual).
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
  assert (Hwait : hart_wait h = false).
  { exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive). }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  pose proof Hreach as Hprofile. unfold scalar_board_reset_sys in Hprofile.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys h Hprofile Hlookup) as (_ & Hpaging & Hsatp & _ & Hpmp).
  destruct (reachable_board_current_pc_bit0_clear board ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys eq_refl Hprofile) as [_ Hpc].
  pose proof (scalar_pc_half_alignment_of_bit0_clear (hart_pc h) (Hpc 0%nat h Hlookup)) as Haligned.
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hpmp Hcoherent Haligned)
    as (txns & source & result & tlb & fetched & canonical & Hsafe & Hmatch).
  destruct Hmatch as (Hsource_fetch & Hbus & Hagree & Hcanonical & _ & Hfetched_cache & Hframe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical Hfetch_actual) as (Hresult & _ & _).
  rewrite Hresult in Hagree, Hcanonical. inversion Hagree; subst.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 2 (zext32 half) (decode16 half) tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent Hsource_fetch Hbus) as [Hicache _].
  rewrite (vm_decode_c_ci half imm rvc_x0 Hfields) in Hsource_fetch.
  set (value := eval_alu64 AluADD (read_xreg h rvc_x0) (sext64 imm)).
  set (h' := set_sbuf (retire_to (write_xreg (set_icache (set_tlb h tlb) ic)
    rvc_x0 value) (bv_add_Z (hart_pc h) 2)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  destruct (scalar_exact_board_int_write_from_fetch_with_controls 0x80000000 sys h s
    (input_step_no i) 2 (zext32 half) (I_OpImm AluADD rvc_x0 rvc_x0 (sext64 imm))
    (ST.C_NOP imm) (ST.F_RVC half) rvc_x0 value tlb ic txns
    Hboundary Hwait Hnone
    ltac:(intros _ _ _ _; split; [exact Hsource_fetch|]; split; [exact Hbus|];
      exists fetched, canonical; exact (conj Hcanonical (conj Hfetched_cache Hframe)))
    ltac:(intros sampled fetched_state result_state td tf te _ Hmisa_fetched Hlanding Hdispatch_run Hgenerated Hexec;
      assert (HC : sail_misa_c_enabled fetched_state)
        by (change (Sail._get_Misa_C (ST.register_lookup sail_r_misa fetched_state) = Z_to_bv 1 1);
            rewrite Hmisa_fetched, Hmisa; apply bv_eq; reflexivity);
      assert (Hreenter : sail_run handle
        (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
        (sampled, board_memory sys) false (sampled, board_memory sys) [])
        by (rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any;
          exact (@SailRunRet _ handle bool false (sampled, board_memory sys)));
      destruct (observed_run_hart_active_c_nop board (board_memory sys) sampled fetched_state
        (input_step_no i) half imm td [] tf Hfields HC Hdispatch_run Hreenter Hgenerated Hlanding)
        as (info & tr & Hactive_run);
      set (body := put_sail_nextpc fetched_state (@add_vec_int 64 (sail_pc fetched_state) 2));
      destruct (sail_execute_c_nop_body reject_effects body imm) as [tr' Hexec_regs];
      pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
        board (board_memory sys) _ _ _ _ _ _ Hexec_regs) as Hexec_body;
      destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexec Hexec_body) as [_ [Hstate _]];
      inversion Hstate; subst; exists info, tr; exact Hactive_run)
    ltac:(intros body _; rewrite observed_c_nop_discards_write; apply sail_execute_c_nop_body)
    ltac:(intro Hf; eapply StepUsing_IntALU; [exact Hwait|exact Hnone|exact Hf|];
      left; exists AluADD, rvc_x0, (sext64 imm); split; reflexivity)
    Hsafe) as (final & expected_trace & Hsource_labeled & Hrun & Hobserve & Hclock & Hnext & Hcontrols).
  pose proof Hclock as Hsteps.
  destruct Hsteps as [[Hschedule _ _] _].
  assert (Hreach_final : clos_refl_trans SysState
    (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys').
  { eapply rt_trans; [exact Hreach|].
    apply scalar_exact_board_silent_steps_reachable. exact Hschedule. }
  assert (Hfinal_boundary : boundary sys' h' final).
  { unfold boundary. split; [exact Hreach_final|]. split; [exact Hicache|]. exact Hnext. }
  exists txns, final, expected_trace, sys', h'.
  split; [exact Hsource_labeled|].
  split; [exact Hrun|].
  split; [exact Hobserve|].
  split; [exact Hclock|].
  split; [exact Hfinal_boundary|exact Hcontrols].
Qed.

Definition scalar_exact_board_observed_c_nop_actual_macro_matcher : Prop :=
  forall i sys h s waiting final final_mem trace,
    boundary sys h s ->
    scalar_exact_board_observed_c_nop_input i s (board_memory sys) ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (board_memory sys) waiting final final_mem trace ->
    exists sys' h',
      clos_refl_trans SysState (fun before after => exists event,
        sys_step board before event after) sys sys' /\
      boundary sys' h' final /\ final_mem = board_memory sys'.

Lemma observed_c_nop_silent_steps_reachable sys sys' :
  clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys' ->
  clos_refl_trans SysState
    (fun before after => exists event, sys_step board before event after) sys sys'.
Proof.
  intro Hsilent.
  induction Hsilent as [x y Hxy | x | x y z Hxy IHxy Hyz IHyz].
  - eapply rt_step. exists EvSilent. exact Hxy.
  - apply rt_refl.
  - eapply rt_trans; [exact IHxy|exact IHyz].
Qed.

Theorem scalar_exact_board_observed_c_nop_actual_macro_matcher_holds :
  scalar_exact_board_observed_c_nop_actual_macro_matcher.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  pose proof (scalar_exact_board_observed_c_nop_input_to_c_nop_admissible
    i s (board_memory sys) Hadmit sys h waiting final final_mem trace
    eq_refl Hboundary Hrun) as Hcnop.
  destruct (scalar_exact_board_c_nop_round initial_ram disk sectors i sys h s
    Hboundary Hcnop) as (sys' & h' & expected & expected_trace & Hsilent & Hexpected & Hnext).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace
    (proj1 Hadmit) (proj1 (proj2 Hadmit)) Hrun) as Hfixed.
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hexpected)
    as (Hwaiting & Hend & Hmem & _).
  subst final.
  exists sys', h'. split.
  - exact (observed_c_nop_silent_steps_reachable sys sys' Hsilent).
  - split; [exact Hnext|exact Hmem].
Qed.

Theorem scalar_exact_board_observed_c_nop_ram_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_c_nop_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary Hpmm Hadmit Hrun.
  pose proof (scalar_exact_board_observed_c_nop_input_to_c_nop_admissible
    i s (board_memory sys) Hadmit sys h waiting final final_mem trace
    eq_refl Hboundary Hrun) as Hcnop.
  destruct (scalar_exact_board_observed_c_nop_labeled_round
    i sys h s Hboundary Hcnop)
    as (txns & expected & expected_trace & sys' & h' & Hsource & Hexpected & Hobserve &
      Hclock & Hnext & Hcontrols).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace
    (proj1 Hadmit) (proj1 (proj2 Hadmit)) Hrun) as Hfixed.
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hexpected)
    as (Hwaiting & Hend & Hmem & Htrace).
  subst waiting expected trace.
  exists sys', h', (mkHartMacroObservation HRetired txns).
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) false expected_trace HRetired).
    rewrite (proj1 Hadmit). exact Hobserve.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.

End ObservedCNop.
