(** * Exact-PMA replay of C.NOP and its immediate hints *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode IntArith FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailPhysicalBus SailScalarPhysicalBus SailEarlyReturn ClockBridge HartStateEquiv
  IrqEquivUpdateFull IrqEquivTimerProfile PCBridge FenceEquiv XRegBridge SailIrqUpdate
  MacroSchedule ICacheBoundary JumpAlignment
  RvcComposition RvcDecode ScalarAccessBoardCNop ScalarAccessPmaRangeComposition
  ScalarAccessDirectTranslationCache ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaIntWrite
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardInitialBare ScalarAccessBoardReachableProfile
  ScalarAccessBoardReachableFetch BoardCurrentPcAlignment
  ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require ActualResetRHart SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Lemma exact_cnop_pending_trigger_disabled p :
  Sail.find_highest_priority_pending_trigger p = ST.returnM None.
Proof.
  unfold Sail.find_highest_priority_pending_trigger.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Local Lemma exact_cnop_memory_trigger_disabled p payload gva :
  Sail.match_memory_trigger_before p payload gva = ST.returnM None.
Proof.
  unfold Sail.match_memory_trigger_before.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Local Ltac exact_cnop_no_extra :=
  intros T e st; destruct st as [registers memory]; reflexivity.

Local Ltac exact_cnop_active_step H :=
  eapply run_lift_then_catch; [exact_cnop_no_extra | exact H | cbn beta iota zeta].

Local Ltac exact_cnop_active_reg :=
  eapply run_lift_then_catch; [exact_cnop_no_extra |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

(** Actual generated compressed C.NOP branch under the scalar physical board
    handler. This is the RVC active shell with its ExecuteAs tail replaced by
    the C.NOP RETIRE_SUCCESS body. *)
Local Lemma scalar_exact_board_run_hart_active_c_nop board mem sampled fetched step_no
    half imm t_irq t_reenter t_fetch :
  rvc_ci_fields half imm rvc_x0 ->
  sail_misa_c_enabled fetched ->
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
    (ST.Step_Execute (ST.Retire_Success tt, info))
    (active_c_nop_body_state fetched, mem) tr.
Proof.
  intros Hfields Hc Hirq Hreenter Hfetch Help.
  destruct (sail_decode_c_nop_runs reject_effects fetched half imm
    Hc Hfields) as [td Hd].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hd) as Hdec.
  destruct (sail_zca_check_runs reject_effects fetched Hc) as [tz Hz].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hz) as Hzca.
  set (s_pc := active_c_nop_body_state fetched).
  assert (Hlanding : exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.is_landing_pad_expected tt) (fetched, mem) false (fetched, mem) tr).
  { eexists. unfold Sail.is_landing_pad_expected.
    econstructor; [reflexivity |]. cbn beta. rewrite Help. constructor. }
  destruct Hlanding as [tlp Hlp].
  assert (Hexec : exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (ST.C_NOP imm)) (s_pc, mem)
    Sail.RETIRE_SUCCESS (s_pc, mem) tr).
  { destruct (sail_execute_c_nop_body reject_effects s_pc imm) as [te He].
    exists te. exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ He). }
  destruct Hexec as [te He].
  unfold Sail.run_hart_active. do 2 eexists.
  exact_cnop_active_reg.
  rewrite exact_cnop_pending_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  exact_cnop_active_reg. exact_cnop_active_step Hirq.
  try rewrite mr_seq_return.
  exact_cnop_active_reg. exact_cnop_active_reg. unfold Sail.inVirtualPrivilege.
  exact_cnop_active_reg.
  rewrite exact_cnop_memory_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  exact_cnop_active_reg. exact_cnop_active_step Hreenter.
  exact_cnop_active_step Hfetch.
  cbn [Sail.ext_fetch_hook Sail.sail_instr_announce Sail.fetch_callback].
  exact_cnop_active_reg. exact_cnop_active_reg. exact_cnop_active_reg.
  unfold Sail.inVirtualPrivilege. exact_cnop_active_reg.
  rewrite exact_cnop_memory_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  exact_cnop_active_step Hdec.
  cbn [Sail.get_config_print_instr]. repeat rewrite mr_seq_return.
  exact_cnop_active_step Hlp.
  cbn beta iota zeta. exact_cnop_active_step Hzca.
  cbn beta iota zeta. exact_cnop_active_reg.
  eapply run_lift_then_catch2; [exact_cnop_no_extra | |].
  { econstructor; [reflexivity | constructor]. }
  cbn beta iota zeta. exact_cnop_active_step He. constructor.
Qed.

Local Lemma scalar_exact_c_nop_discards_write s value :
  sail_xwrite s rvc_x0 value = s.
Proof.
  unfold sail_xwrite.
  assert (Hnone : sail_xreg rvc_x0 = None).
  { apply (proj2 (sail_xreg_none rvc_x0)). reflexivity. }
  now rewrite Hnone.
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_c_nop_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists half imm fetched trace,
    rvc_ci_fields half imm rvc_x0 /\
    sail_run handle (Sail.fetch tt)
      (sampled, mem) (ST.F_RVC half) (fetched, mem) trace).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_c_nop_round i sys h s :
  related sys h s ->
  scalar_exact_board_c_nop_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hdispatch & half & imm & actual_fetched & actual_trace & Hfields & Hactual).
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
    as (txns & source & result & tlb & fetched & canonical & Htrace & Hmatch).
  destruct Hmatch as (Hsource & Hbus & Hagree & Hcanonical & _ & Hfetched_cache & Hframe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical Hactual) as (Hresult & _ & _).
  rewrite Hresult in Hagree, Hcanonical. inversion Hagree; subst.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 2 (zext32 half) (decode16 half)
    tlb ic (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus) as [Hicache _].
  rewrite (vm_decode_c_ci half imm rvc_x0 Hfields) in Hsource.
  set (value := eval_alu64 AluADD (read_xreg h rvc_x0) (sext64 imm)).
  destruct (scalar_exact_board_int_write_from_fetch 0x80000000 sys h s (input_step_no i) 2
    (zext32 half) (I_OpImm AluADD rvc_x0 rvc_x0 (sext64 imm)) (ST.C_NOP imm)
    (ST.F_RVC half) rvc_x0 value tlb ic txns Hboundary Hwait Hnone
    ltac:(intros _ _ _ _; split; [exact Hsource|]; split; [exact Hbus|];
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
      destruct (scalar_exact_board_run_hart_active_c_nop board (board_memory sys)
        sampled fetched_state (input_step_no i) half imm td [] tf Hfields HC
        Hdispatch_run Hreenter Hgenerated Hlanding) as (info & tr & Hactive_run);
      set (body := put_sail_nextpc fetched_state (@add_vec_int 64 (sail_pc fetched_state) 2));
      destruct (sail_execute_c_nop_body reject_effects body imm) as [tr' Hexec_regs];
      pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
        board (board_memory sys) _ _ _ _ _ _ Hexec_regs) as Hexec_body;
      destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexec Hexec_body) as [_ [Hstate _]];
      inversion Hstate; subst; exists info, tr; exact Hactive_run)
    ltac:(intros body _; rewrite scalar_exact_c_nop_discards_write;
      apply sail_execute_c_nop_body)
    ltac:(intro Hf; eapply StepUsing_IntALU; [exact Hwait|exact Hnone|exact Hf|];
      left; exists AluADD, rvc_x0, (sext64 imm); split; reflexivity)
    Htrace) as (final & trace & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
  set (h' := set_sbuf (retire_to (write_xreg (set_icache (set_tlb h tlb) ic)
    rvc_x0 value) (bv_add_Z (hart_pc h) 2)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - exact (conj Hicache Hexact).
Qed.

End Replay.
