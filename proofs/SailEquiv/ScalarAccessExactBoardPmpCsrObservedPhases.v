(** * Deriving labelled PMP CSR admission from actual CSR phases *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro
  SailMacroOutcome SailStepObservation SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  SeqMacroOutcome BoundaryOutcomeAgreement ScheduledOutcomeUniqueness DirectRelaxedBoard
  ClockBridge PCBridge CsrComposition IrqEquivTimerProfile CsrEquiv_DecodeMscratch ActiveOpImm PmpEquivTor
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessPmaRangeComposition
  ScalarAccessBoardExactPmaBeforeInstructionReplay ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessBoardExactPmaLabelledMemoryCsrReplay
  ScalarAccessBoardExactPmaLabelledMmioTraceReplay
  ScalarAccessBoardExactPmaCertifiedMmioReplay ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessPmpcfgCsrWrite ScalarAccessPmpcfgActiveSlot16Trace
  ScalarAccessPmpaddrIndexedCsr ScalarAccessPmpcfgWriteBody ScalarAccessPmpcfgModifyBody
  ScalarAccessPmpaddrIndexedWriteBody ScalarAccessPmpaddrIndexedModifyBody
  ScalarAccessBoardExactPmaObservedPmpcfgWriteFetch ScalarAccessBoardExactPmaObservedPmpcfgModifyFetch
  ScalarAccessBoardExactPmaObservedPmpaddrIndexedWriteFetch ScalarAccessBoardExactPmaObservedPmpaddrIndexedModifyFetch
  ScalarAccessBoardExactPmaObservedPmpaddrIndexedWrite ScalarAccessBoardExactPmaObservedPmpaddrIndexedModify
  ScalarAccessUpdateMipRegisterFrame ScalarAccessExactBoardRamFetchRegisterFrame
  ScalarAccessExactBoardCsrCanonicalActive ScalarAccessExactBoardPmpCsrCertifiedReplay.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Lemma scalar_csr_active_phase_is_actual_observation board i s mem s_irq s_body body_mem
    step waiting final final_mem ti tb trace :
  let effects := sail_scalar_physical_effects board in
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run effects (Sail.run_hart_active (input_step_no i))
    (sample_retirement_state s_irq, mem) step (s_body, body_mem) tb ->
  sail_macro_step effects (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting final final_mem trace ->
  sail_macro_observation effects (input_step_no i) (input_exit_wait i)
    (ST.HART_ACTIVE tt) s mem waiting trace
    (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting step).
Proof.
  intros effects Hinitial Hirq Hactive Hbody Hmacro.
  destruct (SailPostlude.sail_read_reg_runs reject_effects s_irq sail_priv_reg) as (tp & Hp).
  destruct (sail_retire_gate_runs reject_effects s_irq (ST.register_lookup sail_priv_reg s_irq))
    as (tg & Hg).
  assert (Hactive_sample : ST.register_lookup SailPostlude.sail_hart_state_reg
      (sample_retirement_state s_irq) = ST.HART_ACTIVE tt)
    by now rewrite sample_retirement_lookup_other by reflexivity.
  destruct (SailPostlude.sail_read_reg_runs reject_effects (sample_retirement_state s_irq)
    SailPostlude.sail_hart_state_reg) as (th & Hh).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hp) as Hp_board.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hg) as Hg_board.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hh) as Hh_board.
  assert (Hknown : exists prefix,
      sail_run effects (sail_try_step_dispatch (input_step_no i) (input_exit_wait i)) (s, mem)
        step (s_body, body_mem) prefix).
  { unfold sail_try_step_dispatch. eexists.
    eapply sail_run_bind.
    { eapply sail_run_bind; [exact Hirq | exact Hp_board]. }
    eapply sail_run_bind; [exact Hg_board |].
    eapply sail_run_bind.
    { eapply sail_run_bind; [|exact Hh_board].
      econstructor; [reflexivity | constructor]. }
    rewrite Hactive_sample. exact Hbody. }
  destruct Hknown as (prefix & Hknown).
  destruct (sail_macro_step_dispatch_from_run effects (input_step_no i) (input_exit_wait i)
    (input_tick i) s mem waiting final final_mem trace Hmacro)
    as (observed & middle & before & after & Hprefix & Hevents).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hknown Hprefix) as (Hstep & _ & _).
  subst observed.
  split; [exact Hinitial|].
  exists step, middle, before, after. exact (conj Hprefix (conj Hevents eq_refl)).
Qed.

Lemma scalar_exact_board_csr_phases_supply_observation ram_size i s mem addr operand rd immediate op :
  let effects := sail_scalar_physical_effects (sail_rva20s64_board_config ram_size) in
  scalar_exact_board_csr_round_phases ram_size i s mem addr operand rd immediate op ->
  ST.register_lookup sail_priv_reg s = ST.Machine /\
  forall waiting final final_mem trace,
    sail_macro_step effects (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      sail_macro_observation effects (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = encode_csr_raw addr operand rd immediate op.
Proof.
  intros effects Hphases.
  destruct mem as [rom ram].
  destruct Hphases as (cs & s_irq & fetched & fetched_mem & body & body_mem &
    reentrant & ti & t_dispatch & t_reenter & t_fetch & t_exec & Htick & Hmisa &
    Hupdate & Hactive_before & Hpriv & Hdispatch & Hreenter & Hfetch & Hdomain &
    Help & Hexec & Hactive_after & Htrigger).
  split; [exact Hpriv|].
  intros waiting final final_mem trace Hrun.
  set (board := sail_rva20s64_board_config ram_size).
  set (mem := mkSailPhysicalMemory rom ram) in *.
  set (sampled := sample_retirement_state s_irq).
  destruct (sail_scalar_exact_board_csr_fetch_setup ram_size cs s rom ram s_irq ti
    _ fetched fetched_mem t_fetch Hmisa Hupdate Hpriv Help Hdomain Hfetch)
    as (Hpriv_sampled & _ & Help_fetched & _).
  destruct (sail_run_hart_active_scalar_csr_from_phases board (input_step_no i) sampled mem
    fetched fetched_mem body body_mem addr operand rd immediate op reentrant
    t_dispatch t_reenter t_fetch t_exec Hpriv_sampled Hdispatch Hreenter Hfetch Help_fetched Hexec)
    as (t_active & Hactive).
  assert (Hinitial : ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt).
  { pose proof (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_hart_state_reg Hmisa eq_refl eq_refl Hupdate) as Hframe.
    rewrite sample_retirement_lookup_other in Hframe by reflexivity.
    now rewrite <- Hframe. }
  exists (active_base_instruction_info sampled (encode_csr_raw addr operand rd immediate op)
    (sail_csr_decoded addr operand rd immediate op) reentrant).
  split.
  - exact (scalar_csr_active_phase_is_actual_observation board i s mem s_irq body body_mem
      _ waiting final final_mem ti t_active trace Hinitial Hupdate Hactive_before Hactive Hrun).
  - split; [reflexivity|].
    change (@Sail.zero_extend' 32 32 (encode_csr_raw addr operand rd immediate op) =
      encode_csr_raw addr operand rd immediate op).
    apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
    cbn. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Section ObservedPmpCsr.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Ltac select_labelled_input expected :=
  lazymatch goal with
  | |- ?branch \/ _ =>
    first [lazymatch branch with context[expected] => left end
          | right; select_labelled_input expected]
  end.

Lemma scalar_exact_board_pmp_csr_phases_supply_labelled_input i s mem :
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  scalar_exact_board_pmp_csr_round_phases 0x80000000 i s mem ->
  scalar_pmp_slot16_not_tor_locked s ->
  scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors i s mem.
Proof.
  intros Hexit Htick Hphases Hslot.
  unfold scalar_exact_board_labelled_memory_csr_mmio_input.
  select_labelled_input scalar_exact_board_labelled_memory_csr_input.
  unfold scalar_exact_board_labelled_memory_csr_input. left. left.
  split; [exact Hexit|]. split.
  { unfold macro_ticks_once. now rewrite Htick. }
  intros sys h waiting final final_mem trace execution step_info Hmemory Hboundary Hrun Hobserved.
  destruct Hphases as [(second & operand & rd & immediate & modify & Hphases) |
    (index & operand & rd & immediate & modify & Hindex & Hphases)].
  all: destruct (scalar_exact_board_csr_phases_supply_observation _ _ _ _ _ _ _ _ _ Hphases)
    as (Hpriv & Hobserve).
  all: destruct modify as [clear|]; cbn [scalar_pmpcfg_active_op] in Hobserve.
  - unfold scalar_exact_board_labelled_memory_csr_active_input.
    select_labelled_input scalar_exact_board_observed_machine_pmpcfg_modify_input.
    refine (conj Hexit (conj Htick (conj Hpriv _))).
    intros w f m t Hactual. destruct (Hobserve w f m t Hactual) as (info & Hobs & HC & Hbits).
    exists info, second, operand, rd, immediate, clear.
    refine (conj Hobs (conj HC _)).
    apply (proj2 (scalar_pmpcfg_modify_decode_iff _ second operand rd immediate clear)). exact Hbits.
  - unfold scalar_exact_board_labelled_memory_csr_active_input.
    select_labelled_input scalar_exact_board_observed_machine_pmpcfg_csrrw_input.
    refine (conj Hexit (conj Htick (conj Hpriv _))).
    intros w f m t Hactual. destruct (Hobserve w f m t Hactual) as (info & Hobs & HC & Hbits).
    exists info, second, operand, rd, immediate.
    refine (conj Hobs (conj HC _)).
    apply (proj2 (scalar_pmpcfg_csrrw_decode_iff _ second operand rd immediate)). exact Hbits.
  - unfold scalar_exact_board_labelled_memory_csr_active_input.
    select_labelled_input scalar_exact_board_observed_machine_pmpaddr_modify_input.
    exists index. split; [exact Hindex|].
    refine (conj Hexit (conj Htick (conj Hpriv _))).
    intros w f m t Hactual. destruct (Hobserve w f m t Hactual) as (info & Hobs & HC & Hbits).
    exists info, operand, rd, immediate, clear.
    refine (conj Hobs (conj _ (conj HC _))).
    + intros _ _. exact Hslot.
    + apply (proj2 (scalar_pmpaddr_indexed_modify_decode_iff _ index operand rd immediate clear)).
      exact Hbits.
  - unfold scalar_exact_board_labelled_memory_csr_active_input.
    select_labelled_input scalar_exact_board_observed_machine_pmpaddr_csrrw_input.
    exists index. split; [exact Hindex|]. split; [intros _; exact Hslot|].
    refine (conj Hexit (conj Htick (conj Hpriv _))).
    intros w f m t Hactual. destruct (Hobserve w f m t Hactual) as (info & Hobs & HC & Hbits).
    exists info, operand, rd, immediate.
    refine (conj Hobs (conj HC _)).
    apply (proj2 (scalar_pmpaddr_indexed_csrrw_decode_iff index _ operand rd immediate)).
    exact Hbits.
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Local Lemma scalar_exact_board_schedule_with_observed_pmp_csr_phases s mem inputs boundaries sf memf :
  sail_macro_schedule handle
    (fun i s m => input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
      scalar_exact_board_pmp_csr_round_phases 0x80000000 i s m)
    s mem inputs boundaries sf memf ->
  sail_macro_schedule handle
    (fun i s m => scalar_pmp_slot16_not_tor_locked s ->
      scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors i s m /\
      scalar_pmp_slot16_round_safe 0x80000000 i s m)
    s mem inputs boundaries sf memf.
Proof.
  intro Hschedule.
  induction Hschedule as
    [s mem | s mem i waiting si mi trace schedule rounds last memlast Hadmit Hrun Hrest IH].
  - constructor.
  - destruct Hadmit as (Hexit & Htick & Hphases).
    econstructor; [|exact Hrun|exact IH].
    intro Hslot. split.
    + exact (scalar_exact_board_pmp_csr_phases_supply_labelled_input i s mem Hexit Htick Hphases Hslot).
    + exact (scalar_exact_board_pmp_csr_phases_supply_round_certificate 0x80000000 i s mem Hphases Hslot).
Qed.

Theorem scalar_exact_board_replay_pmp_csr_from_phases_alone inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle
    (fun i s m => input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
      scalar_exact_board_pmp_csr_round_phases 0x80000000 i s m)
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_mmio_trace_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    sail_schedule_outcomes handle s0 (board_memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) boundaries /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros sys0 h0 s0 Hschedule.
  apply (scalar_exact_board_replay_labelled_memory_csr_mmio_from_reset_with_round_certificates
    initial_ram disk sectors inputs boundaries sf memf).
  now apply scalar_exact_board_schedule_with_observed_pmp_csr_phases.
Qed.

End ObservedPmpCsr.
