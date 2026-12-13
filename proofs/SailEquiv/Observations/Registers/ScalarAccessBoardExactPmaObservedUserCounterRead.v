(** * Exact observed replay of lower-mode cycle, time and instret reads *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap list decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull SailIrqUpdate ActiveOpImm ScalarAccessActiveLoad
  ScalarAccessPmaRangeComposition XRegBridge MacroSchedule ICacheBoundary SeqMacroOutcome
  BoundaryOutcomeAgreement PCBridge CsrComposition CsrExecCore
  ScalarAccessMachineTrapCsrRead ScalarAccessUserCounterRead ScalarAccessBoardExactPmaObservedUserCounterReadFetch CsrEquiv_SupervisorVecSatp
  MisaPreservation PrivEquiv_MretSret ScalarAccessCounterGates ScalarAccessCsrDecodeSymbolicComplete
  SailRunDeterminism SailMacroOutcome ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaRetiredBaseFetch ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessCsrDecodeComplete
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardControls ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaIntWrite SailBoardInputs ClintEquiv_Profile.
From RocqVMProofs.SailEquiv Require SailPostlude ScalarAccessUpdateMip.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_user_counter_read_from_matched_fetch_with_controls `{FloatOps}
    sys h s step_no target (rd : reg_id) (immediate clear : bool) tlb ic txns fetched t_fetch :
  let raw := scalar_user_counter_read_word target rd immediate clear in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let value := scalar_user_counter_value target (hart_csr h) mtime in
  let retired := retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd value)
    (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  counter_accessible (hart_csr h) (hart_priv h) (scalar_user_counter_index target) = true ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 4 raw (Some (scalar_user_counter_read_source_insn target rd immediate clear)) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) h_final (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true)
      s (board_memory sys) false final (board_memory sys) trace /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros raw irqs mtime sampled value retired h_final sys_final
    Hboundary Hwait Hnone Hallowed Hmatch Htrace.
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  apply (scalar_exact_board_int_write_from_related_fetch_with_frame 0x80000000 sys h s step_no 4 raw
    (scalar_user_counter_read_source_insn target rd immediate clear)
    (scalar_user_counter_read_insn target rd immediate clear) (ST.F_Base raw)
    rd value tlb ic txns Hboundary Hwait Hnone); [| | | |exact Htrace].
  - intros _ _ _ _. split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, t_fetch. exact (conj Hfetch (conj Hcache Hframe)).
  - intros sampled_regs addressed result td tf te _ _ _ Hlanding Hdispatch Hgenerated Hexec.
    pose proof (sail_decode_user_counter_read_exact target rd immediate clear) as Hsail.
    change (Sail.ext_decode raw = ST.returnM (scalar_user_counter_read_insn target rd immediate clear)) in Hsail.
    assert (Hdecode_regs : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      addressed (scalar_user_counter_read_insn target rd immediate clear)
      addressed []) by (rewrite Hsail; constructor).
    pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board (board_memory sys) _ _ _ _ _ _ Hdecode_regs) as Hdecode.
    assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg sampled_regs))
      (sampled_regs, board_memory sys) false (sampled_regs, board_memory sys) []).
    { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
    destruct (sail_run_hart_active_scalar_base handle
      ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity)
      sampled_regs (board_memory sys) addressed (board_memory sys) addressed (board_memory sys)
      result (board_memory sys) step_no raw (scalar_user_counter_read_insn target rd immediate clear)
      false td [] tf [] te (outcome := Sail.RETIRE_SUCCESS)
      Hdispatch Hreenter Hgenerated Hdecode Hlanding I Hexec) as (trace & Hrun).
    exists (active_base_instruction_info sampled_regs raw (scalar_user_counter_read_insn target rd immediate clear) false),
      trace. exact Hrun.
  - intros body Hbody Hdata.
    assert (Htime : ST.register_lookup sail_mtime_reg body = mtime).
    { change (scalar_fetch_data_reg_frame sampled body) in Hdata.
      rewrite Hdata by discriminate.
      unfold sampled.
      rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity.
      exact (R_clint_mtime _ _
        (sail_board_clint_agrees _ _ (scalar_exact_boundary_devices _ _ _ _ Hboundary))). }
    assert (Hvalue : scalar_user_counter_lookup target body = value).
    { apply (scalar_user_counter_lookup_agrees target (set_icache (set_tlb h tlb) ic) body mtime
        Hbody Htime). }
    assert (Hmisa : ST.register_lookup SailPostlude.sail_misa_reg body = rva20s64_misa).
    { transitivity (csr_misa (hart_csr h)).
      - exact (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hbody)).
      - rewrite <- (R_mc_misa _ _ (R_hart_machine_csrs _ _
          (scalar_exact_boundary_hart _ _ _ _ Hboundary))).
        exact (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary). }
    assert (HS : hart_priv h = PrivU -> exists tr, sail_run (with_registers reject_effects)
      (Sail.currentlyEnabled ST.Ext_S) body true body tr).
    { intros _. apply sail_misa_s_enabled_run. rewrite Hmisa. reflexivity. }
    rewrite <- Hvalue.
    exact (sail_execute_user_counter_read reject_effects body (set_icache (set_tlb h tlb) ic)
      target rd immediate clear Hbody HS Hallowed).
  - exact (scalar_user_counter_read_source_retires cfg irqs mtime h txns raw tlb ic
      target rd immediate clear Hallowed Hwait Hnone).
Qed.

Theorem scalar_exact_board_observed_user_counter_read_retires `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_user_counter_read_input i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists target rd txns tlb ic,
    let h_read := set_icache (set_tlb h tlb) ic in
    let value := scalar_user_counter_value target (hart_csr h) (clint_mtime (sys_clint sys)) in
    let writeback := write_xreg h_read rd value in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys)) in
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) retired (sys_ram sys) /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' retired final /\
    waiting = false /\ final_mem = board_memory sys' /\
    scalar_board_controls_preserved s final.
Proof.
  intros Hinvariant Hadmit Hactual.
  destruct (scalar_exact_board_observed_user_counter_read_fetch initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hadmit Hactual)
    as (target & rd & immediate & clear & txns & tlb & ic & fetched & tf
      & Hlower & Haccess & Hactive & Hnone & Hobserved & Hmatch & Hsafe & _).
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof Hadmit as (Hexit & Htick & _).
  rewrite Hexit, Htick in Hactual.
  destruct (scalar_exact_board_user_counter_read_from_matched_fetch_with_controls sys h s (input_step_no i)
    target rd immediate clear tlb ic txns fetched tf
    Hboundary Hactive Hnone Haccess Hmatch Hsafe)
    as (paired & paired_trace & Hlabel & Hmacro & _ & Hclock & Hboundary' & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hmacro)
    as (Hwaiting & Hend & Hmem & _).
  subst paired.
  pose proof Hmatch as (Hsource & Hbus & _).
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 (scalar_user_counter_read_word target rd immediate clear)
    (Some (scalar_user_counter_read_source_insn target rd immediate clear)) tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus)) as Hicache.
  exists target, rd, txns, tlb, ic.
  refine (conj Hlabel (conj Hobserved (conj Hclock
    (conj _ (conj Hwaiting (conj Hmem Hcontrols)))))).
  split.
  - eapply rt_trans; [exact Hreach|]. apply scalar_exact_board_silent_steps_reachable.
    exact (scalar_macro_execution_schedule _ _ _ _ _ _ _ _
      (scalar_clocked_macro_execution _ _ _ _ _ _ _ _ Hclock)).
  - split; [|exact Hboundary'].
    cbn [set_sbuf retire_to set_pc].
    unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
Qed.

Theorem scalar_exact_board_observed_user_counter_read_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_user_counter_read_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  destruct (scalar_exact_board_observed_user_counter_read_retires initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hadmit Hrun)
    as (target & rd & txns & tlb & ic
      & Hsource & Hobserved & Hclock & Hnext & _ & Hmem & Hcontrols).
  set (h' := set_sbuf (retire_to
    (write_xreg (set_icache (set_tlb h tlb) ic) rd
      (scalar_user_counter_value target (hart_csr h) (clint_mtime (sys_clint sys))))
    (bv_add_Z (hart_pc h) 4)) []).
  exists (scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))), h',
    (mkHartMacroObservation HRetired txns).
  split; [exact Hmem|]. constructor.
  - exact Hsource.
  - exact Hobserved.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.
