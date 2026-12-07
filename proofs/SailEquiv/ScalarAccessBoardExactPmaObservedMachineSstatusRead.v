(** * Exact observed replay of machine sstatus reads *)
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
  ScalarAccessMachineTrapCsrRead ScalarAccessMachineSstatusRead CsrEquiv_Mstatus
  BoardSstatusFixedPreservation BoardMstatusSdPreservation ScalarAccessBoardInitialBare
  PrivEquiv_MretSret ScalarAccessCounterGates ScalarAccessCsrDecodeSymbolicComplete
  SailRunDeterminism SailMacroOutcome ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaRetiredBaseFetch ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessCsrDecodeComplete
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardControls ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaIntWrite.
From RocqVMProofs.SailEquiv Require SailPostlude ActualResetRHart.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_machine_sstatus_read_from_matched_fetch_with_controls `{FloatOps}
    sys h s step_no (rd : reg_id) (immediate clear : bool) tlb ic txns fetched t_fetch :
  let raw := machine_sstatus_read_word rd immediate clear in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let value := get_sstatus (hart_csr h) in
  let retired := retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd value)
    (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_priv h = PrivM ->
  machine_sstatus_read_profile (csr_mstatus (hart_csr h)) ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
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
    Hboundary Hwait Hnone Hpriv Hprofile Hmatch Htrace.
  assert (Hvm : decode32 raw = Some (machine_sstatus_read_source_insn rd immediate clear)).
  { unfold raw, machine_sstatus_read_word, machine_sstatus_read_source_insn, machine_trap_csr_read_op, machine_trap_csr_read_source_op.
    destruct immediate, clear.
    - apply (vm_decode_csr_imm sstatus_addr rvc_x0 rd ST.CSRRC).
    - apply (vm_decode_csr_imm sstatus_addr rvc_x0 rd ST.CSRRS).
    - apply (vm_decode_csr_reg sstatus_addr rvc_x0 rd ST.CSRRC).
    - apply (vm_decode_csr_reg sstatus_addr rvc_x0 rd ST.CSRRS). }
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  change (decode32 raw = Some (machine_sstatus_read_source_insn rd immediate clear)) in Hvm.
  rewrite Hvm in Hsource.
  apply (scalar_exact_board_int_write_from_related_fetch_with_controls 0x80000000 sys h s step_no 4 raw
    (machine_sstatus_read_source_insn rd immediate clear)
    (machine_sstatus_read_insn rd immediate clear) (ST.F_Base raw)
    rd value tlb ic txns Hboundary Hwait Hnone); [| | | |exact Htrace].
  - intros _ _ _ _. split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, t_fetch. exact (conj Hfetch (conj Hcache Hframe)).
  - intros sampled_regs addressed result td tf te _ _ _ Hlanding Hdispatch Hgenerated Hexec.
    pose proof (scalar_sail_decode_csr_symbolic sstatus_addr rvc_x0 rd immediate
      (machine_trap_csr_read_op clear)) as Hsail.
    change (Sail.ext_decode raw = ST.returnM (machine_sstatus_read_insn rd immediate clear)) in Hsail.
    assert (Hdecode_regs : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      addressed (machine_sstatus_read_insn rd immediate clear)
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
      result (board_memory sys) step_no raw (machine_sstatus_read_insn rd immediate clear)
      false td [] tf [] te (outcome := Sail.RETIRE_SUCCESS)
      Hdispatch Hreenter Hgenerated Hdecode Hlanding I Hexec) as (trace & Hrun).
    exists (active_base_instruction_info sampled_regs raw (machine_sstatus_read_insn rd immediate clear) false),
      trace. exact Hrun.
  - intros body Hbody.
    assert (Hmachine : ST.register_lookup sail_priv_reg body = ST.Machine).
    { pose proof (R_hart_privilege _ _ Hbody) as Hrelated.
      unfold R_privilege in Hrelated.
      change (ST.register_lookup SailPostlude.sail_priv_reg body = ST.Machine).
      change (hart_priv h) with (hart_priv (set_icache (set_tlb h tlb) ic)) in Hpriv.
      now rewrite Hrelated, Hpriv. }
    pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hbody)) as Hmstatus.
    change (ST.register_lookup mstatus_reg body = csr_mstatus (hart_csr h)) in Hmstatus.
    assert (Hvalue : scalar_sstatus_lookup body = value).
    { exact (f_equal (fun word => bv_and (mstatus_sync_sd word) sstatus_read_mask) Hmstatus). }
    assert (Hbody_profile : machine_sstatus_read_profile (ST.register_lookup mstatus_reg body)).
    { now rewrite Hmstatus. }
    assert (Hmisa : ST.register_lookup SailPostlude.sail_misa_reg body = rva20s64_misa).
    { transitivity (csr_misa (hart_csr h)).
      - exact (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hbody)).
      - rewrite <- (R_mc_misa _ _ (R_hart_machine_csrs _ _
          (scalar_exact_boundary_hart _ _ _ _ Hboundary))).
        exact (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary). }
    assert (HS : exists tr, sail_run (with_registers reject_effects)
      (Sail.currentlyEnabled ST.Ext_S) body true body tr).
    { apply sail_misa_s_enabled_run. rewrite Hmisa. reflexivity. }
    rewrite <- Hvalue.
    exact (sail_execute_machine_sstatus_read reject_effects body rd immediate clear Hmachine Hbody_profile HS).
  - exact (machine_sstatus_read_source_retires cfg irqs mtime h txns raw tlb ic
      rd immediate clear Hpriv Hwait Hnone).
Qed.

Theorem scalar_exact_board_reachable_observed_machine_sstatus_read_retires `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace
    info (rd : reg_id) (immediate clear : bool) :
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = machine_sstatus_read_word rd immediate clear ->
  hart_priv h = PrivM ->
  exists fetch_txns tlb ic,
    let raw := machine_sstatus_read_word rd immediate clear in
    let writeback := write_xreg (set_icache (set_tlb h tlb) ic) rd (get_sstatus (hart_csr h)) in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation HRetired fetch_txns) retired ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final retired final /\
    waiting = false /\ final_mem = mem /\ scalar_board_controls_preserved s final.
Proof.
  intros ram mem initial Hinvariant Hactual Hretired Htyped Hcompressed Hbits Hmachine.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info
    (machine_sstatus_read_word rd immediate clear) Hinvariant Hactual Hretired Htyped Hcompressed Hbits)
    as (Hactive & fetch_txns & tlb & ic & fetched & t_fetch & Hmatch & Hsafe).
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  assert (Hprofile : machine_sstatus_read_profile (csr_mstatus (hart_csr h))).
  { pose proof Hreach as Hreset_reach. unfold scalar_board_reset_sys in Hreset_reach.
    pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
    split.
    - exact (reachable_board_hart_sstatus_fixed_clear board ActualResetRHart.reset_pc
        nil initial_ram disk sectors sys Hreset_reach 0%nat h Hlookup).
    - exact (reachable_system_mstatus_sd_synced board ActualResetRHart.reset_pc
        nil initial_ram disk sectors sys Hreset_reach 0%nat h Hlookup). }
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final
    final_mem trace Hboundary Hactive Hactual Hretired) as Hno_irq.
  destruct (scalar_exact_board_machine_sstatus_read_from_matched_fetch_with_controls
    sys h s step_no rd immediate clear tlb ic fetch_txns fetched t_fetch
    Hboundary Hactive Hno_irq Hmachine Hprofile Hmatch Hsafe)
    as (paired & paired_trace & Hlabel & Hpaired & _ & Hclocked & Hexact & Hcontrols).
  destruct Hmatch as (Hsource & Hbus & _).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hpaired)
    as (Hwaiting & Hend & Hmemory & _).
  subst paired.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    fetch_txns 4 (machine_sstatus_read_word rd immediate clear) (decode32 (machine_sstatus_read_word rd immediate clear)) tlb ic ram
    Hsize Hcoherent Hsource Hbus)) as Hcoherent_fetch.
  exists fetch_txns, tlb, ic.
  refine (conj Hsource (conj Hlabel (conj Hclocked (conj _ (conj Hwaiting
    (conj Hmemory Hcontrols)))))).
  split.
  - eapply rt_trans; [exact Hreach|].
    destruct Hclocked as [[Hschedule _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
  - split; [|exact Hexact].
    change (icache_byte_matches_ram ram
      (hart_icache (write_xreg (set_icache (set_tlb h tlb) ic) rd (get_sstatus (hart_csr h))))).
    unfold write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hcoherent_fetch.
Qed.

Definition scalar_exact_board_observed_machine_sstatus_read_input i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info rd immediate clear,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      decode32 (ST.instr_info_instbits info) =
        Some (machine_sstatus_read_source_insn rd immediate clear).

Theorem scalar_exact_board_observed_machine_sstatus_read_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_machine_sstatus_read_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm
    (Hexit & Htick & Hmachine & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & rd & immediate & clear & Htyped & Hcompressed & Hsource_decode).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  assert (Hretired : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome.
    change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
    rewrite Hactive.
    exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))).
    exact (conj Htyped eq_refl). }
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (R_hart_privilege _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hpriv.
  assert (Hmachine_source : hart_priv h = PrivM).
  { unfold R_privilege in Hpriv. rewrite Hmachine in Hpriv.
    destruct (hart_priv h); discriminate || reflexivity. }
  assert (Hbits : ST.instr_info_instbits info = machine_sstatus_read_word rd immediate clear).
  { unfold machine_sstatus_read_word, machine_sstatus_read_source_insn, machine_trap_csr_read_op, machine_trap_csr_read_source_op in Hsource_decode |- *.
    destruct immediate, clear.
    - exact (scalar_decoded_csrimm_is_encoded _ sstatus_addr rvc_x0 rd ST.CSRRC Hsource_decode).
    - exact (scalar_decoded_csrimm_is_encoded _ sstatus_addr rvc_x0 rd ST.CSRRS Hsource_decode).
    - exact (scalar_decoded_csrreg_is_encoded _ sstatus_addr rvc_x0 rd ST.CSRRC Hsource_decode).
    - exact (scalar_decoded_csrreg_is_encoded _ sstatus_addr rvc_x0 rd ST.CSRRS Hsource_decode). }
  destruct (scalar_exact_board_reachable_observed_machine_sstatus_read_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info rd immediate clear
    Hinvariant Hrun Hretired ltac:(now rewrite Hactive) Hcompressed Hbits Hmachine_source)
    as (txns & tlb & ic & _ & Hsource & Hclock & Hnext & _ & Hmem & Hcontrols).
  set (h' := set_sbuf (retire_to
    (write_xreg (set_icache (set_tlb h tlb) ic) rd (get_sstatus (hart_csr h)))
    (bv_add_Z (hart_pc h) 4)) []).
  exists (scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))), h',
    (mkHartMacroObservation HRetired txns). split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired). now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.
