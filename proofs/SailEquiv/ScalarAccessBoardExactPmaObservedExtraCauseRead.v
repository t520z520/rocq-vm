(** * Read mcause and scause with Machine zero-source CSRRC, CSRRSI and CSRRCI *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap list decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull SailIrqUpdate ActiveOpImm ScalarAccessActiveLoad
  ScalarAccessPmaRangeComposition XRegBridge MacroSchedule ICacheBoundary SeqMacroOutcome
  BoundaryOutcomeAgreement PCBridge CsrComposition CsrExecCore
  CsrEquiv_TrapCsrs ScalarAccessCauseWrite ScalarAccessBoardCauseWrite
  SailRunDeterminism SailMacroOutcome ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaRetiredBaseFetch ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessCsrDecodeComplete
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardControls ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaIntWrite.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Inductive cause_extra_zero_read_form :=
| CauseCsrRc
| CauseCsrRsImmediate
| CauseCsrRcImmediate.

Local Definition cause_extra_zero_read_op form : ST.csrop :=
  match form with CauseCsrRsImmediate => ST.CSRRS | _ => ST.CSRRC end.

Local Definition cause_extra_zero_read_immediate form : bool :=
  match form with CauseCsrRc => false | _ => true end.

Local Definition cause_extra_zero_read_word supervisor form rd :=
  encode_csr_raw (scalar_cause_addr supervisor) rvc_x0 rd
    (cause_extra_zero_read_immediate form) (cause_extra_zero_read_op form).

Local Definition cause_extra_zero_read_insn supervisor form rd :=
  let addr := scalar_cause_addr supervisor in
  let op := cause_extra_zero_read_op form in
  if cause_extra_zero_read_immediate form then ST.CSRImm (addr, rvc_x0, ST.Regidx rd, op)
  else ST.CSRReg (addr, ST.Regidx rvc_x0, ST.Regidx rd, op).

Definition cause_extra_zero_read_source supervisor form rd :=
  let addr := scalar_cause_addr supervisor in
  let op := vm_csrop (cause_extra_zero_read_op form) in
  if cause_extra_zero_read_immediate form then I_CSRImm op rd rvc_x0 addr
  else I_CSRReg op rd rvc_x0 addr.

Local Lemma vm_decode_cause_extra_zero_read supervisor form rd :
  decode32 (cause_extra_zero_read_word supervisor form rd) = Some (cause_extra_zero_read_source supervisor form rd).
Proof. destruct form; [apply vm_decode_csr_reg | apply vm_decode_csr_imm | apply vm_decode_csr_imm]. Qed.

Local Instance cause_extra_zero_read_instruction_eq : EqDecision ST.instruction :=
  ST.Decidable_eq_instruction.

Local Instance cause_extra_read_regidx_eq : EqDecision ST.regidx :=
  ST.Decidable_eq_regidx.

Local Definition cause_extra_zero_read_decode_check supervisor form (n : Z) :=
  let rd := Z_to_bv 5 n in
  match Sail.ext_decode (cause_extra_zero_read_word supervisor form rd) with
  | ST.Interface.Ret ins => bool_decide (ins = cause_extra_zero_read_insn supervisor form rd)
  | _ => false
  end.

Local Lemma cause_extra_zero_read_decode_certificate supervisor form :
  forallb (cause_extra_zero_read_decode_check supervisor form) (seqZ 0 32) = true.
Proof. destruct supervisor, form; vm_compute; reflexivity. Qed.

Local Lemma sail_decode_cause_extra_zero_read supervisor form rd :
  Sail.ext_decode (cause_extra_zero_read_word supervisor form rd) = ST.returnM (cause_extra_zero_read_insn supervisor form rd).
Proof.
  assert (Hin : In (bv_unsigned rd) (seqZ 0 32)).
  { rewrite <- list_elem_of_In, elem_of_seqZ.
    exact (bv_unsigned_in_range 5 rd). }
  pose proof (proj1 (forallb_forall _ _) (cause_extra_zero_read_decode_certificate supervisor form)
    (bv_unsigned rd) Hin) as Hcheck.
  unfold cause_extra_zero_read_decode_check in Hcheck.
  rewrite Z_to_bv_bv_unsigned in Hcheck.
  destruct (Sail.ext_decode (cause_extra_zero_read_word supervisor form rd)) as [ins|T oc k].
  - apply bool_decide_eq_true in Hcheck. now subst ins.
  - discriminate.
Qed.

Theorem scalar_exact_board_cause_extra_zero_read_from_matched_fetch_with_controls `{FloatOps}
    sys h s step_no supervisor (form : cause_extra_zero_read_form) (rd : reg_id) tlb ic txns fetched t_fetch :
  let raw := cause_extra_zero_read_word supervisor form rd in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let value := scalar_cause_get (hart_csr h) supervisor in
  let retired := retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd value)
    (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_priv h = PrivM ->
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
    Hboundary Hwait Hnone Hpriv Hmatch Htrace.
  pose proof (vm_decode_cause_extra_zero_read supervisor form rd) as Hvm.
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  change (decode32 raw = Some (cause_extra_zero_read_source supervisor form rd)) in Hvm.
  rewrite Hvm in Hsource.
  apply (scalar_exact_board_int_write_from_related_fetch_with_controls 0x80000000 sys h s step_no 4 raw
    (cause_extra_zero_read_source supervisor form rd)
    (cause_extra_zero_read_insn supervisor form rd) (ST.F_Base raw)
    rd value tlb ic txns Hboundary Hwait Hnone); [| | | |exact Htrace].
  - intros _ _ _ _. split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, t_fetch. exact (conj Hfetch (conj Hcache Hframe)).
  - intros sampled_regs addressed result td tf te _ _ _ Hlanding Hdispatch Hgenerated Hexec.
    pose proof (sail_decode_cause_extra_zero_read supervisor form rd) as Hsail.
    change (Sail.ext_decode raw = ST.returnM (cause_extra_zero_read_insn supervisor form rd)) in Hsail.
    assert (Hdecode_regs : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      addressed (cause_extra_zero_read_insn supervisor form rd)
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
      result (board_memory sys) step_no raw (cause_extra_zero_read_insn supervisor form rd)
      false td [] tf [] te (outcome := Sail.RETIRE_SUCCESS)
      Hdispatch Hreenter Hgenerated Hdecode Hlanding I Hexec) as (trace & Hrun).
    exists (active_base_instruction_info sampled_regs raw (cause_extra_zero_read_insn supervisor form rd) false),
      trace. exact Hrun.
  - intros body Hbody.
    assert (Hmachine : ST.register_lookup sail_priv_reg body = ST.Machine).
    { pose proof (R_hart_privilege _ _ Hbody) as Hrelated.
      unfold R_privilege in Hrelated.
      change (ST.register_lookup SailPostlude.sail_priv_reg body = ST.Machine).
      change (hart_priv h) with (hart_priv (set_icache (set_tlb h tlb) ic)) in Hpriv.
      now rewrite Hrelated, Hpriv. }
    assert (Hmisa_body : ST.register_lookup sail_r_misa body = rva20s64_misa).
    { transitivity (csr_misa (hart_csr h)).
      - exact (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hbody)).
      - rewrite <- (R_mc_misa _ _ (R_hart_machine_csrs _ _
          (scalar_exact_boundary_hart _ _ _ _ Hboundary))).
        exact (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary). }
    assert (HS : @eq_vec 1 (Sail._get_Misa_S rva20s64_misa) ('b"1") = true) by reflexivity.
    assert (Hsup : supervisor = true -> exists tr, sail_run (with_registers reject_effects)
      (Sail.currentlyEnabled ST.Ext_S) body true body tr).
    { intros _. exact (Ext_S_true_runs reject_effects body _ Hmisa_body HS). }
    set (src := if cause_extra_zero_read_immediate form then @Sail.zero_extend' 5 64 rvc_x0
      else sail_xread body rvc_x0).
    set (op := cause_extra_zero_read_op form).
    assert (Hw : forall v, exists f tr,
      sail_run (with_registers reject_effects) (Sail.write_CSR (scalar_cause_addr supervisor) v) body
        (@Values.Ok word64 unit f)
        (scalar_cause_set body supervisor
          (legalize_cause_rva20s64 (scalar_cause_lookup body supervisor) v supervisor)) tr).
    { intro v. destruct (scalar_sail_cause_write_runs reject_effects body supervisor v Hmachine) as [tr Htr].
      eexists. exists tr. exact Htr. }
    pose proof (doCSR_trap_csrrc_machine (scalar_cause_addr supervisor) (scalar_cause_reg supervisor)
      (fun old v => legalize_cause_rva20s64 old v supervisor) reject_effects body rd src true
      (scalar_cause_lookup body supervisor) Hmachine
      (ScalarAccessCauseWrite.scalar_cause_addr_not_mip supervisor)
      (ScalarAccessCauseWrite.scalar_cause_addr_not_sip supervisor)
      (fun a => ScalarAccessCauseWrite.scalar_cause_csr_check_runs reject_effects body supervisor a Hsup)
      (ScalarAccessCauseWrite.scalar_cause_csr_read_runs reject_effects body supervisor Hmachine) Hw) as Hrc.
    pose proof (doCSR_trap_csrrs_machine (scalar_cause_addr supervisor) (scalar_cause_reg supervisor)
      (fun old v => legalize_cause_rva20s64 old v supervisor) reject_effects body rd src true
      (scalar_cause_lookup body supervisor) Hmachine
      (ScalarAccessCauseWrite.scalar_cause_addr_not_mip supervisor)
      (ScalarAccessCauseWrite.scalar_cause_addr_not_sip supervisor)
      (fun a => ScalarAccessCauseWrite.scalar_cause_csr_check_runs reject_effects body supervisor a Hsup)
      (ScalarAccessCauseWrite.scalar_cause_csr_read_runs reject_effects body supervisor Hmachine) Hw) as Hrs.
    assert (Hcsr : exists trace,
      sail_run (with_registers reject_effects)
        (Sail.doCSR (scalar_cause_addr supervisor) src (ST.Regidx rd) op
          (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true))
        body Sail.RETIRE_SUCCESS (sail_xwrite body rd (scalar_cause_lookup body supervisor)) trace).
    { destruct form; [exact Hrc | exact Hrs | exact Hrc]. }
    destruct Hcsr as (trace & Hexecute).
    pose proof (ScalarAccessBoardCauseWrite.scalar_cause_hart_lookup _ _ supervisor Hbody) as Hvalue.
    unfold R_scalar_cause in Hvalue.
    rewrite Hvalue in Hexecute.
    destruct form.
    + exact (execute_csr_reg_from_doCSR reject_effects body (scalar_cause_addr supervisor)
        rvc_x0 rd ST.CSRRC _ trace Hexecute).
    + exact (execute_csr_imm_from_doCSR reject_effects body (scalar_cause_addr supervisor)
        rvc_x0 rd ST.CSRRS _ trace Hexecute).
    + exact (execute_csr_imm_from_doCSR reject_effects body (scalar_cause_addr supervisor)
        rvc_x0 rd ST.CSRRC _ trace Hexecute).
  - intro Hf. unfold retired, value.
    replace (retire_to
      (write_xreg (set_icache (set_tlb h tlb) ic) rd (scalar_cause_get (hart_csr h) supervisor))
      (bv_add_Z (hart_pc h) 4))
      with (retire_csr_to (hart_csr h) (scalar_cause_addr supervisor) false
        (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) (hart_csr h))
          rd (scalar_cause_get (hart_csr h) supervisor)) (bv_add_Z (hart_pc h) 4)).
    2: { unfold retire_to, retire_csr_to, bump_counters, write_xreg.
         destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
    set (op := vm_csrop (cause_extra_zero_read_op form)).
    set (src := if cause_extra_zero_read_immediate form then zext64 rvc_x0 else read_xreg h rvc_x0).
    apply (StepUsing_CSR _ _ _ cfg irqs mtime h txns 4 raw tlb ic
      (cause_extra_zero_read_source supervisor form rd) op rd (scalar_cause_addr supervisor)
      src false (scalar_cause_get (hart_csr h) supervisor) (hart_csr h)).
    + exact Hwait.
    + exact Hnone.
    + exact Hf.
    + destruct form.
      * left. exists rvc_x0. repeat split; reflexivity.
      * right. exists rvc_x0. repeat split; reflexivity.
      * right. exists rvc_x0. repeat split; reflexivity.
    + destruct form; change (csr_read cfg (hart_csr h) (hart_priv h) irqs mtime (scalar_cause_addr supervisor)
        = Some (scalar_cause_get (hart_csr h) supervisor));
      rewrite Hpriv; apply ScalarAccessBoardCauseWrite.scalar_read_cause_machine.
    + reflexivity.
Qed.

Theorem scalar_exact_board_reachable_observed_cause_extra_zero_read_retires `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace
    info (supervisor : bool) (form : cause_extra_zero_read_form) (rd : reg_id) :
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = cause_extra_zero_read_word supervisor form rd ->
  hart_priv h = PrivM ->
  exists fetch_txns tlb ic,
    let raw := cause_extra_zero_read_word supervisor form rd in
    let writeback := write_xreg (set_icache (set_tlb h tlb) ic) rd (scalar_cause_get (hart_csr h) supervisor) in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation HRetired fetch_txns) retired ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final retired final /\
    waiting = false /\ final_mem = mem /\ scalar_board_controls_preserved s final /\
    scalar_cause_lookup final supervisor = scalar_cause_get (hart_csr h) supervisor.
Proof.
  intros ram mem initial Hinvariant Hactual Hretired Htyped Hcompressed Hbits Hmachine.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info
    (cause_extra_zero_read_word supervisor form rd) Hinvariant Hactual Hretired Htyped Hcompressed Hbits)
    as (Hactive & fetch_txns & tlb & ic & fetched & t_fetch & Hmatch & Hsafe).
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final
    final_mem trace Hboundary Hactive Hactual Hretired) as Hno_irq.
  destruct (scalar_exact_board_cause_extra_zero_read_from_matched_fetch_with_controls
    sys h s step_no supervisor form rd tlb ic fetch_txns fetched t_fetch
    Hboundary Hactive Hno_irq Hmachine Hmatch Hsafe)
    as (paired & paired_trace & Hlabel & Hpaired & _ & Hclocked & Hexact & Hcontrols).
  destruct Hmatch as (Hsource & Hbus & _).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hpaired)
    as (Hwaiting & Hend & Hmemory & _).
  subst paired.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    fetch_txns 4 (cause_extra_zero_read_word supervisor form rd) (decode32 (cause_extra_zero_read_word supervisor form rd)) tlb ic ram
    Hsize Hcoherent Hsource Hbus)) as Hcoherent_fetch.
  pose proof (ScalarAccessBoardCauseWrite.scalar_cause_hart_lookup _ _ supervisor
    (scalar_exact_boundary_hart _ _ _ _ Hexact)) as Hcause.
  unfold R_scalar_cause in Hcause.
  assert (Hcause_final : scalar_cause_lookup final supervisor = scalar_cause_get (hart_csr h) supervisor).
  { rewrite Hcause. unfold set_sbuf, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); destruct supervisor; reflexivity. }
  exists fetch_txns, tlb, ic.
  refine (conj Hsource (conj Hlabel (conj Hclocked (conj _ (conj Hwaiting
    (conj Hmemory (conj Hcontrols Hcause_final))))))).
  split.
  - eapply rt_trans; [exact Hreach|].
    destruct Hclocked as [[Hschedule _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
  - split; [|exact Hexact].
    change (icache_byte_matches_ram ram
      (hart_icache (write_xreg (set_icache (set_tlb h tlb) ic) rd (scalar_cause_get (hart_csr h) supervisor)))).
    unfold write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hcoherent_fetch.
Qed.

Definition scalar_exact_board_observed_cause_extra_zero_read_input i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info rd supervisor form,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      decode32 (ST.instr_info_instbits info) =
        Some (cause_extra_zero_read_source supervisor form rd).

Theorem scalar_exact_board_observed_cause_extra_zero_read_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_cause_extra_zero_read_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm (Hexit & Htick & Hmachine & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & rd & supervisor & form & Htyped & Hcompressed & Hsource_decode).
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
  assert (Hbits : ST.instr_info_instbits info = cause_extra_zero_read_word supervisor form rd).
  { destruct form.
    - exact (scalar_decoded_csrreg_is_encoded _ (scalar_cause_addr supervisor) rvc_x0 rd ST.CSRRC Hsource_decode).
    - exact (scalar_decoded_csrimm_is_encoded _ (scalar_cause_addr supervisor) rvc_x0 rd ST.CSRRS Hsource_decode).
    - exact (scalar_decoded_csrimm_is_encoded _ (scalar_cause_addr supervisor) rvc_x0 rd ST.CSRRC Hsource_decode). }
  destruct (scalar_exact_board_reachable_observed_cause_extra_zero_read_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info supervisor form rd
    Hinvariant Hrun Hretired ltac:(now rewrite Hactive) Hcompressed Hbits Hmachine_source)
    as (txns & tlb & ic & _ & Hsource & Hclock & Hnext & _ & Hmem & Hcontrols & _).
  set (h' := set_sbuf (retire_to
    (write_xreg (set_icache (set_tlb h tlb) ic) rd (scalar_cause_get (hart_csr h) supervisor))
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
