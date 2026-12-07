(** * CSRRS and CSRRC reads of mscratch with a zero source at the exact-PMA board boundary *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap list decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull SailIrqUpdate ActiveOpImm ScalarAccessActiveLoad
  ScalarAccessPmaRangeComposition XRegBridge MacroSchedule ICacheBoundary SeqMacroOutcome
  BoundaryOutcomeAgreement PCBridge CsrComposition CsrExecCore
  CsrEquiv_PlainRw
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

Local Definition mscratch_zero_read_op (clear : bool) :=
  if clear then ST.CSRRC else ST.CSRRS.

Local Definition mscratch_zero_read_word imm clear rd :=
  encode_csr_raw plain_mscratch_addr rvc_x0 rd imm (mscratch_zero_read_op clear).

Local Definition mscratch_zero_read_insn (imm : bool) clear rd :=
  if imm then ST.CSRImm (plain_mscratch_addr, rvc_x0, ST.Regidx rd, mscratch_zero_read_op clear)
  else ST.CSRReg (plain_mscratch_addr, ST.Regidx rvc_x0, ST.Regidx rd, mscratch_zero_read_op clear).

Local Definition mscratch_zero_read_source (imm : bool) clear rd :=
  let op := vm_csrop (mscratch_zero_read_op clear) in
  if imm then I_CSRImm op rd rvc_x0 plain_mscratch_addr
  else I_CSRReg op rd rvc_x0 plain_mscratch_addr.

Local Lemma vm_decode_mscratch_zero_read imm clear rd :
  decode32 (mscratch_zero_read_word imm clear rd) = Some (mscratch_zero_read_source imm clear rd).
Proof.
  destruct imm; [apply vm_decode_csr_imm|apply vm_decode_csr_reg].
Qed.

Local Instance mscratch_zero_read_instruction_eq : EqDecision ST.instruction :=
  ST.Decidable_eq_instruction.

Local Instance mscratch_read_regidx_eq : EqDecision ST.regidx :=
  ST.Decidable_eq_regidx.

Local Definition mscratch_zero_read_decode_check imm clear (n : Z) :=
  let rd := Z_to_bv 5 n in
  match Sail.ext_decode (mscratch_zero_read_word imm clear rd) with
  | ST.Interface.Ret ins => bool_decide (ins = mscratch_zero_read_insn imm clear rd)
  | _ => false
  end.

Local Lemma mscratch_zero_read_decode_certificate imm clear :
  forallb (mscratch_zero_read_decode_check imm clear) (seqZ 0 32) = true.
Proof. destruct imm, clear; vm_compute; reflexivity. Qed.

Local Lemma sail_decode_mscratch_zero_read imm clear rd :
  Sail.ext_decode (mscratch_zero_read_word imm clear rd) = ST.returnM (mscratch_zero_read_insn imm clear rd).
Proof.
  assert (Hin : In (bv_unsigned rd) (seqZ 0 32)).
  { rewrite <- list_elem_of_In, elem_of_seqZ.
    exact (bv_unsigned_in_range 5 rd). }
  pose proof (proj1 (forallb_forall _ _) (mscratch_zero_read_decode_certificate imm clear)
    (bv_unsigned rd) Hin) as Hcheck.
  unfold mscratch_zero_read_decode_check in Hcheck.
  rewrite Z_to_bv_bv_unsigned in Hcheck.
  destruct (Sail.ext_decode (mscratch_zero_read_word imm clear rd)) as [ins|T oc k].
  - apply bool_decide_eq_true in Hcheck. now subst ins.
  - discriminate.
Qed.

Theorem scalar_exact_board_mscratch_zero_read_from_matched_fetch_with_controls `{FloatOps}
    sys h s step_no imm clear (rd : reg_id) tlb ic txns fetched t_fetch :
  let raw := mscratch_zero_read_word imm clear rd in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let value := csr_mscratch (hart_csr h) in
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
  pose proof (vm_decode_mscratch_zero_read imm clear rd) as Hvm.
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  change (decode32 raw = Some (mscratch_zero_read_source imm clear rd)) in Hvm.
  rewrite Hvm in Hsource.
  apply (scalar_exact_board_int_write_from_related_fetch_with_controls 0x80000000 sys h s step_no 4 raw
    (mscratch_zero_read_source imm clear rd)
    (mscratch_zero_read_insn imm clear rd) (ST.F_Base raw)
    rd value tlb ic txns Hboundary Hwait Hnone); [| | | |exact Htrace].
  - intros _ _ _ _. split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, t_fetch. exact (conj Hfetch (conj Hcache Hframe)).
  - intros sampled_regs addressed result td tf te _ _ _ Hlanding Hdispatch Hgenerated Hexec.
    pose proof (sail_decode_mscratch_zero_read imm clear rd) as Hsail.
    change (Sail.ext_decode raw = ST.returnM (mscratch_zero_read_insn imm clear rd)) in Hsail.
    assert (Hdecode_regs : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      addressed (mscratch_zero_read_insn imm clear rd)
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
      result (board_memory sys) step_no raw (mscratch_zero_read_insn imm clear rd)
      false td [] tf [] te (outcome := Sail.RETIRE_SUCCESS)
      Hdispatch Hreenter Hgenerated Hdecode Hlanding I Hexec) as (trace & Hrun).
    exists (active_base_instruction_info sampled_regs raw (mscratch_zero_read_insn imm clear rd) false),
      trace. exact Hrun.
  - intros body Hbody.
    assert (Hmachine : ST.register_lookup sail_priv_reg body = ST.Machine).
    { pose proof (R_hart_privilege _ _ Hbody) as Hrelated.
      unfold R_privilege in Hrelated.
      change (ST.register_lookup SailPostlude.sail_priv_reg body = ST.Machine).
      change (hart_priv h) with (hart_priv (set_icache (set_tlb h tlb) ic)) in Hpriv.
      now rewrite Hrelated, Hpriv. }
    set (src := if imm then @Sail.zero_extend' 5 64 rvc_x0 else sail_xread body rvc_x0).
    set (op := mscratch_zero_read_op clear).
    assert (Hcsr : exists trace,
      sail_run (with_registers reject_effects)
        (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) op
          (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true))
        body Sail.RETIRE_SUCCESS (sail_xwrite body rd (ST.register_lookup plain_mscratch_reg body)) trace).
    { destruct clear.
      - exact (doCSR_csrrc_mscratch_machine reject_effects body rd src true Hmachine).
      - exact (doCSR_csrrs_mscratch_machine reject_effects body rd src true Hmachine). }
    destruct Hcsr as (trace & Hexecute).
    unfold plain_mscratch_reg in Hexecute.
    rewrite (R_me_mscratch _ _ (R_hart_machine_extra_csrs _ _ Hbody)) in Hexecute.
    destruct imm.
    + exact (execute_csr_imm_from_doCSR reject_effects body plain_mscratch_addr
        rvc_x0 rd op _ trace Hexecute).
    + exact (execute_csr_reg_from_doCSR reject_effects body plain_mscratch_addr
        rvc_x0 rd op _ trace Hexecute).
  - intro Hf. unfold retired, value.
    replace (retire_to
      (write_xreg (set_icache (set_tlb h tlb) ic) rd (csr_mscratch (hart_csr h)))
      (bv_add_Z (hart_pc h) 4))
      with (retire_csr_to (hart_csr h) plain_mscratch_addr false
        (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) (hart_csr h))
          rd (csr_mscratch (hart_csr h))) (bv_add_Z (hart_pc h) 4)).
    2: { unfold retire_to, retire_csr_to, bump_counters, write_xreg.
         destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
    set (op := vm_csrop (mscratch_zero_read_op clear)).
    set (src := if imm then zext64 rvc_x0 else read_xreg h rvc_x0).
    apply (StepUsing_CSR _ _ _ cfg irqs mtime h txns 4 raw tlb ic
      (mscratch_zero_read_source imm clear rd) op rd plain_mscratch_addr
      src false (csr_mscratch (hart_csr h)) (hart_csr h)).
    + exact Hwait.
    + exact Hnone.
    + exact Hf.
    + destruct imm.
      * right. exists rvc_x0. destruct clear; repeat split; reflexivity.
      * left. exists rvc_x0. destruct clear; repeat split; reflexivity.
    + destruct clear; change (csr_read cfg (hart_csr h) (hart_priv h) irqs mtime
        plain_mscratch_addr = Some (csr_mscratch (hart_csr h)));
        rewrite Hpriv; apply csr_read_mscratch_machine.
    + reflexivity.
Qed.

Theorem scalar_exact_board_mscratch_zero_read_from_matched_fetch `{FloatOps}
    sys h s step_no imm clear (rd : reg_id) tlb ic txns fetched t_fetch :
  let raw := mscratch_zero_read_word imm clear rd in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let value := csr_mscratch (hart_csr h) in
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
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final.
Proof.
  cbv zeta.
  intros Hboundary Hwait Hnone Hpriv Hmatch Htrace.
  destruct (scalar_exact_board_mscratch_zero_read_from_matched_fetch_with_controls
    sys h s step_no imm clear rd tlb ic txns fetched t_fetch Hboundary Hwait Hnone Hpriv Hmatch Htrace)
    as (final & trace & Hsource & Hmacro & Houtcome & Hclocked & Hexact & _).
  exists final, trace. exact (conj Hsource (conj Hmacro (conj Houtcome (conj Hclocked Hexact)))).
Qed.

Definition scalar_exact_board_mscratch_read_from_matched_fetch `{FloatOps} :=
  fun sys h s step_no =>
    scalar_exact_board_mscratch_zero_read_from_matched_fetch sys h s step_no false false.

Definition scalar_exact_board_mscratch_zero_read_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  ST.register_lookup sail_priv_reg s = ST.Machine /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists imm clear rd fetched trace,
    sail_run handle (Sail.fetch tt)
      (sampled, mem) (ST.F_Base (mscratch_zero_read_word imm clear rd)) (fetched, mem) trace).

Definition scalar_exact_board_mscratch_read_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  ST.register_lookup sail_priv_reg s = ST.Machine /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists rd fetched trace,
    sail_run handle (Sail.fetch tt)
      (sampled, mem) (ST.F_Base (mscratch_zero_read_word false false rd)) (fetched, mem) trace).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_mscratch_zero_read_round i sys h s :
  related sys h s ->
  scalar_exact_board_mscratch_zero_read_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hmachine & Hdispatch & imm & clear & rd & fetched & t_fetch & Hactual).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hwait : hart_wait h = false) by exact (proj2 (proj2 (R_hart_wait h s Hhart)) Hactive).
  pose proof (R_hart_privilege _ _ Hhart) as Hpriv.
  assert (Hmachine_priv : hart_priv h = PrivM).
  { unfold R_privilege in Hpriv.
    change (ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine) in Hmachine.
    rewrite Hmachine in Hpriv.
    destruct (hart_priv h); try discriminate; reflexivity. }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s (mscratch_zero_read_word imm clear rd)
    fetched t_fetch Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  destruct (scalar_exact_board_mscratch_zero_read_from_matched_fetch sys h s (input_step_no i)
    imm clear rd tlb ic txns fetched t_fetch Hboundary Hwait Hnone Hmachine_priv Hmatch Htrace)
    as (final & trace & _ & Hrun & _ & Hclocked & Hexact).
  set (h' := set_sbuf (retire_to
    (write_xreg (set_icache (set_tlb h tlb) ic) rd (csr_mscratch (hart_csr h)))
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  destruct Hclocked as [[Hsource _ _] _].
  exists sys', h', final, trace. split; [exact Hsource|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
Qed.

Theorem scalar_exact_board_mscratch_read_round i sys h s :
  related sys h s ->
  scalar_exact_board_mscratch_read_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated (Hexit & Htick & Hactive & Hpriv & Hdispatch & rd & fetched & trace & Hfetch).
  apply (scalar_exact_board_mscratch_zero_read_round i sys h s Hrelated).
  split; [exact Hexit|]. split; [exact Htick|]. split; [exact Hactive|].
  split; [exact Hpriv|]. split; [exact Hdispatch|].
  exists false, false, rd, fetched, trace. exact Hfetch.
Qed.

End Replay.
