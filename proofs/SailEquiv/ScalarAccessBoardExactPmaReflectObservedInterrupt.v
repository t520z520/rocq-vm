(** * Reflect an observed asynchronous macro to the selected source interrupt *)
From Stdlib Require Import List ZArith Program.Equality.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailEarlyReturn ClockBridge PCBridge ActiveOpImm MemComposition
  SailPhysicalBus SailScalarPhysicalBus SailIrqUpdate ScalarAccessEarlyReturnInversion.

From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailMacro SailMacroOutcome
  SailStepObservation BoundaryOutcomeAgreement SeqMacroOutcome SailPostlude MacroSchedule
  HartStateEquiv IrqEquivSelect IrqEquivSourceMipBridge IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessActiveDispatchInversion
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaObservedActive
  ScalarAccessBoardExactPmaObservedTrapFetchMatch ScalarAccessBoardExactPmaActiveInterrupt
  ScalarAccessBoardExactPmaObservedPendingInterrupt ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessSampledActiveInversion ScalarAccessSampledNoIrq ScalarAccessNoIrqDispatch.

Import ListNotations.
Open Scope Z_scope.

Local Ltac scalar_invert_active_prefix Hrun Hno_extra Hexpected :=
  let middle := fresh "middle" in
  let value := fresh "value" in
  let prefix := fresh "prefix" in
  let suffix := fresh "suffix" in
  let Hactual := fresh "Hactual_prefix" in
  let Hrest := fresh "Hrest" in
  let Htrace := fresh "Hconcat" in
  let Hvalue := fresh "Hvalue" in
  let Hmiddle := fresh "Hmiddle" in
  first [
    destruct (scalar_run_lift_then_catch_inversion _ Hno_extra _ _ _ _ _ _ Hrun)
      as (middle & value & prefix & suffix & Hactual & Hrest & Htrace)
  | destruct (scalar_run_lift_then_catch2_inversion _ Hno_extra _ _ _ _ _ _ _ Hrun)
      as (middle & value & prefix & suffix & Hactual & Hrest & Htrace) ];
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hexpected)
    as (Hvalue & Hmiddle & _);
  subst value middle;
  clear Hrun Htrace Hactual;
  rename Hrest into Hrun;
  cbn beta iota zeta in Hrun.

Local Ltac scalar_invert_active_reg Hrun Hno_extra :=
  lazymatch type of Hrun with
  | sail_run ?handle
      (ST.Defs.catch_early_return (ST.Defs.bind (ST.Defs.liftR (ST.Defs.read_reg ?r)) _))
      (?regs, ?mem) _ _ _ =>
      let Hcanonical := fresh "Hcanonical" in
      assert (Hcanonical : exists tr, sail_run handle (ST.Defs.read_reg r)
        (regs, mem) (ST.register_lookup r regs) (regs, mem) tr)
        by (eexists; econstructor; [reflexivity|constructor]);
      let tr := fresh "tregister" in
      destruct Hcanonical as [tr Hcanonical];
      scalar_invert_active_prefix Hrun Hno_extra Hcanonical;
      clear Hcanonical
  end.

Local Ltac scalar_peel_active_lift Hrun Hno_extra result :=
  let middle := fresh "middle" in
  let prefix := fresh "prefix" in
  let suffix := fresh "suffix" in
  let Hactual := fresh "Hprefix" in
  let Hrest := fresh "Hrest" in
  first [
    destruct (scalar_run_lift_then_catch_inversion _ Hno_extra _ _ _ _ _ _ Hrun)
      as (middle & result & prefix & suffix & Hactual & Hrest & _)
  | destruct (scalar_run_lift_then_catch2_inversion _ Hno_extra _ _ _ _ _ _ _ Hrun)
      as (middle & result & prefix & suffix & Hactual & Hrest & _)
  | destruct (scalar_run_lift_then_catch3_inversion _ Hno_extra _ _ _ _ _ _ _ _ Hrun)
      as (middle & result & prefix & suffix & Hactual & Hrest & _) ];
  clear Hrun Hactual;
  rename Hrest into Hrun;
  cbn beta iota zeta in Hrun.

Local Ltac scalar_peel_active_unit Hrun Hno_extra :=
  let result := fresh "unused" in scalar_peel_active_lift Hrun Hno_extra result.

Local Ltac scalar_finish_active_return Hrun :=
  cbn [ST.Defs.bind ST.Defs.catch_early_return ST.Interface.iMon_bind] in Hrun;
  dependent destruction Hrun.

Local Ltac scalar_peel_active_execution Hrun Hno_extra :=
  let execution := fresh "execution" in
  scalar_peel_active_lift Hrun Hno_extra execution;
  destruct execution; cbn beta iota zeta in Hrun;
    first [rewrite mr_bind_return in Hrun
      | rewrite mr_bind_returnm in Hrun
      | scalar_peel_active_unit Hrun Hno_extra;
        first [rewrite mr_bind_return in Hrun | rewrite mr_bind_returnm in Hrun]];
    cbn beta iota zeta in Hrun.

Theorem sail_scalar_active_without_dispatch_cannot_report_pending_interrupt bcfg step_no
    s mem t_dispatch intr target active_final t_active :
  let handle := sail_scalar_physical_effects bcfg in
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_dispatch ->
  sail_run handle (Sail.run_hart_active step_no)
    (s, mem) (ST.Step_Pending_Interrupt (intr, target)) active_final t_active ->
  False.
Proof.
  intros handle Hirq Hrun.
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram]. reflexivity. }
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) false (s, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hvirtual : forall regs memory, exists tr, sail_run handle (Sail.inVirtualPrivilege tt)
    (regs, memory) (Sail.privLevel_is_virtual (ST.register_lookup sail_priv_reg regs))
    (regs, memory) tr).
  { intros regs memory. unfold Sail.inVirtualPrivilege, sail_priv_reg.
    eexists. econstructor; [reflexivity|constructor]. }
  unfold Sail.run_hart_active in Hrun.
  scalar_invert_active_reg Hrun Hno_extra.
  rewrite MemComposition.pending_trigger_disabled, mr_lift_return, mr_bind_return in Hrun.
  cbn beta iota zeta in Hrun. try rewrite mr_seq_return in Hrun.
  scalar_invert_active_reg Hrun Hno_extra.
  scalar_invert_active_prefix Hrun Hno_extra Hirq.
  try rewrite mr_seq_return in Hrun.
  scalar_invert_active_reg Hrun Hno_extra.
  scalar_invert_active_reg Hrun Hno_extra.
  destruct (Hvirtual s mem) as [tvirtual Hvirtual_before].
  scalar_invert_active_prefix Hrun Hno_extra Hvirtual_before.
  rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return in Hrun.
  cbn beta iota zeta in Hrun. try rewrite mr_seq_return in Hrun.
  scalar_invert_active_reg Hrun Hno_extra.
  scalar_invert_active_prefix Hrun Hno_extra Hreenter.
  scalar_peel_active_lift Hrun Hno_extra fetch_result.
  match type of Hrun with sail_run _ _ ?state _ _ _ =>
    destruct state as [fetched_regs fetched_memory]
  end.
  destruct fetch_result as [ext_error | word | half | fetch_context];
    cbn [Sail.ext_fetch_hook Sail.sail_instr_announce Sail.fetch_callback] in Hrun.
  all: try solve [scalar_finish_active_return Hrun].
  all: scalar_invert_active_reg Hrun Hno_extra;
       scalar_invert_active_reg Hrun Hno_extra;
       scalar_invert_active_reg Hrun Hno_extra;
       destruct (Hvirtual fetched_regs fetched_memory) as (tvirtual_fetch & Hvirtual_after);
       scalar_invert_active_prefix Hrun Hno_extra Hvirtual_after;
       rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return in Hrun;
       cbn beta iota zeta in Hrun; try rewrite mr_seq_return in Hrun;
       scalar_peel_active_lift Hrun Hno_extra instruction;
       cbn [Sail.get_config_print_instr] in Hrun; repeat rewrite mr_seq_return in Hrun.
  - unfold ST.Defs.and_boolM in Hrun.
    scalar_peel_active_lift Hrun Hno_extra landing.
    destruct landing; cbn beta iota zeta in Hrun;
      try rewrite mr_bind_returnm in Hrun; cbn beta iota zeta in Hrun.
    + destruct (Sail.is_lpad_instruction instruction); cbn beta iota zeta in Hrun.
      * scalar_peel_active_unit Hrun Hno_extra.
        scalar_peel_active_unit Hrun Hno_extra.
        scalar_peel_active_execution Hrun Hno_extra; scalar_finish_active_return Hrun.
      * scalar_peel_active_unit Hrun Hno_extra.
        scalar_finish_active_return Hrun.
    + scalar_peel_active_unit Hrun Hno_extra.
      scalar_peel_active_unit Hrun Hno_extra.
      scalar_peel_active_execution Hrun Hno_extra; scalar_finish_active_return Hrun.
  - scalar_peel_active_lift Hrun Hno_extra landing.
    destruct landing; cbn beta iota zeta in Hrun.
    + scalar_peel_active_unit Hrun Hno_extra.
      scalar_finish_active_return Hrun.
    + scalar_peel_active_lift Hrun Hno_extra enabled.
      destruct enabled; cbn beta iota zeta in Hrun.
      * scalar_peel_active_unit Hrun Hno_extra.
        scalar_peel_active_unit Hrun Hno_extra.
        scalar_peel_active_execution Hrun Hno_extra; scalar_finish_active_return Hrun.
      * scalar_finish_active_return Hrun.
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_observed_asynchronous_trap_selects_interrupt `{FloatOps}
    sys h s step_no waiting final final_mem trace cause trap_address :
  let mem := board_memory sys in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap true cause trap_address) ->
  hart_wait h = false /\
  exists irq,
    select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = Some irq /\
    cause = interrupt_code irq /\ trap_address = Z_to_bv 64 0.
Proof.
  intros mem irqs mtime Hboundary Hactual Hobserve.
  assert (Hwait : hart_wait h = false).
  { eapply (scalar_exact_board_observation_except_wfi_starts_active 0x80000000 sys h s step_no
      waiting final final_mem trace (HTrap true cause trap_address) Hboundary Hactual Hobserve);
    discriminate. }
  split; [exact Hwait|].
  set (irq_updated := sail_mip_before_callback s).
  set (sampled := sample_retirement_state irq_updated).
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s step_no false Hboundary)
    as ([t_update Hupdate] & Hmip & Hmask & Hhart & _ & _ & _ & Hmisa).
  assert (Hsample_active : ST.register_lookup sail_hart_state_reg sampled = ST.HART_ACTIVE tt)
    by exact (R_hart_active h sampled Hhart Hwait).
  assert (Hirq_active : ST.register_lookup sail_hart_state_reg irq_updated = ST.HART_ACTIVE tt).
  { unfold sampled in Hsample_active. now rewrite sample_retirement_lookup_other in Hsample_active by reflexivity. }
  destruct (sail_macro_sampled_active_inversion board step_no false (fun _ => true)
    s mem irq_updated waiting final final_mem trace t_update Hupdate Hsample_active Hactual)
    as (observed & (active_regs, active_mem) & t_active & Hactive).
  destruct (ScalarAccessBoardExactPmaObservedTrapFetchMatch.scalar_active_dispatch_prefix_from_observed_body
    board step_no false s mem irq_updated mem active_regs active_mem observed
    t_update t_active Hupdate Hirq_active Hactive)
    as (prefix & Hcanonical_prefix).
  destruct Hobserve as (old_obs & (Hinitial & (old_step & middle & before & after & Hprefix & Htrace & ->))
    & Houtcome).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hprefix Hcanonical_prefix)
    as (Hstep & _).
  subst old_step. simpl in Houtcome.
  assert (Htyped : exists intr target,
      observed = ST.Step_Pending_Interrupt (intr, target) /\
      cause = uint (Sail.interruptType_bits_forwards intr) /\ trap_address = Z_to_bv 64 0).
  { destruct observed as [[intr target] | | | | | [execution info] | reason];
      cbn [sail_architectural_outcome] in Houtcome.
    - inversion Houtcome; subst. eauto.
    - discriminate Houtcome.
    - discriminate Houtcome.
    - discriminate Houtcome.
    - unfold sail_exception_outcome in Houtcome. discriminate Houtcome.
    - destruct execution; cbn in Houtcome;
        repeat match type of Houtcome with
        | context [match ?x with _ => _ end] => destruct x eqn:?
        end; try unfold sail_exception_outcome in Houtcome; discriminate Houtcome.
    - destruct reason; discriminate Houtcome. }
  destruct Htyped as (intr & target & -> & Hcause & Haddress).
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa sampled)) ('b"1") = true).
  { change (ST.register_lookup sail_r_misa sampled = rva20s64_misa) in Hmisa.
    rewrite Hmisa. reflexivity. }
  assert (Hmask_sampled : six_irq_mask (sail_mip_raw sampled)).
  { unfold sampled, sail_mip_raw. rewrite sample_retirement_lookup_other by reflexivity. exact Hmask. }
  assert (Hmip_sampled : source_sail_mip_boundary (hart_csr h) irqs mtime sampled).
  { unfold sampled. now apply scalar_sample_retirement_mip_boundary. }
  destruct (sail_scalar_dispatch_interrupt_agrees board h sampled mem irqs mtime
    Hhart HS Hmip_sampled Hmask_sampled) as (td & Hdispatch).
  destruct (select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime) as [irq|] eqn:Hselected;
    simpl in Hdispatch.
  - destruct (sail_scalar_active_dispatch_inversion board step_no sampled mem
      (ST.Step_Pending_Interrupt (intr, target)) (active_regs, active_mem) t_active Hactive)
      as (d & dispatched & t & Hactual_dispatch & Hshape).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual_dispatch Hdispatch) as (-> & _).
    simpl in Hshape. destruct Hshape as [Heq _]. inversion Heq; subst intr.
    exists irq. split; [reflexivity|]. split; [|exact Haddress].
    rewrite Hcause. destruct irq; reflexivity.
  - exfalso. exact (sail_scalar_active_without_dispatch_cannot_report_pending_interrupt board
      step_no sampled mem td intr target (active_regs, active_mem) t_active Hdispatch Hactive).
Qed.

Definition scalar_exact_board_asynchronous_interrupt_input `{FloatOps}
    initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists cause trap_address,
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap true cause trap_address).

Theorem scalar_exact_board_asynchronous_interrupt_implies_pending_input `{FloatOps}
    initial_ram disk sectors i s mem :
  scalar_exact_board_asynchronous_interrupt_input initial_ram disk sectors i s mem ->
  scalar_exact_board_observed_pending_interrupt_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  split; [exact Hexit|]. split; [exact Htick|].
  intros sys h waiting final final_mem trace Hmem Hboundary Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hboundary Hrun)
    as (cause & trap_address & Hobserve).
  subst mem. rewrite Hexit, Htick in Hrun. rewrite Hexit in Hobserve.
  destruct Hboundary as [Hexact _].
  destruct Hexact as (_ & _ & Hboundary).
  destruct (scalar_exact_board_observed_asynchronous_trap_selects_interrupt
    sys h s (input_step_no i) waiting final final_mem trace cause trap_address
    Hboundary Hrun Hobserve) as (Hactive & irq & Hselected & _).
  exists irq. exact (conj Hselected (or_introl Hactive)).
Qed.
