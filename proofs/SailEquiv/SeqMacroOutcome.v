From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVMProofs.SailEquiv Require Import SeqMacro StoreBuffer.

Import ListNotations.

Record HartMacroObservation := mkHartMacroObservation {
  macro_boundary_outcome : HartOutcome;
  macro_bus_trace : list BusTxn
}.

Section OutcomeMacro.
  Context `{FloatOps} {B : Type}.
  Context (translate : PlatformConfig -> CsrState -> TlbState -> PrivilegeMode ->
    AccessType -> vaddr -> list BusTxn -> TransResult -> Prop).
  Context (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64) (bus : BusSlaveRel B).

  Local Definition observe_event (outcome : HartOutcome) (event : HartEvent) :=
    (outcome, event).

  Inductive hart_labeled_boundary_action :
      HartState -> HartOutcome -> HartEvent -> HartState -> Prop :=
  | LabeledBoundaryBus h outcome txns h' :
      hart_step_using translate (HartOutcome * HartEvent)%type observe_event cfg irqs mtime
        h (outcome, HBus txns) h' ->
      hart_labeled_boundary_action h outcome (HBus txns) h'
  | LabeledBoundaryInterrupt h irq :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = Some irq ->
      hart_labeled_boundary_action h (HTrap true (interrupt_code irq) (Z_to_bv 64 0))
        HInternal (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0))
  | LabeledBoundaryWait h :
      hart_wait h = true ->
      hart_labeled_boundary_action h (waiting_wfi_outcome irqs mtime h)
        HInternal (step_waiting_wfi irqs mtime h).

  Lemma hart_labeled_boundary_action_sound h outcome event h' :
    hart_labeled_boundary_action h outcome event h' ->
    hart_step_using translate (HartOutcome * HartEvent)%type observe_event cfg irqs mtime
      h (outcome, event) h'.
  Proof.
    destruct 1.
    - assumption.
    - eapply (@StepUsing_Interrupt _ translate _ observe_event); eassumption.
    - eapply (@StepUsing_WfiWait _ translate _ observe_event); eassumption.
  Qed.

  Inductive hart_labeled_macro_step :
      HartState -> B -> HartMacroObservation -> HartState -> B -> Prop :=
  | LabeledMacro h b outcome event h1 b1 b2 :
      hart_sbuf h = [] ->
      hart_labeled_boundary_action h outcome event h1 ->
      bus_txns_step bus (hart_event_txns event) b b1 ->
      bus_txns_step bus (map drain_txn (hart_sbuf h1)) b1 b2 ->
      hart_labeled_macro_step h b
        (mkHartMacroObservation outcome (hart_event_txns event ++ map drain_txn (hart_sbuf h1)))
        (set_sbuf h1 []) b2.
End OutcomeMacro.

Definition hart_relaxed_macro_observed {FO : FloatOps} {B : Type} :=
  @hart_labeled_macro_step FO B translate_addr.
Definition hart_direct_macro_observed {FO : FloatOps} {B : Type} :=
  @hart_labeled_macro_step FO B translate_addr_direct.

Section BoundaryObservationErasure.
  Context `{FloatOps} {B : Type}.
  Context (translate : PlatformConfig -> CsrState -> TlbState -> PrivilegeMode ->
    AccessType -> vaddr -> list BusTxn -> TransResult -> Prop).
  Context (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64) (bus : BusSlaveRel B).

  Local Definition with_outcome (outcome : HartOutcome) (event : HartEvent) :=
    (outcome, event).

  Lemma hart_step_outcome_erase h label h' :
    hart_step_using translate (HartOutcome * HartEvent)%type with_outcome cfg irqs mtime
      h label h' ->
    hart_step_with_translation translate cfg irqs mtime h (snd label) h'.
  Proof.
    unfold hart_step_with_translation. destruct 1; cbn [with_outcome snd].
    - eapply (@StepUsing_SbufDrain _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_TlbEvict _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_ICacheEvict _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_Interrupt _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_WfiWait _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_FetchFault _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_IllegalInstr _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_UpperImm _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_Jump _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_Branch _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_IntALU _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_Load _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_LoadFault _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_Store _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_StoreFault _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_LR _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_SC_Success _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_SC_Fail _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_AMO _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_AtomicMisaligned _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_AtomicTransOrProtFault _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_AtomicBusFault _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_FP_Disabled _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_FP_Load _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_FP_LoadFault _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_FP_Store _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_FP_StoreFault _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_FP_WriteFreg _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_FP_WriteXreg _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_FP_IllegalRM _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_CSR _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_CSRFault _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_ECall _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_EBreak _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_MRET _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_SRET _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_XRetFault _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_WFI _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_WFIFault _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_Fence _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_FenceI _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_SFenceVMA _ translate HartEvent (fun _ ev => ev)); eassumption.
    - eapply (@StepUsing_SFenceVMAFault _ translate HartEvent (fun _ ev => ev)); eassumption.
  Qed.

  Lemma hart_step_outcome_add h event h' :
    hart_step_with_translation translate cfg irqs mtime h event h' ->
    exists outcome,
      hart_step_using translate (HartOutcome * HartEvent)%type with_outcome cfg irqs mtime
        h (outcome, event) h'.
  Proof.
    unfold hart_step_with_translation. destruct 1; eexists.
    - eapply (@StepUsing_SbufDrain _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_TlbEvict _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_ICacheEvict _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_Interrupt _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_WfiWait _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_FetchFault _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_IllegalInstr _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_UpperImm _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_Jump _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_Branch _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_IntALU _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_Load _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_LoadFault _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_Store _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_StoreFault _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_LR _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_SC_Success _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_SC_Fail _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_AMO _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_AtomicMisaligned _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_AtomicTransOrProtFault _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_AtomicBusFault _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_FP_Disabled _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_FP_Load _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_FP_LoadFault _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_FP_Store _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_FP_StoreFault _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_FP_WriteFreg _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_FP_WriteXreg _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_FP_IllegalRM _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_CSR _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_CSRFault _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_ECall _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_EBreak _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_MRET _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_SRET _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_XRetFault _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_WFI _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_WFIFault _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_Fence _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_FenceI _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_SFenceVMA _ translate _ with_outcome); eassumption.
    - eapply (@StepUsing_SFenceVMAFault _ translate _ with_outcome); eassumption.
  Qed.

  Lemma hart_boundary_action_outcome_erase h outcome event h' :
    hart_labeled_boundary_action translate cfg irqs mtime h outcome event h' ->
    hart_boundary_action_using cfg irqs mtime translate h event h'.
  Proof.
    destruct 1.
    - apply BoundaryBus.
      change (HBus txns) with (snd (outcome, HBus txns)).
      eapply hart_step_outcome_erase. eassumption.
    - eapply BoundaryInterrupt; eassumption.
    - apply BoundaryWait; assumption.
  Qed.

  Lemma hart_boundary_action_outcome_add h event h' :
    hart_boundary_action_using cfg irqs mtime translate h event h' ->
    exists outcome, hart_labeled_boundary_action translate cfg irqs mtime h outcome event h'.
  Proof.
    destruct 1.
    - edestruct hart_step_outcome_add as [outcome Hstep]; [eassumption |].
      exists outcome. now apply LabeledBoundaryBus.
    - eexists. eapply LabeledBoundaryInterrupt; eassumption.
    - eexists. now apply LabeledBoundaryWait.
  Qed.

  Theorem hart_macro_outcome_erase h b outcome ts h' b' :
    hart_labeled_macro_step translate cfg irqs mtime bus h b
      (mkHartMacroObservation outcome ts) h' b' ->
    hart_seq_macro_step_using cfg irqs mtime bus translate h b ts h' b'.
  Proof.
    intros Hmacro. inversion Hmacro; subst.
    econstructor; [eassumption | | eassumption | eassumption].
    eapply hart_boundary_action_outcome_erase. eassumption.
  Qed.

  Theorem hart_macro_outcome_add h b ts h' b' :
    hart_seq_macro_step_using cfg irqs mtime bus translate h b ts h' b' ->
    exists outcome,
      hart_labeled_macro_step translate cfg irqs mtime bus h b
        (mkHartMacroObservation outcome ts) h' b'.
  Proof.
    destruct 1 as [h b event h1 b1 b2 Hempty Hfirst Hbus Hdrain].
    apply hart_boundary_action_outcome_add in Hfirst as [outcome Hfirst].
    exists outcome. econstructor; eassumption.
  Qed.
End BoundaryObservationErasure.
