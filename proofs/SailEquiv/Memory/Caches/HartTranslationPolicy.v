(** * Changing the translation policy for an instruction with equal translations *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVMProofs.SailEquiv Require Import SeqMacro SeqMacroOutcome.

Definition hart_translator := PlatformConfig -> CsrState -> TlbState -> PrivilegeMode ->
  AccessType -> vaddr -> list BusTxn -> TransResult -> Prop.

Definition translators_imply_at (from to : hart_translator)
    (cfg : PlatformConfig) (cs : CsrState) (priv : PrivilegeMode) : Prop :=
  forall tlb access va txns result,
    from cfg cs tlb priv access va txns result -> to cfg cs tlb priv access va txns result.

Section AccessPolicy.
  Context (from to : hart_translator).
  Context (cfg : PlatformConfig) (cs : CsrState) (priv : PrivilegeMode).
  Context (Htranslate : translators_imply_at from to cfg cs priv).

  Local Lemma fetch_half_change_policy tlb ic va txns result :
    fetch_half_using from cfg cs tlb ic priv va txns result ->
    fetch_half_using to cfg cs tlb ic priv va txns result.
  Proof.
    destruct 1.
    - eapply FetchHalf_TransFault; try eassumption; eapply Htranslate; eassumption.
    - eapply FetchHalf_PmpPmaFault; try eassumption; eapply Htranslate; eassumption.
    - eapply FetchHalf_ICacheHit; try eassumption; eapply Htranslate; eassumption.
    - eapply FetchHalf_BusOk; try eassumption; eapply Htranslate; eassumption.
    - eapply FetchHalf_BusFault; try eassumption; eapply Htranslate; eassumption.
  Qed.

  Lemma load_chunks_change_policy sbuf tlb chunks txns result :
    load_chunks_using from cfg cs priv sbuf tlb chunks txns result ->
    load_chunks_using to cfg cs priv sbuf tlb chunks txns result.
  Proof.
    assert (Hchunk : forall t va w trace r,
      load_chunk_using from cfg cs priv sbuf t va w trace r ->
      load_chunk_using to cfg cs priv sbuf t va w trace r).
    { intros t va w trace r Hr. destruct Hr.
      - eapply LoadChunk_TransFault; try eassumption; eapply Htranslate; eassumption.
      - eapply LoadChunk_PmpPmaFault; try eassumption; eapply Htranslate; eassumption.
      - eapply LoadChunk_RamOk; try eassumption; eapply Htranslate; eassumption.
      - eapply LoadChunk_IoOk; try eassumption; eapply Htranslate; eassumption.
      - eapply LoadChunk_BusFault; try eassumption; eapply Htranslate; eassumption. }
    induction 1.
    - constructor.
    - eapply LoadChunks_Fault; eauto.
    - eapply LoadChunks_Step; eauto.
  Qed.

  Lemma store_chunks_change_policy sbuf tlb chunks bytes txns result :
    store_chunks_using from cfg cs priv sbuf tlb chunks bytes txns result ->
    store_chunks_using to cfg cs priv sbuf tlb chunks bytes txns result.
  Proof.
    assert (Hchunk : forall sb t va w bs trace r,
      store_chunk_using from cfg cs priv sb t va w bs trace r ->
      store_chunk_using to cfg cs priv sb t va w bs trace r).
    { intros sb t va w bs trace r Hr. destruct Hr.
      - eapply StoreChunk_TransFault; try eassumption; eapply Htranslate; eassumption.
      - eapply StoreChunk_PmpPmaFault; try eassumption; eapply Htranslate; eassumption.
      - eapply StoreChunk_RamOk; try eassumption; eapply Htranslate; eassumption.
      - eapply StoreChunk_IoOk; try eassumption; eapply Htranslate; eassumption.
      - eapply StoreChunk_IoBusFault; try eassumption; eapply Htranslate; eassumption. }
    induction 1.
    - constructor.
    - eapply StoreChunks_Fault; eauto.
    - eapply StoreChunks_Step; eauto.
  Qed.
  Lemma load_scalar_change_policy sbuf tlb va w txns result :
    load_scalar_using from cfg cs priv sbuf tlb va w txns result ->
    load_scalar_using to cfg cs priv sbuf tlb va w txns result.
  Proof.
    unfold load_scalar_using.
    destruct (cfg_sail_scalar_access cfg && negb (is_aligned va w))%bool.
    - induction 1.
      + constructor.
      + eapply ScalarReadRangesTranslationFault; eauto.
      + eapply ScalarReadRangesPmaFault; eauto.
      + eapply ScalarReadRangesAccessFault; eauto.
      + eapply ScalarReadRangesNext; eauto.
    - apply load_chunks_change_policy.
  Qed.

  Lemma store_scalar_change_policy sbuf tlb va w bytes txns result :
    store_scalar_using from cfg cs priv sbuf tlb va w bytes txns result ->
    store_scalar_using to cfg cs priv sbuf tlb va w bytes txns result.
  Proof.
    unfold store_scalar_using.
    destruct (cfg_sail_scalar_access cfg && negb (is_aligned va w))%bool.
    - induction 1.
      + constructor.
      + eapply ScalarWriteRangesTranslationFault; eauto.
      + eapply ScalarWriteRangesPmaFault; eauto.
      + eapply ScalarWriteRangesPmpFault; eauto.
      + eapply ScalarWriteRangesBusFault; eauto.
      + eapply ScalarWriteRangesNext; eauto.
    - apply store_chunks_change_policy.
  Qed.
End AccessPolicy.

Lemma fetch_instr_change_policy from to cfg h txns result :
  translators_imply_at from to cfg (hart_csr h) (hart_priv h) ->
  fetch_instr_using from cfg h txns result ->
  fetch_instr_using to cfg h txns result.
Proof.
  intros Htranslate Hfetch. destruct Hfetch.
  - apply Fetch_Misaligned. assumption.
  - eapply Fetch_LoFault; eauto using fetch_half_change_policy.
  - eapply Fetch_Compressed; eauto using fetch_half_change_policy.
  - eapply Fetch_HiFault; eauto using fetch_half_change_policy.
  - eapply Fetch_32Ok; eauto using fetch_half_change_policy.
Qed.

Lemma hart_bare_translation_same_result from to cfg cs priv :
  (forall tlb access va txns result,
    from cfg cs tlb priv access va txns result -> txns = nil /\ result = TransOk va tlb) ->
  (forall tlb access va, to cfg cs tlb priv access va nil (TransOk va tlb)) ->
  translators_imply_at from to cfg cs priv.
Proof.
  intros Hfrom Hto tlb access va txns result Hrun.
  destruct (Hfrom tlb access va txns result Hrun) as [-> ->]. apply Hto.
Qed.

Definition hart_bare_all_accesses (h : HartState) : Prop :=
  forall access,
    translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) access) = false.

Lemma bare_relaxed_to_direct cfg h :
  hart_bare_all_accesses h ->
  translators_imply_at translate_addr translate_addr_direct cfg (hart_csr h) (hart_priv h).
Proof.
  intro Hbare. apply hart_bare_translation_same_result.
  - intros tlb access va ts result Ht.
    pose proof (Hbare access) as Hactive.
    inversion Ht; subst; try solve [unfold eff in *; congruence];
      try solve [split; reflexivity].
  - intros. apply TransDirect_Bare, Hbare.
Qed.

Lemma bare_direct_to_relaxed cfg h :
  hart_bare_all_accesses h ->
  translators_imply_at translate_addr_direct translate_addr cfg (hart_csr h) (hart_priv h).
Proof.
  intro Hbare. apply hart_bare_translation_same_result.
  - intros tlb access va ts result Ht.
    pose proof (Hbare access) as Hactive.
    inversion Ht; subst; try solve [unfold eff in *; congruence];
      try solve [split; reflexivity].
  - intros. apply Trans_Bare, Hbare.
Qed.

Lemma hart_step_change_translation `{FloatOps} from to E emit cfg irqs mtime h event h' :
  hart_step_using from E emit cfg irqs mtime h event h' ->
  translators_imply_at from to cfg (hart_csr h) (hart_priv h) ->
  hart_step_using to E emit cfg irqs mtime h event h'.
Proof.
  intro Hstep. destruct Hstep; intro Htranslate.
  - eapply (@StepUsing_SbufDrain _ to E emit); try eassumption.
  - eapply (@StepUsing_TlbEvict _ to E emit); try eassumption.
  - eapply (@StepUsing_ICacheEvict _ to E emit); try eassumption.
  - eapply (@StepUsing_Interrupt _ to E emit); try eassumption.
  - eapply (@StepUsing_WfiWait _ to E emit); try eassumption.
  - eapply (@StepUsing_FetchFault _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_IllegalInstr _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_UpperImm _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_Jump _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_Branch _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_IntALU _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_Load _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
    eapply load_scalar_change_policy; eassumption.
  - eapply (@StepUsing_LoadFault _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
    eapply load_scalar_change_policy; eassumption.
  - eapply (@StepUsing_Store _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
    eapply store_scalar_change_policy; eassumption.
  - eapply (@StepUsing_StoreFault _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
    eapply store_scalar_change_policy; eassumption.
  - eapply (@StepUsing_LR _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
    eapply Htranslate; eassumption.
  - eapply (@StepUsing_SC_Success _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
    eapply Htranslate; eassumption.
  - eapply (@StepUsing_SC_Fail _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
    eapply Htranslate; eassumption.
  - eapply (@StepUsing_AMO _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
    eapply Htranslate; eassumption.
  - eapply (@StepUsing_AtomicMisaligned _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_AtomicTransOrProtFault _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
    match goal with Hfault : (_ /\ _) \/ (exists _, _ /\ _) |- _ =>
      destruct Hfault as [[Hrun Htlb] | (pa & Hrun & Hprot & Hexc)]
    end.
    + left. split; [eapply Htranslate; eassumption | assumption].
    + right. exists pa. split; [eapply Htranslate; eassumption | auto].
  - eapply (@StepUsing_AtomicBusFault _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
    eapply Htranslate; eassumption.
  - eapply (@StepUsing_FP_Disabled _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_FP_Load _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
    eapply load_scalar_change_policy; eassumption.
  - eapply (@StepUsing_FP_LoadFault _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
    eapply load_scalar_change_policy; eassumption.
  - eapply (@StepUsing_FP_Store _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
    eapply store_scalar_change_policy; eassumption.
  - eapply (@StepUsing_FP_StoreFault _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
    eapply store_scalar_change_policy; eassumption.
  - eapply (@StepUsing_FP_WriteFreg _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_FP_WriteXreg _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_FP_IllegalRM _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_CSR _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_CSRFault _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_ECall _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_EBreak _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_MRET _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_SRET _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_XRetFault _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_WFI _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_WFIFault _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_Fence _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_FenceI _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_SFenceVMA _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
  - eapply (@StepUsing_SFenceVMAFault _ to E emit); try eassumption.
    all: try solve [eapply fetch_instr_change_policy; eassumption].
Qed.

Lemma hart_labeled_macro_change_translation `{FloatOps} {B} from to cfg irqs mtime
    (bus : BusSlaveRel B) h b observation h' b' :
  hart_labeled_macro_step from cfg irqs mtime bus h b observation h' b' ->
  translators_imply_at from to cfg (hart_csr h) (hart_priv h) ->
  hart_labeled_macro_step to cfg irqs mtime bus h b observation h' b'.
Proof.
  destruct 1 as [h b outcome event h1 b1 b2 Hnil Hboundary Htxns Hdrain].
  intro Htranslate. econstructor; [exact Hnil | | exact Htxns | exact Hdrain].
  destruct Hboundary.
  - apply LabeledBoundaryBus. eapply hart_step_change_translation; eassumption.
  - eapply LabeledBoundaryInterrupt; eassumption.
  - now apply LabeledBoundaryWait.
Qed.

Theorem hart_bare_direct_macro_agrees_with_relaxed `{FloatOps} {B} cfg irqs mtime
    (bus : BusSlaveRel B) h b observation h' b' :
  hart_bare_all_accesses h ->
  (hart_direct_macro_observed cfg irqs mtime bus h b observation h' b' <->
   hart_relaxed_macro_observed cfg irqs mtime bus h b observation h' b').
Proof.
  intro Hbare. split; intro Hmacro.
  - eapply hart_labeled_macro_change_translation; [exact Hmacro | now apply bare_direct_to_relaxed].
  - eapply hart_labeled_macro_change_translation; [exact Hmacro | now apply bare_relaxed_to_direct].
Qed.
