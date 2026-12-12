(** Bus-response safety for the source trap constructors, using only the
    observed trap cause.  No canonical fetch or router premise is used. *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart CSR Decode FloatOps Ast Sv39.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace
  ScalarAccessSourceFetchSuccessTrace.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_source_bus_success_no_fault txns :
  Forall scalar_ram_load_store_success txns ->
  Forall (fun txn => snd txn <> BusFault) txns.
Proof.
  eapply Forall_impl.
  intros txn [_ [value Hresponse]]. rewrite Hresponse. discriminate.
Qed.

Local Lemma scalar_source_ptw_fault_kind cfg cs eff acc va lvl ppn walk leaf err :
  sv39_ptw cfg cs eff acc va lvl ppn walk leaf err ->
  forall exc, err = Some exc ->
    exc = page_fault_exc acc \/ exc = access_fault_exc acc.
Proof.
  induction 1; intros exc Heq; try discriminate;
    first [solve [inversion Heq; subst; auto] | now apply IHsv39_ptw].
Qed.

Local Lemma scalar_source_direct_fault_kind cfg cs tlb priv acc va walk exc :
  translate_addr_direct cfg cs tlb priv acc va walk (TransFault exc) ->
  exc = page_fault_exc acc \/ exc = access_fault_exc acc.
Proof.
  inversion 1; subst; try solve [now left].
  eapply scalar_source_ptw_fault_kind; [eassumption|reflexivity].
Qed.

Local Definition software_cause (cause : Z) :=
  cause = 3 \/ cause = 8 \/ cause = 9 \/ cause = 11.

Local Lemma scalar_source_translation_fault_not_software cfg cs tlb priv acc va walk exc :
  translate_addr_direct cfg cs tlb priv acc va walk (TransFault exc) ->
  ~ software_cause (exception_code exc).
Proof.
  intro Htrans. apply scalar_source_direct_fault_kind in Htrans.
  destruct Htrans as [-> | ->]; destruct acc; unfold software_cause; cbn;
    intuition discriminate.
Qed.

Local Ltac solve_non_software_fault :=
  first [eapply scalar_source_translation_fault_not_software; eassumption |
    unfold software_cause in *; cbn [exception_code access_fault_exc page_fault_exc] in *; intuition discriminate].

Local Lemma scalar_source_half_fault_not_software cfg cs tlb ic priv va txns exc fault tlb' :
  fetch_half_using translate_addr_direct cfg cs tlb ic priv va txns
    (HalfFault exc fault tlb') -> ~ software_cause (exception_code exc).
Proof.
  inversion 1; subst; cbv zeta in *; solve_non_software_fault.
Qed.

Local Lemma scalar_source_fetch_fault_not_software cfg h txns exc fault tlb :
  fetch_instr_direct cfg h txns
    (FetchFault exc fault tlb) -> ~ software_cause (exception_code exc).
Proof.
  inversion 1; subst; cbv zeta in *; first [eapply scalar_source_half_fault_not_software; eassumption | solve_non_software_fault].
Qed.

Local Lemma scalar_source_load_chunk_fault_not_software cfg cs priv sbuf tlb va w txns exc va' tlb' :
  load_chunk_using translate_addr_direct cfg cs priv sbuf tlb va w txns
    (LoadFault exc va' tlb') -> ~ software_cause (exception_code exc).
Proof.
  inversion 1; subst; cbv zeta in *; solve_non_software_fault.
Qed.

Local Lemma scalar_source_store_chunk_fault_not_software cfg cs priv sbuf tlb va w bytes txns exc va' sbuf' tlb' :
  store_chunk_using translate_addr_direct cfg cs priv sbuf tlb va w bytes txns
    (StoreFault exc va' sbuf' tlb') -> ~ software_cause (exception_code exc).
Proof.
  inversion 1; subst; cbv zeta in *; solve_non_software_fault.
Qed.

Local Lemma scalar_source_load_chunks_fault_not_software cfg cs priv sbuf tlb ranges txns result :
  load_chunks_using translate_addr_direct cfg cs priv sbuf tlb ranges txns result ->
  forall exc va tlb', result = LoadFault exc va tlb' ->
    ~ software_cause (exception_code exc).
Proof.
  intro H. induction H; intros err fault_va tlb_final Hresult; try discriminate.
  all: try solve [inversion Hresult; subst; cbv zeta in *; eapply scalar_source_load_chunk_fault_not_software; eassumption].
  all: match goal with IH : forall _ _ _, _ = LoadFault _ _ _ -> _ |- _ =>
    cbv zeta in Hresult; destruct res2; try discriminate; inversion Hresult; subst; eapply IH; reflexivity
  end.
Qed.

Local Lemma scalar_source_read_ranges_fault_not_software cfg cs priv sbuf tlb ranges txns result :
  scalar_read_ranges translate_addr_direct cfg cs priv sbuf tlb ranges txns result ->
  forall exc va tlb', result = LoadFault exc va tlb' ->
    ~ software_cause (exception_code exc).
Proof.
  intro H. induction H; intros err fault_va tlb_final Hresult; try discriminate.
  all: try solve [inversion Hresult; subst; cbv zeta in *; solve_non_software_fault].
  all: match goal with IH : forall _ _ _, _ = LoadFault _ _ _ -> _ |- _ =>
    destruct result; try discriminate; inversion Hresult; subst; eapply IH; reflexivity
  end.
Qed.

Local Lemma scalar_source_store_chunks_fault_not_software cfg cs priv sbuf tlb ranges bytes txns result :
  store_chunks_using translate_addr_direct cfg cs priv sbuf tlb ranges bytes txns result ->
  forall exc va sbuf' tlb', result = StoreFault exc va sbuf' tlb' ->
    ~ software_cause (exception_code exc).
Proof.
  intro H. induction H; intros err fault_va sbuf_final tlb_final Hresult; try discriminate.
  all: try solve [inversion Hresult; subst; cbv zeta in *; eapply scalar_source_store_chunk_fault_not_software; eassumption].
  all: match goal with IH : forall _ _ _ _, _ = StoreFault _ _ _ _ -> _ |- _ =>
    eapply IH; exact Hresult
  end.
Qed.

Local Lemma scalar_source_write_ranges_fault_not_software cfg cs priv sbuf tlb ranges bytes txns result :
  scalar_write_ranges translate_addr_direct cfg cs priv sbuf tlb ranges bytes txns result ->
  forall exc va sbuf' tlb', result = StoreFault exc va sbuf' tlb' ->
    ~ software_cause (exception_code exc).
Proof.
  intro H. induction H; intros err fault_va sbuf_final tlb_final Hresult; try discriminate.
  all: try solve [inversion Hresult; subst; cbv zeta in *; solve_non_software_fault].
  all: match goal with IH : forall _ _ _ _, _ = StoreFault _ _ _ _ -> _ |- _ =>
    eapply IH; exact Hresult
  end.
Qed.

Local Lemma scalar_source_load_fault_not_software cfg cs priv sbuf tlb va w txns exc fva tlb' :
  load_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w txns
    (LoadFault exc fva tlb') -> ~ software_cause (exception_code exc).
Proof.
  unfold load_scalar_using.
  destruct (cfg_sail_scalar_access cfg && negb (is_aligned va w))%bool; intro H.
  - eapply scalar_source_read_ranges_fault_not_software; [exact H|reflexivity].
  - eapply scalar_source_load_chunks_fault_not_software; [exact H|reflexivity].
Qed.

Local Lemma scalar_source_store_fault_not_software cfg cs priv sbuf tlb va w bytes txns exc fva sbuf' tlb' :
  store_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w bytes txns
    (StoreFault exc fva sbuf' tlb') -> ~ software_cause (exception_code exc).
Proof.
  unfold store_scalar_using.
  destruct (cfg_sail_scalar_access cfg && negb (is_aligned va w))%bool; intro H.
  - eapply scalar_source_write_ranges_fault_not_software; [exact H|reflexivity].
  - eapply scalar_source_store_chunks_fault_not_software; [exact H|reflexivity].
Qed.

Theorem scalar_source_software_trap_bus_trace_no_fault `{FloatOps}
    cfg irqs mtime h h' txns cause value :
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HTrap false cause value, HBus txns) h' ->
  (cause = 3 \/ cause = 8 \/ cause = 9 \/ cause = 11) ->
  Forall (fun txn => snd txn <> BusFault) txns.
Proof.
  intros Hstep Hcause.
  change (software_cause cause) in Hcause.
  inversion Hstep; subst; cbv beta zeta in *; try discriminate.
  all: try solve [exfalso; solve_non_software_fault].
  all: try solve [exfalso; eapply scalar_source_fetch_fault_not_software; eassumption].
  all: try solve [exfalso; eapply scalar_source_load_fault_not_software; eassumption].
  all: try solve [exfalso; eapply scalar_source_store_fault_not_software; eassumption].
  all: try solve [
    eapply scalar_source_bus_success_no_fault;
    eapply scalar_source_successful_fetch_trace; eassumption].
  all: try match goal with
    | H : (exists _, exists _, exists _, _ /\ _ = ExcLoadAccessFault) \/ _ |- _ =>
        destruct H as [ (? & ? & ? & _ & ->) |
          [(? & ? & ? & ? & _ & ->) | (? & ? & ? & ? & ? & _ & ->)]];
          exfalso; solve_non_software_fault
    | H : (translate_addr_direct _ _ _ _ _ _ _ (TransFault _) /\ _) \/ _ |- _ =>
        destruct H as [(Htrans & _) | (pa & Htrans & _ & ->)];
          exfalso;
          [eapply scalar_source_translation_fault_not_software; eassumption |
            match goal with Hc : software_cause (exception_code (access_fault_exc ?acc)) |- _ =>
              destruct acc; unfold software_cause in Hc; cbn in Hc; intuition discriminate
            end]
    end.
  all: match goal with
    | Hc : software_cause (exception_code (access_fault_exc ?acc)) |- _ =>
        destruct acc; unfold software_cause in Hc; cbn in Hc; intuition discriminate
    end.
Qed.
