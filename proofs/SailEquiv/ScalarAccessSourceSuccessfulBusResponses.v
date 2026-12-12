(** * Successful source scalar accesses contain no failed bus responses *)
From Stdlib Require Import List ZArith Bool Program.Equality.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace
  ScalarAccessReadRangeSuccessTrace.

Import ListNotations.
Open Scope Z_scope.

(** Successful scalar chunk results exclude the bus-fault constructor. *)
Lemma scalar_source_load_chunk_success_trace cfg cs priv sbuf tlb va w txns bytes tlb' :
  load_chunk_using translate_addr_direct cfg cs priv sbuf tlb va w txns
    (LoadOk bytes tlb') ->
  Forall scalar_ram_load_store_success txns.
Proof.
  intro Hload. inversion Hload; subst; try discriminate.
  - apply Forall_app. split.
    + eapply scalar_direct_success_translation_load_store_trace; eassumption.
    + constructor.
      * split; [exact I|]. eexists. reflexivity.
      * constructor.
  - apply Forall_app. split.
    + eapply scalar_direct_success_translation_load_store_trace; eassumption.
    + constructor.
      * split; [exact I|]. eexists. reflexivity.
      * constructor.
Qed.

Lemma scalar_source_load_chunks_success_trace cfg cs priv sbuf tlb chunks txns bytes tlb' :
  load_chunks_using translate_addr_direct cfg cs priv sbuf tlb chunks txns
    (LoadOk bytes tlb') ->
  Forall scalar_ram_load_store_success txns.
Proof.
  intro Hload.
  remember (LoadOk bytes tlb') as result eqn:Hresult in Hload.
  revert bytes tlb' Hresult.
  induction Hload as
    [tlb0
    | tlb0 va w rest txns exc fva tlb1 Hchunk
    | tlb0 va w rest txns1 txns2 bytes1 tlb1 result Hchunk Hrest IH];
    intros expected final_tlb Hresult; try discriminate.
  - constructor.
  - inversion Hresult; subst.
    destruct result as [bytes2 tlb2|exc fault tlb2]; cbn in Hresult; try discriminate.
    inversion Hresult; subst.
    apply Forall_app. split.
    + eapply scalar_source_load_chunk_success_trace; eassumption.
    + eapply IH. reflexivity.
Qed.

Lemma scalar_source_store_chunk_success_trace cfg cs priv sbuf tlb va w bytes txns sbuf' tlb' :
  store_chunk_using translate_addr_direct cfg cs priv sbuf tlb va w bytes txns
    (StoreOk sbuf' tlb') ->
  Forall scalar_ram_load_store_success txns.
Proof.
  intro Hstore. inversion Hstore; subst; try discriminate.
  - eapply scalar_direct_success_translation_load_store_trace; eassumption.
  - apply Forall_app. split.
    + eapply scalar_direct_success_translation_load_store_trace; eassumption.
    + constructor.
      * split; [exact I|]. eexists. reflexivity.
      * constructor.
Qed.

Lemma scalar_source_store_chunks_success_trace cfg cs priv sbuf tlb chunks bytes txns sbuf' tlb' :
  store_chunks_using translate_addr_direct cfg cs priv sbuf tlb chunks bytes txns
    (StoreOk sbuf' tlb') ->
  Forall scalar_ram_load_store_success txns.
Proof.
  intro Hstore.
  remember (StoreOk sbuf' tlb') as result eqn:Hresult in Hstore.
  revert sbuf' tlb' Hresult.
  induction Hstore as
    [sbuf0 tlb0 bytes0
    | sbuf0 tlb0 va w rest bytes0 txns exc fva sbuf1 tlb1 Hchunk
    | sbuf0 tlb0 va w rest bytes0 txns1 txns2 sbuf1 tlb1 result Hchunk Hrest IH];
    intros final_sbuf final_tlb Hresult; try discriminate.
  - constructor.
  - inversion Hresult; subst.
    apply Forall_app. split.
    + eapply scalar_source_store_chunk_success_trace; eassumption.
    + eapply IHIH. reflexivity.
Qed.

Lemma scalar_source_write_io_chunks_success_trace checks bytes writes :
  forall fault,
    scalar_write_io_chunks checks bytes writes fault ->
    fault = None -> Forall scalar_ram_load_store_success writes.
Proof.
  intros fault Hchunks. induction Hchunks; intro Hnone.
  - constructor.
  - discriminate.
  - constructor.
    + split; [exact I|]. eexists. reflexivity.
    + eapply IHHchunks. exact Hnone.
Qed.

Lemma scalar_source_write_range_success_trace attrs checks sbuf pa len bytes writes sbuf' :
  scalar_write_range attrs checks sbuf pa len bytes writes (None, sbuf') ->
  Forall scalar_ram_load_store_success writes.
Proof.
  unfold scalar_write_range.
  destruct (pma_mem_type attrs) eqn:Hmem; intro Hwrite.
  - destruct Hwrite as [Hwrites _]. subst writes. constructor.
  - destruct Hwrite as [fault [io [Hio [Hwrites Hresult]]]].
    inversion Hresult; subst fault sbuf'.
    rewrite Hwrites. apply Forall_app. split.
    + apply scalar_drain_trace_succeeds.
    + eapply scalar_source_write_io_chunks_success_trace; eauto.
Qed.

Lemma scalar_source_write_ranges_success_trace_aux cfg cs priv sbuf tlb ranges bytes trace result :
  scalar_write_ranges translate_addr_direct cfg cs priv sbuf tlb ranges bytes trace result ->
  forall buffer final_tlb, result = StoreOk buffer final_tlb ->
  Forall scalar_ram_load_store_success trace.
Proof.
  intro Hwrite. induction Hwrite; intros expected final Hresult; try discriminate.
  - constructor.
  -
    cbn [scalar_commit_fragment] in *.
    apply Forall_app. split.
    + eapply scalar_direct_success_translation_load_store_trace; eauto.
    + apply Forall_app. split.
      * eapply scalar_source_write_range_success_trace; eauto.
      * apply Forall_app. split.
        -- destruct rest; cbn [scalar_commit_fragment].
           ++ constructor.
           ++ apply scalar_drain_trace_succeeds.
        -- match goal with
           | IH : forall _ _, _ = StoreOk _ _ -> Forall _ _ |- _ =>
               eapply IH; exact Hresult
           end.
Qed.

Lemma scalar_source_write_ranges_success_trace cfg cs priv sbuf tlb ranges bytes trace buffer final_tlb :
  scalar_write_ranges translate_addr_direct cfg cs priv sbuf tlb ranges bytes trace
    (StoreOk buffer final_tlb) ->
  Forall scalar_ram_load_store_success trace.
Proof.
  intro Hwrite. eapply scalar_source_write_ranges_success_trace_aux; [exact Hwrite|reflexivity].
Qed.

(** Successful load_scalar_using dispatches either to the page-fragment model
    for configured misaligned accesses or to ordinary access chunks. *)
Theorem scalar_source_load_scalar_success_trace cfg cs priv sbuf tlb va w txns bytes tlb' :
  load_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w txns
    (LoadOk bytes tlb') ->
  Forall scalar_ram_load_store_success txns.
Proof.
  unfold load_scalar_using.
  destruct (cfg_sail_scalar_access cfg && negb (is_aligned va w)) eqn:Hdispatch;
    intro Hload.
  - eapply scalar_direct_read_ranges_success_trace. exact Hload.
  - eapply scalar_source_load_chunks_success_trace. exact Hload.
Qed.

(** Successful store_scalar_using dispatches either to page-fragment writes
    or to ordinary access chunks, with all emitted bus responses successful. *)
Theorem scalar_source_store_scalar_success_trace cfg cs priv sbuf tlb va w bytes txns sbuf' tlb' :
  store_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w bytes txns
    (StoreOk sbuf' tlb') ->
  Forall scalar_ram_load_store_success txns.
Proof.
  unfold store_scalar_using.
  destruct (cfg_sail_scalar_access cfg && negb (is_aligned va w)) eqn:Hdispatch;
    intro Hstore.
  - eapply scalar_source_write_ranges_success_trace. exact Hstore.
  - eapply scalar_source_store_chunks_success_trace. exact Hstore.
Qed.
