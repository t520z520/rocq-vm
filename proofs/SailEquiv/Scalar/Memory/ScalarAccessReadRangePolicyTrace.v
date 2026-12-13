(** * Access checks and read-only traces of scalar physical reads *)
From Stdlib Require Import List.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Hart.

Lemma scalar_read_chunks_success_first_denied_none sbuf checks reads bytes :
  scalar_read_chunks sbuf checks reads (inl bytes) ->
  scalar_first_denied checks = None.
Proof.
  intro Hchunks.
  remember (inl bytes) as result eqn:Hresult in Hchunks.
  revert bytes Hresult.
  induction Hchunks as [| pa w rest | pa w rest | pa w rest value txns result Hnext IH];
    intros expected Hresult; try discriminate.
  - reflexivity.
  - destruct result as [tail|fault]; cbn in Hresult; [|discriminate].
    cbn [scalar_first_denied]. exact (IH tail eq_refl).
Qed.

Lemma scalar_read_chunks_trace_read_only sbuf checks reads result :
  scalar_read_chunks sbuf checks reads result ->
  Forall (fun txn : BusTxn => bus_req_write_range (fst txn) = None) reads.
Proof.
  intro Hchunks. induction Hchunks.
  - constructor.
  - constructor.
  - constructor; [reflexivity | constructor].
  - constructor; [reflexivity | assumption].
Qed.
