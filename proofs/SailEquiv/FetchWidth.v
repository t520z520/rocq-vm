From Stdlib Require Import List.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Sv39 Hart FloatOps.

Import ListNotations.

Definition halfword_fetch (t : BusTxn) : Prop :=
  match fst t with
  | BusLoad _ w RFetch => w = W2
  | _ => True
  end.

Local Hint Constructors Forall : core.
Local Hint Extern 0 (halfword_fetch _) =>
  solve [cbn [halfword_fetch fst]; constructor] : core.

Local Lemma halfword_fetch_app xs ys :
  Forall halfword_fetch xs -> Forall halfword_fetch ys ->
  Forall halfword_fetch (xs ++ ys).
Proof. intros; apply Forall_app; auto. Qed.
Local Hint Resolve halfword_fetch_app : core.

Lemma ptw_halfword_fetch cfg cs priv acc va lvl ppn ts res err :
  sv39_ptw cfg cs priv acc va lvl ppn ts res err -> Forall halfword_fetch ts.
Proof. induction 1; cbn; eauto. Qed.
Local Hint Resolve ptw_halfword_fetch : core.

Lemma translate_halfword_fetch cfg cs tlb priv acc va ts res :
  translate_addr cfg cs tlb priv acc va ts res -> Forall halfword_fetch ts.
Proof. destruct 1; eauto. Qed.
Local Hint Resolve translate_halfword_fetch : core.

Lemma fetch_half_halfword_fetch cfg cs tlb ic priv va ts res :
  fetch_half cfg cs tlb ic priv va ts res -> Forall halfword_fetch ts.
Proof. destruct 1; cbn; eauto. Qed.
Local Hint Resolve fetch_half_halfword_fetch : core.

Lemma fetch_instr_halfword_fetch cfg h ts res :
  fetch_instr cfg h ts res -> Forall halfword_fetch ts.
Proof. destruct 1; eauto. Qed.
Local Hint Resolve fetch_instr_halfword_fetch : core.

Lemma load_chunk_halfword_fetch cfg cs priv sbuf tlb va w ts res :
  load_chunk cfg cs priv sbuf tlb va w ts res -> Forall halfword_fetch ts.
Proof. destruct 1; cbn; eauto. Qed.
Local Hint Resolve load_chunk_halfword_fetch : core.

Lemma load_chunks_halfword_fetch cfg cs priv sbuf tlb chunks ts res :
  load_chunks cfg cs priv sbuf tlb chunks ts res -> Forall halfword_fetch ts.
Proof. induction 1; eauto. Qed.
Local Hint Resolve load_chunks_halfword_fetch : core.

Lemma store_chunk_halfword_fetch cfg cs priv sbuf tlb va w bs ts res :
  store_chunk cfg cs priv sbuf tlb va w bs ts res -> Forall halfword_fetch ts.
Proof. destruct 1; cbn; eauto. Qed.
Local Hint Resolve store_chunk_halfword_fetch : core.

Lemma store_chunks_halfword_fetch cfg cs priv sbuf tlb chunks bs ts res :
  store_chunks cfg cs priv sbuf tlb chunks bs ts res -> Forall halfword_fetch ts.
Proof. induction 1; eauto. Qed.
Local Hint Resolve store_chunks_halfword_fetch : core.

Theorem hart_step_halfword_fetch `{FloatOps} cfg irqs mtime h ev h' :
  hart_step cfg irqs mtime h ev h' ->
  match ev with HInternal => True | HBus ts => Forall halfword_fetch ts end.
Proof.
  destruct 1; cbn; eauto 8.
  (* Atomic access fault: translation failed, or it succeeded and protection
     failed. Both branches expose only the translation trace. *)
  match goal with
  | H : translate_addr _ _ _ _ _ _ _ (TransFault _) \/ _ |- _ =>
      destruct H as [Htrans | (? & ? & Htrans & _)]; eauto
  end.
Qed.

Corollary no_hart_step_four_byte_fetch `{FloatOps}
    cfg irqs mtime h ts h' pa resp :
  In (BusLoad pa W4 RFetch, resp) ts ->
  ~ hart_step cfg irqs mtime h (HBus ts) h'.
Proof.
  intros Hin Hstep.
  pose proof (hart_step_halfword_fetch _ _ _ _ _ _ Hstep) as Hall.
  change (Forall halfword_fetch ts) in Hall.
  rewrite Forall_forall in Hall.
  specialize (Hall _ Hin). discriminate Hall.
Qed.
