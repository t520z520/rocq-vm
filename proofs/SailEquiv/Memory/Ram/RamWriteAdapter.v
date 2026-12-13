From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun StoreBuffer RamDrain.

Import ListNotations.

Definition SailOutcome := SI.outcome (fun _ => ST.exception).
Definition SailEvent := SI.iEvent (fun _ => ST.exception).
Definition RamWrite := (paddr * AccessWidth * word64)%type.

Definition bus_width (n : N) : option AccessWidth :=
  match n with
  | 1%N => Some W1 | 2%N => Some W2 | 4%N => Some W4 | 8%N => Some W8
  | _ => None
  end.

Definition is_plain_write (mr : SI.MemReq.t) : bool :=
  match SI.MemReq.access_kind mr with
  | ST.AK_Write (ST.Write_plain, ST.Store ST.Data) => N.eqb (SI.MemReq.num_tag mr) 0
  | _ => false
  end.

Definition ram_address (mr : SI.MemReq.t) : paddr :=
  Z_to_bv 64 (bv_unsigned (SI.MemReq.address mr)).

Definition plain_ram_access base size (mr : SI.MemReq.t) : option (paddr * AccessWidth) :=
  match bus_width (SI.MemReq.size mr) with
  | Some w =>
      let pa := ram_address mr in
      if (is_plain_write mr && range_contains base size pa w)%bool then Some (pa, w) else None
  | None => None
  end.

Definition plain_ram_write base size {T} (oc : SailOutcome T) : option RamWrite :=
  match oc with
  | SI.MemWrite mr value _ =>
      option_map (fun '(pa, w) => (pa, w, Z_to_bv 64 (bv_unsigned value)))
        (plain_ram_access base size mr)
  | _ => None
  end.

Definition apply_ram_write (ram : RamState) (write : RamWrite) :=
  let '(pa, w, value) := write in mem_write_bytes ram pa (word_to_le_bytes w value).

(* No fabricated success for tags, device accesses, AMOs, LR/SC or faults.
   The caller supplies the non-write handler, e.g. the RAM fetch fixture. *)
Definition with_plain_ram_writes base size
    (fallback : effect_handler_on (ST.regstate * RamState)) :
    effect_handler_on (ST.regstate * RamState) :=
  fun T oc =>
    match oc in SI.outcome _ A return _ -> option (A * (ST.regstate * RamState)) with
    | SI.MemWrite mr value tags => fun '(s, ram) =>
        option_map (fun wr => (inl None, (s, apply_ram_write ram wr)))
          (plain_ram_write base size (SI.MemWrite mr value tags))
    | SI.MemAddressAnnounce mr => fun sr =>
        option_map (fun _ => (tt, sr)) (plain_ram_access base size mr)
    | eff => fallback _ eff
    end.

Definition event_ram_writes base size (ev : SailEvent) : list RamWrite :=
  match ev with
  | SI.IEvent oc _ =>
      match plain_ram_write base size oc with Some w => [w] | None => [] end
  end.

Definition ram_writes base size := flat_map (event_ram_writes base size).

Lemma plain_ram_write_in_range base size T (oc : SailOutcome T) pa w value :
  plain_ram_write base size oc = Some (pa, w, value) ->
  range_contains base size pa w = true.
Proof.
  destruct oc; cbn [plain_ram_write]; intro Hw; try discriminate Hw.
  unfold plain_ram_access in Hw.
  destruct (bus_width (SI.MemReq.size mr)) as [width|]; [|discriminate Hw].
  destruct (is_plain_write mr && range_contains base size (ram_address mr) width)%bool
    eqn:Hr; [|discriminate Hw].
  apply Bool.andb_true_iff in Hr as [_ Hr].
  inversion Hw; subst; exact Hr.
Qed.

Definition write_txn (wr : RamWrite) : BusTxn :=
  let '(pa, w, value) := wr in (BusStore pa w value, BusOk (Z_to_bv 64 0)).

Definition write_drain_txns (wr : RamWrite) : list BusTxn :=
  let '(pa, w, value) := wr in
  map drain_txn (sbuf_enqueue_bytes_aux pa (word_to_le_bytes w value)).

Local Lemma projected_writes_in_range base size tr :
  Forall (fun '(pa, w, _) => range_contains base size pa w = true)
    (ram_writes base size tr).
Proof.
  induction tr as [|[T oc v] tr IH]; [constructor|].
  cbn [ram_writes flat_map event_ram_writes].
  destruct (plain_ram_write base size oc) as [[[pa w] data]|] eqn:Hw.
  - constructor; [eapply plain_ram_write_in_range; exact Hw | exact IH].
  - exact IH.
Qed.

Local Lemma ram_bus_app base size ts1 ts2 m0 m1 m2 :
  bus_txns_step (ram_bus_step base size) ts1 m0 m1 ->
  bus_txns_step (ram_bus_step base size) ts2 m1 m2 ->
  bus_txns_step (ram_bus_step base size) (ts1 ++ ts2) m0 m2.
Proof. induction 1; cbn; eauto using BusTxns_Cons. Qed.

Local Lemma realize_writes base size writes ram :
  (base + size < bv_modulus 64)%Z ->
  Forall (fun '(pa, w, _) => range_contains base size pa w = true) writes ->
  let final := fold_left apply_ram_write writes ram in
  bus_txns_step (ram_bus_step base size) (map write_txn writes) ram final /\
  bus_txns_step (ram_bus_step base size) (flat_map write_drain_txns writes) ram final.
Proof.
  intros Hlimit Hrange. revert ram.
  induction Hrange as [|[[pa w] data] writes Hrange _ IH]; intro ram.
  - split; constructor.
  - assert (Hbound : (bv_unsigned pa + width_bytes_Z w < bv_modulus 64)%Z).
    { cbn in Hrange. unfold range_contains in Hrange.
      apply bool_decide_eq_true_1 in Hrange. lia. }
    pose proof (ram_store_and_drains_same_memory base size pa w data ram Hrange Hbound)
      as [Hwide Hbytes].
    specialize (IH (apply_ram_write ram (pa, w, data))) as [IHwide IHbytes].
    split.
    + cbn [map write_txn fold_left]. econstructor; eassumption.
    + cbn [flat_map write_drain_txns fold_left]. eapply ram_bus_app; eassumption.
Qed.

Section Sound.
  Context (base size : Z) (fallback : effect_handler_on (ST.regstate * RamState)).
  Hypothesis fallback_read_only : forall T oc sr v sr',
    fallback T oc sr = Some (v, sr') -> snd sr' = snd sr.

  Local Lemma ram_effect T (oc : SailOutcome T) sr v sr' :
    with_plain_ram_writes base size fallback T oc sr = Some (v, sr') ->
    snd sr' = fold_left apply_ram_write
      (event_ram_writes base size (SI.IEvent oc v)) (snd sr).
  Proof.
    destruct sr as [s ram].
    destruct oc; cbn [with_plain_ram_writes event_ram_writes]; intro He;
      try solve [eapply fallback_read_only; exact He].
    - match type of He with
      | context [option_map _ ?o] => destruct o
      end; inversion He; reflexivity.
    - match type of He with
      | context [option_map _ ?o] => destruct o
      end; inversion He; reflexivity.
  Qed.

  Theorem sail_run_ram_writes {A} (m : ST.M A) sr v sr' tr :
    sail_run (with_plain_ram_writes base size fallback) m sr v sr' tr ->
    snd sr' = fold_left apply_ram_write (ram_writes base size tr) (snd sr).
  Proof.
    induction 1 as [|T oc k s0 answer s1 r s2 trace Hhandle Hrun IH].
    - reflexivity.
    - cbn [ram_writes flat_map]. rewrite fold_left_app, <- (ram_effect _ _ _ _ _ Hhandle).
      exact IH.
  Qed.

  (* This is a RAM write projection, not full bus-trace equality. In
     particular, dropped reads are handled by the read-only fallback. *)
  Theorem sail_ram_writes_refine_to_byte_drains {A} (m : ST.M A) sr v sr' tr :
    (base + size < bv_modulus 64)%Z ->
    sail_run (with_plain_ram_writes base size fallback) m sr v sr' tr ->
    bus_txns_step (ram_bus_step base size) (map write_txn (ram_writes base size tr))
      (snd sr) (snd sr') /\
    bus_txns_step (ram_bus_step base size) (flat_map write_drain_txns (ram_writes base size tr))
      (snd sr) (snd sr').
  Proof.
    intros Hlimit Hrun.
    rewrite (sail_run_ram_writes _ _ _ _ _ Hrun).
    now apply realize_writes, projected_writes_in_range.
  Qed.
End Sound.
