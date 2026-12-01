From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamChunks RamWriteAdapter.

Import ListNotations.

Definition plain_read_kind (mr : SI.MemReq.t) : option ReadKind :=
  match SI.MemReq.access_kind mr with
  | ST.AK_Read (ST.Read_plain, ST.Load ST.Data) => Some RData
  | ST.AK_Read (ST.Read_plain, ST.InstructionFetch tt) => Some RFetch
  | _ => None
  end.

Definition plain_ram_read_access base size (mr : SI.MemReq.t) :
    option (paddr * AccessWidth * ReadKind) :=
  match plain_read_kind mr, bus_width (SI.MemReq.size mr) with
  | Some k, Some w =>
      let pa := ram_address mr in
      if (N.eqb (SI.MemReq.num_tag mr) 0 && range_contains base size pa w)%bool
      then Some (pa, w, k)
      else None
  | _, _ => None
  end.

Definition with_plain_ram_reads base size
    (fallback : effect_handler_on (ST.regstate * RamState)) :
    effect_handler_on (ST.regstate * RamState) :=
  fun T oc =>
    match oc in SI.outcome _ A return _ -> option (A * (ST.regstate * RamState)) with
    | SI.MemRead mr => fun '(s, ram) =>
        option_map (fun '(pa, w, _) =>
          (inl (Z_to_bv _ (little_endian_to_bv 8 (mem_read_bytes ram pa (width_bytes w))),
            Z_to_bv _ 0), (s, ram))) (plain_ram_read_access base size mr)
    | eff => fallback _ eff
    end.

Definition event_ram_reads base size (ev : SailEvent) : list BusTxn :=
  match ev with
  | SI.IEvent (SI.MemRead mr) (inl (data, _)) =>
      match plain_ram_read_access base size mr with
      | Some (pa, w, k) => [(BusLoad pa w k, BusOk (Z_to_bv 64 (bv_unsigned data)))]
      | None => []
      end
  | _ => []
  end.

Definition ram_reads base size := flat_map (event_ram_reads base size).

Local Lemma bus_width_size n w :
  bus_width n = Some w -> n = N.of_nat (width_bytes w).
Proof.
  destruct n as [|n]; cbn [bus_width]; intro H; [discriminate H|].
  repeat match type of H with
  | context [match ?p with _ => _ end] => destruct p; cbn in H; try discriminate H
  end; inversion H; reflexivity.
Qed.

Local Lemma checked_read_request base size mr pa w k :
  plain_ram_read_access base size mr = Some (pa, w, k) ->
  SI.MemReq.size mr = N.of_nat (width_bytes w) /\
  range_contains base size pa w = true.
Proof.
  unfold plain_ram_read_access.
  destruct (plain_read_kind mr) as [kind|]; [|discriminate].
  destruct (bus_width (SI.MemReq.size mr)) as [width|] eqn:Hw; [|discriminate].
  destruct (N.eqb (SI.MemReq.num_tag mr) 0 && range_contains base size (ram_address mr) width)%bool
    eqn:Hr; [|discriminate].
  intros He. inversion He; subst.
  split; [now apply bus_width_size | now apply andb_true_iff in Hr as [_ Hr]].
Qed.

Local Lemma read_payload_fits w ram pa :
  (0 <= little_endian_to_bv 8 (mem_read_bytes ram pa (width_bytes w)) <
    bv_modulus (8 * N.of_nat (width_bytes w)))%Z.
Proof.
  pose proof (little_endian_to_bv_bound 8 (mem_read_bytes ram pa (width_bytes w))) as H.
  change (@length (bv 8) (mem_read_bytes ram pa (width_bytes w))) with
    (@length byte (mem_read_bytes ram pa (width_bytes w))) in H.
  rewrite length_mem_read_bytes in H.
  destruct w; exact H.
Qed.

Section Sound.
  Context (base size : Z) (fallback : effect_handler_on (ST.regstate * RamState)).
  Hypothesis fallback_read_only : forall T oc sr v sr',
    fallback T oc sr = Some (v, sr') -> snd sr' = snd sr.

  Local Lemma ram_read_frame T (oc : SailOutcome T) sr v sr' :
    with_plain_ram_reads base size fallback T oc sr = Some (v, sr') ->
    snd sr' = snd sr.
  Proof.
    destruct sr as [s ram].
    destruct oc; cbn [with_plain_ram_reads]; intro He;
      try solve [eapply fallback_read_only; exact He].
    destruct (plain_ram_read_access base size mr) as [[[pa w] k]|];
      inversion He; reflexivity.
  Qed.

  Local Lemma ram_read_effect T (oc : SailOutcome T) sr v sr' :
    with_plain_ram_reads base size fallback T oc sr = Some (v, sr') ->
    bus_txns_step (ram_bus_step base size) (event_ram_reads base size (SI.IEvent oc v))
      (snd sr) (snd sr').
  Proof.
    destruct sr as [s ram].
    destruct oc; cbn [with_plain_ram_reads event_ram_reads]; intro He;
      try solve [rewrite (fallback_read_only _ _ _ _ _ He); constructor].
    destruct (plain_ram_read_access base size mr) as [[[pa w] k]|] eqn:Hreq;
      [|discriminate He].
    inversion He; subst.
    destruct (checked_read_request _ _ _ _ _ _ Hreq) as [Hsize Hrange].
    cbn [snd]. econstructor; [|constructor].
    rewrite (Z_to_bv_small (8 * SI.MemReq.size mr) _).
    - now apply Ram_Load.
    - rewrite Hsize. apply read_payload_fits.
  Qed.

  Theorem sail_run_plain_ram_reads {A} (m : ST.M A) sr v sr' tr :
    sail_run (with_plain_ram_reads base size fallback) m sr v sr' tr ->
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) (snd sr) (snd sr') /\
    snd sr' = snd sr.
  Proof.
    induction 1 as [|T oc k s0 answer s1 r s2 trace Hhandle Hrun IH].
    - split; constructor.
    - destruct IH as [Hreads Hsame].
      split.
      + cbn [ram_reads flat_map]. eapply bus_txns_step_append.
        * eapply ram_read_effect; exact Hhandle.
        * exact Hreads.
      + rewrite Hsame. eapply ram_read_frame; exact Hhandle.
  Qed.
End Sound.
