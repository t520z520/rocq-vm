(** * Soundness of the Sv39 page-table bus projection *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamReadAdapter
  RamChunks RamWriteAdapter Sv39EquivPteRead Sv39EquivWalkRun.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Local Lemma pte_bus_trace_read_shape base size mr pa w kind :
  pte_ram_read_access base size mr = Some (pa, w, kind) ->
  w = W8 /\ kind = RPTW /\ SI.MemReq.size mr = 8%N /\
  range_contains base size pa W8 = true.
Proof.
  unfold pte_ram_read_access.
  destruct (SI.MemReq.access_kind mr) as [[wk wa]|[rk ra]]; try discriminate.
  destruct rk; try discriminate. destruct ra; try discriminate.
  destruct m; try discriminate.
  destruct (bus_width (SI.MemReq.size mr)) as [width|] eqn:Hwidth; try discriminate.
  destruct width; try discriminate.
  destruct (N.eqb (SI.MemReq.num_tag mr) 0 &&
    range_contains base size (ram_address mr) W8)%bool eqn:Hvalid; [|discriminate].
  intro H. inversion H; subst. apply andb_true_iff in Hvalid as [_ Hrange].
  repeat split; try assumption.
  exact (RamReadAdapter.bus_width_size _ _ Hwidth).
Qed.

Local Lemma pte_bus_trace_effect base size T (oc : SailOutcome T) sr v sr' :
  registers_and_pte_reads base size T oc sr = Some (v, sr') ->
  bus_txns_step (ram_bus_step base size) (pte_ram_read_txns base size (SI.IEvent oc v))
    (snd sr) (snd sr') /\
  snd sr' = snd sr.
Proof.
  destruct sr as [s ram]. intro Hhandle.
  destruct oc; cbn [registers_and_pte_reads with_pte_ram_reads
    registers_and_ram_reads with_plain_ram_reads with_registers_and_bus reject_effects] in Hhandle;
    try discriminate Hhandle.
  all: try solve [inversion Hhandle; subst; split; constructor].
  destruct (pte_ram_read_access base size mr) as [[[pa w] kind]|] eqn:Hpte.
  - destruct (pte_bus_trace_read_shape _ _ _ _ _ _ Hpte) as (-> & -> & Hsize & Hrange).
    inversion Hhandle; subst. split; [|reflexivity].
    cbn [pte_ram_read_txns snd]. rewrite Hpte.
    rewrite (Z_to_bv_small (8 * SI.MemReq.size mr) _).
    + exact (pte_read_bus_step base size ram pa Hrange).
    + rewrite Hsize. apply pte_read_payload_range.
  - destruct (plain_ram_read_access base size mr) as [[[dst width] k]|] eqn:Hplain;
      [|discriminate Hhandle].
    inversion Hhandle; subst. split; [|reflexivity].
    cbn [pte_ram_read_txns snd]. rewrite Hpte. constructor.
Qed.

Theorem sail_run_pte_reads_bus_trace base size A (m : ST.M A) sr v sr' tr :
  sail_run (registers_and_pte_reads base size) m sr v sr' tr ->
  bus_txns_step (ram_bus_step base size) (ptw_read_txns base size tr) (snd sr) (snd sr') /\
  snd sr' = snd sr.
Proof.
  induction 1 as [|T oc k s0 answer s1 r s2 trace Hhandle Hrun IH].
  - split; constructor.
  - destruct IH as [Htail Htail_ram].
    destruct (pte_bus_trace_effect _ _ _ _ _ _ _ Hhandle) as [Hhead Hhead_ram].
    split.
    + cbn [ptw_read_txns flat_map]. eapply bus_txns_step_append; eassumption.
    + now rewrite Htail_ram, Hhead_ram.
Qed.
