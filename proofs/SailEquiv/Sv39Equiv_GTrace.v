From Stdlib Require Import List ZArith Bool.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Sv39.

Import ListNotations.

Open Scope Z_scope.

(** The global bit cached by Sv39 is the OR of the raw G bits in successful
    page-table reads. These lemmas connect that definition to the actual
    recursive [sv39_ptw] derivation. *)

Lemma ptw_trace_global_cons_pte pte_pa pte rest :
  ptw_trace_global ((BusLoad pte_pa W8 RPTW, BusOk pte) :: rest) =
  pte_G pte || ptw_trace_global rest.
Proof. reflexivity. Qed.

Lemma ptw_trace_global_success_leaf cfg cs eff acc va start table txns res err :
  sv39_ptw cfg cs eff acc va start table txns res err ->
  forall lvl leaf, res = Some (lvl, leaf) ->
    pte_G leaf = true -> ptw_trace_global txns = true.
Proof.
  induction 1; intros leaf_level leaf Hresult Hleaf; try discriminate Hresult.
  - injection Hresult as _ <-.
    rewrite ptw_trace_global_cons_pte, Hleaf. reflexivity.
  - rewrite ptw_trace_global_cons_pte, (IHsv39_ptw _ _ Hresult Hleaf).
    now rewrite orb_true_r.
Qed.

Lemma ptw_trace_global_inherits_prefix pte_pa pte rest :
  pte_G pte = true ->
  ptw_trace_global ((BusLoad pte_pa W8 RPTW, BusOk pte) :: rest) = true.
Proof.
  intro HG. rewrite ptw_trace_global_cons_pte, HG. reflexivity.
Qed.
