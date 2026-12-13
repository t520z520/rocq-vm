(** At a ready source boundary, an internal hart action only evicts a cache. *)
From Stdlib Require Import Program.Equality.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Platform.
From RocqVM.ISA Require Import Hart CSR FloatOps.

Theorem scalar_source_ready_internal_step `{FloatOps}
    cfg irqs mtime h h' :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_step_direct cfg irqs mtime h HInternal h' ->
  (exists tlb, tlb ⊆ hart_tlb h /\ h' = set_tlb h tlb) \/
  (exists ic, ic ⊆ hart_icache h /\ h' = set_icache h ic).
Proof.
  intros Hready Hirq Hstep.
  unfold hart_step_direct, hart_step_with_translation in Hstep.
  dependent destruction Hstep.
  - left. eexists. split; [eassumption|reflexivity].
  - right. eexists. split; [eassumption|reflexivity].
  - congruence.
  - congruence.
Qed.
