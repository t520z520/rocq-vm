(** * Relating runner translation policy and source translation rules *)
From Stdlib Require Import List.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule RunnerSv39WalkSound.

Import ListNotations.

Definition runner_translation_policy board :=
  if vb_sail_profile board then translate_addr_direct else translate_addr.

Theorem exec_translate_sound_from_walk board cfg master cs tlb priv access va exec sys
    result exec' :
  let eff := effective_priv cs priv access in
  (forall leaf error ef,
    exec_sv39_ptw board cfg master cs eff access va 2 (satp_ppn (csr_satp cs)) exec =
      ((leaf, error), ef) ->
    exists txns sf,
      bus_txns_step (bus_route_step board master) txns sys sf /\
      runner_state_agrees ef sf /\
      match leaf, error with
      | Some (level, pte, global), None =>
          sv39_ptw cfg cs eff access va 2 (satp_ppn (csr_satp cs)) txns
            (Some (level, pte)) None /\ global = ptw_trace_global txns
      | None, Some exc =>
          sv39_ptw cfg cs eff access va 2 (satp_ppn (csr_satp cs)) txns None (Some exc)
      | _, _ => False
      end) ->
  runner_state_agrees exec sys ->
  exec_translate board cfg master cs tlb priv access va exec = (result, exec') ->
  exists txns sys',
    runner_translation_policy board cfg cs tlb priv access va txns result /\
    bus_txns_step (bus_route_step board master) txns sys sys' /\
    runner_state_agrees exec' sys'.
Proof.
  intros eff Hwalk Hrel Hexec.
  unfold exec_translate in Hexec. fold eff in Hexec.
  unfold runner_translation_policy.
  destruct (translation_active cs eff) eqn:Hactive.
  2: { cbn in Hexec. injection Hexec as <- <-.
       exists [], sys. split.
       - destruct (vb_sail_profile board); [apply TransDirect_Bare | apply Trans_Bare];
           exact Hactive.
       - split; [constructor|exact Hrel]. }
  destruct (sv39_va_canonical va) eqn:Hcanonical.
  2: { cbn in Hexec. injection Hexec as <- <-.
       exists [], sys. split.
       - destruct (vb_sail_profile board); [apply TransDirect_NonCanonical | apply Trans_NonCanonical];
           assumption.
       - split; [constructor|exact Hrel]. }
  cbn [negb] in Hexec.
  set (asid := satp_asid (csr_satp cs)) in *.
  set (root := satp_ppn (csr_satp cs)) in *.
  destruct (vb_sail_profile board) eqn:Hboard.
  - destruct (tlb_direct_lookup tlb asid va) as [e|] eqn:Hcached.
    + destruct (pte_check_perm cs eff access (tlb_pte e)) eqn:Hperm;
        injection Hexec as <- <-; exists [], sys; split.
      * eapply TransDirect_TlbHitOk; eassumption.
      * split; [constructor|exact Hrel].
      * eapply TransDirect_TlbHitFault; eassumption.
      * split; [constructor|exact Hrel].
    + destruct (exec_sv39_ptw board cfg master cs eff access va 2 root exec)
        as [[leaf error] ef] eqn:Hwalk_exec.
      destruct (Hwalk leaf error ef eq_refl) as (txns & sf & Hbus & Hrelated & Hptw).
      destruct leaf as [[[level pte] global]|], error as [exc|]; try contradiction.
      * destruct Hptw as [Hptw Hglobal]. subst global.
        injection Hexec as <- <-.
        exists txns, sf. split; [eapply TransDirect_PtwOk; eassumption|auto].
      * injection Hexec as <- <-.
        exists txns, sf. split; [eapply TransDirect_PtwFault; eassumption|auto].
  - destruct (exec_sv39_ptw board cfg master cs eff access va 2 root exec)
      as [[leaf error] ef] eqn:Hwalk_exec.
    destruct (Hwalk leaf error ef eq_refl) as (txns & sf & Hbus & Hrelated & Hptw).
    destruct leaf as [[[level pte] global]|], error as [exc|]; try contradiction.
    + destruct Hptw as [Hptw Hglobal]. subst global.
      injection Hexec as <- <-.
      exists txns, sf. split; [eapply Trans_PtwOk; eassumption|auto].
    + injection Hexec as <- <-.
      exists txns, sf. split; [eapply Trans_PtwFault; eassumption|auto].
Qed.

Theorem exec_translate_sound board cfg master cs tlb priv access va exec sys result exec' :
  runner_ptw_reads_match board master ->
  runner_state_agrees exec sys ->
  exec_translate board cfg master cs tlb priv access va exec = (result, exec') ->
  exists txns sys',
    runner_translation_policy board cfg cs tlb priv access va txns result /\
    bus_txns_step (bus_route_step board master) txns sys sys' /\
    runner_state_agrees exec' sys'.
Proof.
  intros Hroute Hrelated Hexec.
  eapply exec_translate_sound_from_walk; [|exact Hrelated|exact Hexec].
  intros leaf error ef Hwalk.
  pose proof (exec_sv39_ptw_sound board cfg master cs (effective_priv cs priv access)
    access va 2 (satp_ppn (csr_satp cs)) exec sys leaf error ef Hroute Hrelated Hwalk) as Hchecked.
  destruct Hchecked as (txns & sf & Hptw & Hbus & Hrelated' & Hendpoint).
  exists txns, sf. split; [exact Hbus|]. split; [exact Hrelated'|].
  destruct leaf as [[[level pte] global]|], error as [exc|]; simpl in *; tauto.
Qed.
