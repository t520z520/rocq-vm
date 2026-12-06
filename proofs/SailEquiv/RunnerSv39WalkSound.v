(** * Soundness of the runner's Sv39 page-table walk *)
From Stdlib Require Import List ZArith Bool.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule.

Import ListNotations.
Open Scope Z_scope.

(** Each allowed PTE read follows the relational board route with the
    response actually returned by the runner, including a bus fault. *)
Definition runner_ptw_reads_match (bcfg : VirtBoardConfig) (master : BusMaster) : Prop :=
  forall (pa : paddr) exec sys resp exec',
    runner_state_agrees exec sys ->
    exec_bus_route bcfg master (BusLoad pa W8 RPTW) exec = (resp, exec') ->
    exists sys', bus_route_step bcfg master (BusLoad pa W8 RPTW) sys resp sys' /\
      runner_state_agrees exec' sys'.

Definition runner_ptw_result_agrees
    (txns : list BusTxn) (leaf : option (Sv39Level * word64 * bool))
    (err : option Exception) : Prop :=
  match leaf, err with
  | Some (_, _, global), None => global = ptw_trace_global txns
  | None, Some _ => True
  | _, _ => False
  end.

Local Ltac runner_finish_ptw_read Hrun Hroute Hnext req resp next :=
  inversion Hrun; subst; clear Hrun;
  exists [(req, resp)], next;
  split; [|split; [econstructor; [exact Hroute | constructor] | split; [exact Hnext |]]].

Theorem exec_sv39_ptw_sound bcfg cfg master cs eff acc va lvl table_ppn
    exec sys leaf err exec' :
  runner_ptw_reads_match bcfg master ->
  runner_state_agrees exec sys ->
  exec_sv39_ptw bcfg cfg master cs eff acc va lvl table_ppn exec = ((leaf, err), exec') ->
  exists txns sys',
    sv39_ptw cfg cs eff acc va lvl table_ppn txns
      (option_map (fun '(level, raw, _) => (level, raw)) leaf) err /\
    bus_txns_step (bus_route_step bcfg master) txns sys sys' /\
    runner_state_agrees exec' sys' /\
    runner_ptw_result_agrees txns leaf err.
Proof.
  intro Hread. revert table_ppn exec sys leaf err exec'.
  induction lvl as [|lvl IH]; intros table_ppn exec sys leaf err exec' Hrelated Hrun;
    cbn [exec_sv39_ptw] in Hrun.
  all: lazymatch type of Hrun with
    | context [pmp_check _ PrivS ?addr W8 AccLoad] => set (pa := addr) in Hrun
    end.
  all: destruct (pmp_check (csr_pmp cs) PrivS pa W8 AccLoad) eqn:Hpmp;
    [|inversion Hrun; subst; exists [], sys; split;
       [apply PTW_PmpPmaFault; now left | split; [constructor | split; [exact Hrelated | exact I]]]].
  all: destruct (pma_check_access cfg pa W8 AccLoad false true) as [attrs|] eqn:Hpma;
    [|inversion Hrun; subst; exists [], sys; split;
       [apply PTW_PmpPmaFault; now right | split; [constructor | split; [exact Hrelated | exact I]]]].
  all: assert (Hallowed : pma_check_access cfg pa W8 AccLoad false true <> None) by congruence.
  all: destruct (exec_bus_route bcfg master (BusLoad pa W8 RPTW) exec)
    as [resp mid_exec] eqn:Hroute.
  all: destruct (Hread pa exec sys _ _ Hrelated Hroute) as (mid_sys & Hbus & Hmid).
  all: destruct resp as [pte|];
    [|runner_finish_ptw_read Hrun Hbus Hmid (BusLoad pa W8 RPTW) BusFault mid_sys;
       [apply PTW_BusFault; assumption | exact I]].
  all: destruct (pte_is_valid_shape pte) eqn:Hvalid;
    [|runner_finish_ptw_read Hrun Hbus Hmid (BusLoad pa W8 RPTW) (BusOk pte) mid_sys;
       [apply PTW_InvalidPte; assumption | exact I]].
  all: destruct (pte_is_leaf pte) eqn:Hleaf.
  all: try solve [
    lazymatch type of Hrun with
    | context [pte_superpage_aligned ?slvl _] =>
        destruct (pte_superpage_aligned slvl pte && pte_check_perm cs eff acc pte) eqn:Hperm
    end;
    runner_finish_ptw_read Hrun Hbus Hmid (BusLoad pa W8 RPTW) (BusOk pte) mid_sys;
    [ apply andb_true_iff in Hperm as [Halign Hperm]; apply PTW_LeafOk; assumption
    | cbn [runner_ptw_result_agrees ptw_trace_global existsb]; now rewrite orb_false_r
    | apply andb_false_iff in Hperm; apply PTW_LeafFault; assumption
    | exact I ] ].
  all: try solve [
    runner_finish_ptw_read Hrun Hbus Hmid (BusLoad pa W8 RPTW) (BusOk pte) mid_sys;
    [apply PTW_NonLeafAt0; assumption | exact I] ].
  destruct (pte_D pte || pte_A pte || pte_U pte) eqn:Hreserved.
  - runner_finish_ptw_read Hrun Hbus Hmid (BusLoad pa W8 RPTW) (BusOk pte) mid_sys.
    + apply orb_true_iff in Hreserved as [Hreserved | Hu].
      * apply orb_true_iff in Hreserved as [Hd | Ha].
        -- apply PTW_NonLeafReservedBits; try assumption. now left.
        -- apply PTW_NonLeafReservedBits; try assumption. now right; left.
      * apply PTW_NonLeafReservedBits; try assumption. now right; right.
    + exact I.
  - apply orb_false_iff in Hreserved as [Hreserved Hu].
    apply orb_false_iff in Hreserved as [Hd Ha].
    destruct (exec_sv39_ptw bcfg cfg master cs eff acc va lvl (pte_ppn pte) mid_exec)
      as [[subleaf suberr] subexec] eqn:Hsub.
    destruct (IH _ _ _ _ _ _ Hmid Hsub) as (rest & final_sys & Hwalk & Htrace & Hrelated' & Hresult).
    inversion Hrun; subst leaf err exec'; clear Hrun.
    exists ((BusLoad pa W8 RPTW, BusOk pte) :: rest), final_sys.
    split.
    + eapply PTW_NonLeafStep; try eassumption.
      destruct subleaf as [[[level raw] global]|]; exact Hwalk.
    + split; [econstructor; eassumption |].
      split; [exact Hrelated'|].
      destruct subleaf as [[[level raw] global]|], suberr as [exc|]; try exact Hresult.
      cbn [runner_ptw_result_agrees ptw_trace_global existsb] in *.
      now rewrite Hresult.
Qed.
