(** * Lift the direct Sail board into relaxed translation on the same board *)
From Stdlib Require Import Relations Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import DirectRelaxedHartStep.

Section RelaxedBoard.
Context `{FloatOps}.

Local Definition with_board_hart (sys : SysState) hid h : SysState :=
  BuildSysState (<[hid := h]> (sys_harts sys))
    (sys_rom sys) (sys_ram sys) (sys_clint sys) (sys_plic sys)
    (sys_uart sys) (sys_blk sys) (sys_sig sys).

Local Definition relaxed_board_hart_step (board : VirtBoardConfig) hid sys :=
  hart_step (board_to_platform_cfg board hid) (derive_irqs board sys hid)
    (clint_mtime (sys_clint sys)).

(** Use the same RAM, devices, interrupts, and routing as the concrete
    Sail board, with relaxed address translation at each hart step. *)
Inductive relaxed_sail_board_step (board : VirtBoardConfig) : SysState -> SysState -> Prop :=
| RelaxedSailBoardInternal sys hid h h' :
    sys_harts sys !! hid = Some h ->
    relaxed_board_hart_step board hid sys h HInternal h' ->
    relaxed_sail_board_step board sys (with_board_hart sys hid h')
| RelaxedSailBoardBus sys hid h h' txns sys1 :
    sys_harts sys !! hid = Some h ->
    relaxed_board_hart_step board hid sys h (HBus txns) h' ->
    bus_txns_step (bus_route_step board (MasterHart hid)) txns sys sys1 ->
    relaxed_sail_board_step board sys (with_board_hart sys1 hid h')
| RelaxedSailBoardTick sys :
    relaxed_sail_board_step board sys
      (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
        (clint_tick (sys_clint sys)) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)).

Local Lemma relaxed_sail_board_drop_tlb board sys hid h cache :
  hart_tlb h ⊆ cache ->
  relaxed_sail_board_step board (with_board_hart sys hid (set_tlb h cache))
    (with_board_hart sys hid h).
Proof.
  intro Hsub.
  assert (Hlookup : sys_harts (with_board_hart sys hid (set_tlb h cache)) !! hid =
      Some (set_tlb h cache)) by (cbn [with_board_hart sys_harts]; apply lookup_insert_eq).
  assert (Hevict : relaxed_board_hart_step board hid (with_board_hart sys hid (set_tlb h cache))
      (set_tlb h cache) HInternal h).
  { unfold relaxed_board_hart_step.
    assert (Hkeep : hart_tlb h ⊆ hart_tlb (set_tlb h cache)) by exact Hsub.
    pose proof (Step_TlbEvict (board_to_platform_cfg board hid)
      (derive_irqs board (with_board_hart sys hid (set_tlb h cache)) hid)
      (clint_mtime (sys_clint (with_board_hart sys hid (set_tlb h cache))))
      (set_tlb h cache) (hart_tlb h) Hkeep) as Hevict.
    assert (Hrestore : set_tlb (set_tlb h cache) (hart_tlb h) = h)
      by (destruct h; reflexivity).
    now rewrite Hrestore in Hevict. }
  pose proof (RelaxedSailBoardInternal board _ _ _ _ Hlookup Hevict) as Hstep.
  unfold with_board_hart in Hstep |- *. cbn [sys_harts sys_rom sys_ram sys_clint
    sys_plic sys_uart sys_blk sys_sig] in Hstep.
  rewrite insert_insert in Hstep. destruct (decide (hid = hid)); [exact Hstep | contradiction].
Qed.

Local Lemma sail_board_hart_direct_in_relaxed board sys hid h event h' :
  vb_sail_profile board = true ->
  board_hart_step board hid sys h event h' ->
  exists cache, relaxed_board_hart_step board hid sys h event (set_tlb h' cache) /\
    hart_tlb h' ⊆ cache.
Proof.
  intros Hprofile Hstep. unfold board_hart_step in Hstep. rewrite Hprofile in Hstep.
  unfold relaxed_board_hart_step, hart_step, hart_step_direct, hart_step_with_translation in *.
  eapply direct_hart_step_in_relaxed_cache. exact Hstep.
Qed.

Theorem sail_board_silent_step_in_relaxed_board board sys sys' :
  vb_sail_profile board = true ->
  sys_step board sys EvSilent sys' ->
  clos_refl_trans SysState (relaxed_sail_board_step board) sys sys'.
Proof.
  intros Hprofile Hrun.
  inversion Hrun as
    [before hid h h' Hlookup Hhart
    |before hid h h' txns middle Hlookup Hhart Hbus
    |before req resp blk' middle Hoff Hdma Hbus
    | | |before]; subst.
  - destruct (sail_board_hart_direct_in_relaxed board sys hid h HInternal h' Hprofile Hhart)
      as (cache & Hstep & Hsub).
    change (clos_refl_trans SysState (relaxed_sail_board_step board) sys (with_board_hart sys hid h')).
    eapply rt_trans with (y := with_board_hart sys hid (set_tlb h' cache)).
    + apply rt_step. eapply RelaxedSailBoardInternal; eassumption.
    + apply rt_step. now apply relaxed_sail_board_drop_tlb.
  - destruct (sail_board_hart_direct_in_relaxed board sys hid h (HBus txns) h' Hprofile Hhart)
      as (cache & Hstep & Hsub).
    change (clos_refl_trans SysState (relaxed_sail_board_step board) sys (with_board_hart middle hid h')).
    eapply rt_trans with (y := with_board_hart middle hid (set_tlb h' cache)).
    + apply rt_step. eapply RelaxedSailBoardBus; eassumption.
    + apply rt_step. now apply relaxed_sail_board_drop_tlb.
  - congruence.
  - apply rt_step, RelaxedSailBoardTick.
Qed.

Theorem sail_board_silent_schedule_in_relaxed_board board sys sys' :
  vb_sail_profile board = true ->
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' ->
  clos_refl_trans SysState (relaxed_sail_board_step board) sys sys'.
Proof.
  intros Hprofile Hschedule.
  induction Hschedule.
  - now apply sail_board_silent_step_in_relaxed_board.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

End RelaxedBoard.
