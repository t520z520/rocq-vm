(** * Soundness of the runner's scheduled RAM store-buffer drains *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import Hart FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule RunnerHartInterruptSound
  RunnerRamRouteSound RunnerICacheFrame.

Import ListNotations.
Open Scope Z_scope.

Definition runner_drain_request (entry : StoreBufEntry) : BusReq :=
  BusStore (sb_addr entry) W1 (zext64 (sb_byte entry)).

Definition runner_drain_ram_target (board : VirtBoardConfig) (entry : StoreBufEntry) : Prop :=
  let req := runner_drain_request entry in
  req_in_range (vb_rom_base board) (vb_rom_size board) req = false /\
  req_in_range (vb_clint_base board) (vb_clint_size board) req = false /\
  req_in_sail_sig_range board req = false /\
  req_in_range (vb_plic_base board) (vb_plic_size board) req = false /\
  req_in_range (vb_uart_base board) (vb_uart_size board) req = false /\
  req_in_range (vb_blk_base board) (vb_blk_size board) req = false /\
  req_in_range (vb_ram_base board) (vb_ram_size board) req = true.

Lemma runner_sail_board_drain_ram_target ram_size entry :
  0x80000000 + ram_size <= bv_modulus 64 ->
  range_contains 0x80000000 ram_size (sb_addr entry) W1 = true ->
  runner_drain_ram_target (sail_rva20s64_board_config ram_size) entry.
Proof.
  intros Hnowrap Hrange.
  assert (Hhigh : req_in_range 0x80000000 (bv_modulus 64) (runner_drain_request entry) = true).
  { change (range_contains 0x80000000 (bv_modulus 64) (sb_addr entry) W1 = true).
    unfold range_contains in Hrange |- *.
    apply bool_decide_eq_true_1 in Hrange as [Hlo Hhi].
    apply bool_decide_true. split; [exact Hlo | lia]. }
  set (req := runner_drain_request entry) in *.
  change (req_in_range 0x1000 0x1000 req = false /\
    req_in_range 0x02000000 0xC0000 req = false /\
    req_in_range sail_sig_base sail_sig_size req = false /\
    req_in_range 0 0 req = false /\ req_in_range 0 0 req = false /\
    req_in_range 0 0 req = false /\ req_in_range 0x80000000 ram_size req = true).
  repeat split; try exact Hrange.
  all: apply RunnerRamRouteSound.runner_request_outside_low_aperture;
    [unfold sail_sig_base, sail_sig_size; lia | exact Hhigh].
Qed.

Theorem exec_hart_step_ram_drain_sound board hid exec sys h head tail :
  vb_ram_base board + vb_ram_size board <= bv_modulus 64 ->
  runner_drain_ram_target board head ->
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = Some h ->
  hart_sbuf h = head :: tail ->
  exists bus_sys next,
    bus_route_step board (MasterHart hid) (runner_drain_request head)
      sys (BusOk (Z_to_bv 64 0)) bus_sys /\
    next = runner_source_put_hart hid (set_sbuf h tail) bus_sys /\
    sys_step board sys EvSilent next /\
    sys_harts next !! hid = Some (set_sbuf h tail) /\
    runner_state_agrees (exec_hart_step board hid exec) next.
Proof.
  intros Hnowrap Htarget Hrelated Hhart Hbuffer.
  set (req := runner_drain_request head) in *.
  destruct Htarget as [Hrom [Hclint [Hsig [Hplic [Huart [Hblk Hram]]]]]].
  fold req in Hrom, Hclint, Hsig, Hplic, Huart, Hblk, Hram.
  destruct (exec_bus_route board (MasterHart hid) req exec) as [resp bus_exec] eqn:Hrun.
  assert (Hok : resp = BusOk (Z_to_bv 64 0)).
  { pose proof Hrun as Hexec. unfold exec_bus_route in Hexec.
    rewrite Hrom, Hclint, Hsig, Hplic, Huart, Hblk, Hram in Hexec.
    change (range_contains (vb_ram_base board) (vb_ram_size board) (sb_addr head) W1 = true) in Hram.
    unfold req, runner_drain_request in Hexec. cbn [exec_ram_step] in Hexec.
    rewrite Hram in Hexec. now inversion Hexec. }
  subst resp.
  destruct (exec_bus_route_ram_sound board (MasterHart hid) req exec sys _ bus_exec
    Hnowrap Hrom Hclint Hsig Hplic Huart Hblk Hram Hrelated Hrun)
    as (bus_sys & Hbus & Hbus_related).
  exists bus_sys, (runner_source_put_hart hid (set_sbuf h tail) bus_sys).
  split; [exact Hbus|]. split; [reflexivity|]. split.
  - unfold runner_source_put_hart.
    eapply Sys_HartBus with (txns := [(req, BusOk (Z_to_bv 64 0))]); [exact Hhart | |].
    + unfold board_hart_step. destruct (vb_sail_profile board);
        (eapply (StepUsing_SbufDrain _ HartEvent (fun _ ev => ev)); exact Hbuffer).
    + econstructor; [exact Hbus | constructor].
  - split.
    + change (<[hid := set_sbuf h tail]> (sys_harts bus_sys) !! hid = Some (set_sbuf h tail)).
      apply lookup_insert_eq.
    + assert (Hfind : esys_harts exec !! hid = Some h) by
        (now rewrite (runner_harts_agree _ _ Hrelated)).
      unfold exec_hart_step, exec_hart_step_with_wfi_exit.
      rewrite Hfind, Hbuffer. cbn beta iota zeta. unfold req, runner_drain_request in Hrun. rewrite Hrun.
      now apply RunnerHartInterruptSound.runner_internal_commit_agrees.
Qed.

Theorem exec_sail_board_hart_steps_drain_ram ram_size hid entries exec sys h :
  let board := sail_rva20s64_board_config ram_size in
  0x80000000 + ram_size <= bv_modulus 64 ->
  Forall (fun entry => range_contains 0x80000000 ram_size (sb_addr entry) W1 = true) entries ->
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = Some h ->
  hart_sbuf h = entries ->
  exists next,
    sys_silent_steps board sys next /\
    sys_harts next !! hid = Some (set_sbuf h []) /\
    runner_state_agrees (fold_left (fun e _ => exec_hart_step board hid e) entries exec) next.
Proof.
  intros board Hnowrap Hentries. revert exec sys h.
  induction Hentries as [|head tail Hrange Htail IH]; intros exec sys h Hrelated Hhart Hbuffer.
  - exists sys. split; [constructor|]. split; [|exact Hrelated].
    replace (set_sbuf h []) with h by (destruct h; simpl in Hbuffer; now subst).
    exact Hhart.
  - assert (Htarget : runner_drain_ram_target board head).
    { unfold board. now apply runner_sail_board_drain_ram_target. }
    destruct (exec_hart_step_ram_drain_sound board hid exec sys h head tail
      Hnowrap Htarget Hrelated Hhart Hbuffer)
      as (bus_sys & drained & Hbus & Hdrained & Hstep & Hlookup & Hdrain_related).
    destruct (IH (exec_hart_step board hid exec) drained (set_sbuf h tail)
      Hdrain_related Hlookup eq_refl) as (next & Hsteps & Hnext & Hfinal).
    exists next. split; [econstructor; eassumption |].
    split; [exact Hnext|exact Hfinal].
Qed.

Corollary exec_sail_board_hart_step_then_drain_ram ram_size hid exec sys after_store h :
  let board := sail_rva20s64_board_config ram_size in
  0x80000000 + ram_size <= bv_modulus 64 ->
  sys_silent_steps board sys after_store ->
  runner_state_agrees (exec_hart_step board hid exec) after_store ->
  sys_harts after_store !! hid = Some h ->
  Forall (fun entry => range_contains 0x80000000 ram_size (sb_addr entry) W1 = true) (hart_sbuf h) ->
  exists next,
    sys_silent_steps board sys next /\
    sys_harts next !! hid = Some (set_sbuf h []) /\
    runner_state_agrees (fold_left (fun e _ => exec_hart_step board hid e) (hart_sbuf h)
      (exec_hart_step board hid exec)) next.
Proof.
  intros board Hnowrap Hbefore Hrelated Hhart Hentries.
  destruct (exec_sail_board_hart_steps_drain_ram ram_size hid (hart_sbuf h)
    (exec_hart_step board hid exec) after_store h Hnowrap Hentries Hrelated Hhart eq_refl)
    as (next & Hdrain & Hlookup & Hfinal).
  exists next. split; [eapply RunnerSystemSchedule.sys_silent_steps_trans; eassumption | auto].
Qed.
