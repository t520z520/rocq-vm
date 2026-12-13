(** * Relating one deterministic runner round to machine small steps *)
From Stdlib Require Import List.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import UART CLINT RAM.
From RocqVM.ISA Require Import FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner FastMem.

Import ListNotations.

(** Runner rounds contain several silent transitions, including a timer
    tick after the hart schedule. UART output occupies a round by itself. *)
Inductive sys_silent_steps (bcfg : VirtBoardConfig) : SysState -> SysState -> Prop :=
| SysSilentRefl sys : sys_silent_steps bcfg sys sys
| SysSilentCons sys next final :
    sys_step bcfg sys EvSilent next ->
    sys_silent_steps bcfg next final ->
    sys_silent_steps bcfg sys final.

Local Lemma sys_silent_steps_trans bcfg sys next final :
  sys_silent_steps bcfg sys next ->
  sys_silent_steps bcfg next final ->
  sys_silent_steps bcfg sys final.
Proof. induction 1; intro Hfinal; eauto using sys_silent_steps. Qed.

Definition runner_round_steps bcfg event initial final : Prop :=
  match event with
  | Some ev => sys_step bcfg initial ev final
  | None => sys_silent_steps bcfg initial final
  end.

Section RunnerRound.
  Context (bcfg : VirtBoardConfig) (related : ExecSysState -> SysState -> Prop).

  Hypothesis hart_simulates : forall hid exec sys,
    In hid (seq 0 (vb_num_harts bcfg)) ->
    related exec sys ->
    exists next,
      sys_silent_steps bcfg sys next /\
      related (exec_hart_step bcfg hid exec) next.

  Local Lemma runner_fold_harts_simulates hids exec sys :
    Forall (fun hid => In hid (seq 0 (vb_num_harts bcfg))) hids ->
    related exec sys ->
    exists next,
      sys_silent_steps bcfg sys next /\
      related (fold_left (fun s hid => exec_hart_step bcfg hid s) hids exec) next.
  Proof.
    intro Hhids. revert exec sys. induction Hhids as [|hid hids Hin Hrest IH]; intros exec sys Hrel; simpl.
    - exists sys. split; [constructor|exact Hrel].
    - destruct (hart_simulates hid exec sys Hin Hrel) as (next & Hstep & Hrel_next).
      destruct (IH _ _ Hrel_next) as (final & Hsuffix & Hrel_final).
      exists final. split; [eapply sys_silent_steps_trans; eassumption|exact Hrel_final].
  Qed.

  Hypothesis dma_simulates : vb_sail_profile bcfg = false -> forall exec sys,
    related exec sys ->
    exists next,
      sys_silent_steps bcfg sys next /\
      related (exec_blk_dma_step bcfg exec) next.

  Hypothesis uart_agrees : forall exec sys, related exec sys -> esys_uart exec = sys_uart sys.

  Hypothesis uart_preserves : forall exec sys uart, related exec sys ->
    related
      (BuildExecSysState (esys_harts exec) (esys_rom exec) (esys_ram exec)
        (esys_clint exec) (esys_plic exec) uart (esys_blk exec) (esys_disk exec) (esys_sig exec))
      (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
        (sys_clint sys) (sys_plic sys) uart (sys_blk sys) (sys_sig sys)).

  Hypothesis tick_preserves : forall exec sys, related exec sys ->
    related
      (BuildExecSysState (esys_harts exec) (esys_rom exec) (esys_ram exec)
        (clint_tick (esys_clint exec)) (esys_plic exec) (esys_uart exec)
        (esys_blk exec) (esys_disk exec) (esys_sig exec))
      (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
        (clint_tick (sys_clint sys)) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)).

  Theorem exec_sys_step_refines_schedule exec sys event next_exec :
    related exec sys ->
    exec_sys_step bcfg exec = (event, next_exec) ->
    exists next_sys, runner_round_steps bcfg event sys next_sys /\ related next_exec next_sys.
  Proof.
    intros Hrel Hexec. unfold exec_sys_step in Hexec.
    destruct (vb_sail_profile bcfg) eqn:Hprofile.
    - inversion Hexec; subst event next_exec.
      destruct (runner_fold_harts_simulates (seq 0 (vb_num_harts bcfg)) _ _ ltac:(apply Forall_forall; auto) Hrel)
        as (next & Hsteps & Hnext).
      exists (BuildSysState (sys_harts next) (sys_rom next) (sys_ram next)
        (clint_tick (sys_clint next)) (sys_plic next) (sys_uart next) (sys_blk next) (sys_sig next)).
      split.
      + simpl. eapply sys_silent_steps_trans; [exact Hsteps|].
        econstructor; [apply Sys_ClintTick|constructor].
      + now apply tick_preserves.
    - destruct (uart_tx_fifo (esys_uart exec)) as [|b rest] eqn:Hfifo.
      + inversion Hexec; subst event next_exec.
        destruct (runner_fold_harts_simulates (seq 0 (vb_num_harts bcfg)) _ _ ltac:(apply Forall_forall; auto) Hrel)
          as (next & Hsteps & Hnext).
        destruct (dma_simulates eq_refl _ _ Hnext) as (after_dma & Hdma & Hafter).
        exists (BuildSysState (sys_harts after_dma) (sys_rom after_dma) (sys_ram after_dma)
          (clint_tick (sys_clint after_dma)) (sys_plic after_dma) (sys_uart after_dma)
          (sys_blk after_dma) (sys_sig after_dma)).
        split.
        * simpl. eapply sys_silent_steps_trans; [exact Hsteps|].
          eapply sys_silent_steps_trans; [exact Hdma|].
          econstructor; [apply Sys_ClintTick|constructor].
        * now apply tick_preserves.
      + inversion Hexec; subst event next_exec.
        set (uart := mkUartState (uart_rx_fifo (esys_uart exec)) rest (uart_ier (esys_uart exec))
          (uart_lcr (esys_uart exec)) (uart_mcr (esys_uart exec)) (uart_scr (esys_uart exec))
          (uart_dll (esys_uart exec)) (uart_dlm (esys_uart exec))).
        exists (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
          (sys_clint sys) (sys_plic sys) uart (sys_blk sys) (sys_sig sys)).
        split.
        * simpl. apply Sys_UartTx; [exact Hprofile|].
          unfold uart. rewrite <- (uart_agrees _ _ Hrel). now constructor.
        * now apply uart_preserves.
  Qed.
End RunnerRound.

(** Both memory representations expose the same bytes at each physical
    address. The disk is internal to the runner's DMA implementation. *)
Definition runner_memory_agrees (exec : fast_mem) (mem : RamState) : Prop :=
  forall pa : paddr,
    fmem_read_byte exec (bv_unsigned pa) = default (Z_to_bv 8 0) (mem !! pa).

Record runner_state_agrees (exec : ExecSysState) (sys : SysState) : Prop := {
  runner_harts_agree : esys_harts exec = sys_harts sys;
  runner_rom_agrees : runner_memory_agrees (esys_rom exec) (sys_rom sys);
  runner_ram_agrees : runner_memory_agrees (esys_ram exec) (sys_ram sys);
  runner_clint_agrees : esys_clint exec = sys_clint sys;
  runner_plic_agrees : esys_plic exec = sys_plic sys;
  runner_uart_agrees : esys_uart exec = sys_uart sys;
  runner_blk_agrees : esys_blk exec = sys_blk sys;
  runner_sig_agrees : esys_sig exec = sys_sig sys
}.

Theorem sail_runner_round_refines_schedule ram_size exec sys event next_exec :
  let board := sail_rva20s64_board_config ram_size in
  (forall e s, runner_state_agrees e s ->
    exists next, sys_silent_steps board s next /\
      runner_state_agrees (exec_hart_step board 0 e) next) ->
  runner_state_agrees exec sys ->
  exec_sys_step board exec = (event, next_exec) ->
  exists next_sys,
    runner_round_steps board event sys next_sys /\ runner_state_agrees next_exec next_sys.
Proof.
  intros board Hhart Hrel Hexec.
  eapply exec_sys_step_refines_schedule; [| |apply runner_uart_agrees| | |eassumption..].
  - intros hid e s Hin Hrelated.
    change (In hid [0%nat]) in Hin. destruct Hin as [<-|[]]. now apply Hhart.
  - discriminate.
  - intros e s uart Hrelated. destruct Hrelated. constructor; assumption || reflexivity.
  - intros e s Hrelated. destruct Hrelated. constructor; simpl in *; congruence.
Qed.
