(** * Runner refinement for the active integer-only instruction paths *)
From Stdlib Require Import List ZArith.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import Ast CSR Hart FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule RunnerHartInterruptSound
  RunnerSv39WalkSound RunnerTranslationSound RunnerFetchSound RunnerICacheFrame.

Import ListNotations.
Open Scope Z_scope.

Definition runner_integer_decode (decoded : option Instr) : Prop :=
  match decoded with
  | None
  | Some (I_LUI _ _ | I_AUIPC _ _ | I_JAL _ _ | I_JALR _ _ _ | I_Branch _ _ _ _
    | I_OpImm _ _ _ _ | I_Op _ _ _ _ | I_OpImm32 _ _ _ _ | I_Op32 _ _ _ _
    | I_MulDiv _ _ _ _ | I_MulDiv32 _ _ _ _ | I_Bitmanip _ _ _ _ | I_BitmanipImm _ _ _ _
    | I_BitmanipUn _ _ _) => True
  | _ => False
  end.

Local Lemma runner_set_icache_retire h pc ic :
  set_icache (retire_to h pc) ic = retire_to (set_icache h ic) pc.
Proof. reflexivity. Qed.

Local Lemma runner_set_icache_write_xreg h rd value ic :
  set_icache (write_xreg h rd value) ic = write_xreg (set_icache h ic) rd value.
Proof. unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. Qed.

Local Lemma runner_set_icache_trap h irq code value ic :
  set_icache (apply_trap h irq code value) ic = apply_trap (set_icache h ic) irq code value.
Proof.
  unfold apply_trap.
  change (take_trap (hart_csr (set_icache h ic)) (hart_priv (set_icache h ic))
    (hart_pc (set_icache h ic)) irq code value)
    with (take_trap (hart_csr h) (hart_priv h) (hart_pc h) irq code value).
  destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) irq code value)
    as [[mode pc] cs]. reflexivity.
Qed.

Local Ltac runner_integer_clear_cache :=
  rewrite ?runner_set_icache_retire, ?runner_set_icache_write_xreg, ?runner_set_icache_trap;
  reflexivity.

Local Lemma runner_bus_clear_commit_agrees board hid sys h hsource hrunner txns mid_exec mid_sys :
  sys_harts sys !! hid = Some h ->
  board_hart_step board hid sys h (HBus txns) hsource ->
  bus_txns_step (bus_route_step board (MasterHart hid)) txns sys mid_sys ->
  runner_state_agrees mid_exec mid_sys ->
  set_icache hsource ∅ = hrunner ->
  exists next, sys_silent_steps board sys next /\
    runner_state_agrees
      (BuildExecSysState (<[hid := hrunner]> (esys_harts mid_exec))
        (esys_rom mid_exec) (esys_ram mid_exec) (esys_clint mid_exec)
        (esys_plic mid_exec) (esys_uart mid_exec) (esys_blk mid_exec)
        (esys_disk mid_exec) (esys_sig mid_exec)) next.
Proof.
  intros Hhart Hstep Hbus Hmid <-.
  exists (runner_source_put_hart hid (set_icache hsource ∅) mid_sys). split.
  - now apply sys_hart_bus_then_clear_icache with (h := h) (txns := txns).
  - now apply RunnerHartInterruptSound.runner_internal_commit_agrees.
Qed.

Local Ltac runner_integer_source_rule board Hfetch :=
  unfold board_hart_step; unfold runner_translation_policy in Hfetch;
  destruct (vb_sail_profile board).

Local Ltac runner_integer_alu_witness :=
  repeat first [left; eexists _, _, _; split; reflexivity | right];
  eexists _, _; split; reflexivity.

Theorem exec_hart_step_integer_sound board hid exec sys h len raw decoded tlb ic mid_exec :
  runner_ptw_reads_match board (MasterHart hid) ->
  runner_fetch_reads_match board (MasterHart hid) ->
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = Some h ->
  hart_icache h = ∅ ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys hid)
    (clint_mtime (sys_clint sys)) = None ->
  exec_fetch_instr board (board_to_platform_cfg board hid) (MasterHart hid) h exec =
    (FetchOk len raw decoded tlb ic, mid_exec) ->
  runner_integer_decode decoded ->
  exists next, sys_silent_steps board sys next /\
    runner_state_agrees (exec_hart_step board hid exec) next.
Proof.
  intros Hptw Hloads Hrelated Hhart Hcache Hbuf Hwait Hnone Hexec Hinteger.
  pose proof (exec_fetch_instr_preserves_icache _ _ _ _ _ _ _ _ _ _ _ Hexec) as Hic.
  rewrite Hcache in Hic. subst ic.
  destruct (exec_fetch_instr_sound board (board_to_platform_cfg board hid) (MasterHart hid)
    h exec sys (FetchOk len raw decoded tlb ∅) mid_exec Hptw Hloads Hrelated Hexec)
    as (txns & mid_sys & source_out & Hfetch & Hout & Hbus & Hmid).
  inversion Hout as [len' raw' decoded' tlb' ic' source_ic|]; subst source_out.
  assert (Hfind : esys_harts exec !! hid = Some h) by
    (now rewrite (runner_harts_agree _ _ Hrelated)).
  assert (Htime : clint_mtime (esys_clint exec) = clint_mtime (sys_clint sys)) by
    (now rewrite (runner_clint_agrees _ _ Hrelated)).
  unfold exec_hart_step, exec_hart_step_with_wfi_exit.
  rewrite Hfind, Hbuf, Hwait, (runner_interrupt_inputs_agree _ _ _ _ Hrelated), Htime, Hnone, Hexec.
  destruct decoded as [instruction|].
  2: { eapply runner_bus_clear_commit_agrees; [exact Hhart | | exact Hbus | exact Hmid |].
       - runner_integer_source_rule board Hfetch; (eapply (StepUsing_IllegalInstr _ HartEvent (fun _ ev => ev)); [exact Hwait | exact Hnone | exact Hfetch]).
       - runner_integer_clear_cache. }
  destruct instruction; cbn [runner_integer_decode] in Hinteger; try contradiction.
  all: eapply runner_bus_clear_commit_agrees; [exact Hhart | | exact Hbus | exact Hmid |].
  all: try solve [
    runner_integer_source_rule board Hfetch;
    first [
      exact (StepUsing_UpperImm _ HartEvent (fun _ ev => ev) _ _ _ h txns len raw tlb source_ic _ _
        false Hwait Hnone Hfetch)
    | exact (StepUsing_UpperImm _ HartEvent (fun _ ev => ev) _ _ _ h txns len raw tlb source_ic _ _
        true Hwait Hnone Hfetch)
    | (eapply (StepUsing_Jump _ HartEvent (fun _ ev => ev)); [exact Hwait | exact Hnone | exact Hfetch |];
       left; eexists; split; reflexivity)
    | (eapply (StepUsing_Jump _ HartEvent (fun _ ev => ev)); [exact Hwait | exact Hnone | exact Hfetch |];
       right; eexists _, _; split; reflexivity)
    | eapply (StepUsing_Branch _ HartEvent (fun _ ev => ev)); [exact Hwait | exact Hnone | exact Hfetch]
    | (eapply (StepUsing_IntALU _ HartEvent (fun _ ev => ev)); [exact Hwait | exact Hnone | exact Hfetch |];
       runner_integer_alu_witness)
    ] ].
  all: runner_integer_clear_cache.
Qed.
