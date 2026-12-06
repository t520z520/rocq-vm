(** * Runner fetch preserves its I-cache and the source can evict its fill *)
From Stdlib Require Import ZArith.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart Decode FloatOps FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule.

Open Scope Z_scope.

Lemma exec_fetch_half_preserves_icache board cfg master cs tlb ic priv va exec
    word tlb' ic' exec' :
  exec_fetch_half board cfg master cs tlb ic priv va exec =
    (HalfOk word tlb' ic', exec') ->
  ic' = ic.
Proof.
  unfold exec_fetch_half.
  destruct (exec_translate board cfg master cs tlb priv AccFetch va exec) as [[pa next_tlb|exc] mid];
    [|discriminate].
  destruct (pmp_check (csr_pmp cs) priv pa W2 AccFetch); cbn [negb]; [|discriminate].
  destruct (pma_check_access cfg pa W2 AccFetch false false); [|discriminate].
  destruct (exec_bus_route board master (BusLoad pa W2 RFetch) mid) as [[data|] next];
    [now intros [= <- <- <- <-]|discriminate].
Qed.

Lemma exec_fetch_instr_preserves_icache board cfg master h exec len raw instruction tlb' ic' exec' :
  exec_fetch_instr board cfg master h exec = (FetchOk len raw instruction tlb' ic', exec') ->
  ic' = hart_icache h.
Proof.
  unfold exec_fetch_instr.
  destruct (bv_bit (hart_pc h) 0); [discriminate|].
  destruct (exec_fetch_half board cfg master (hart_csr h) (hart_tlb h) (hart_icache h)
    (hart_priv h) (hart_pc h) exec) as [[lo tlb1 ic1|exc bad tlb1] mid] eqn:Hlow;
    [|discriminate].
  pose proof (exec_fetch_half_preserves_icache _ _ _ _ _ _ _ _ _ _ _ _ _ Hlow) as Hic1.
  destruct (is_compressed lo).
  { intros [= <- <- <- <- <- <-]. exact Hic1. }
  destruct (exec_fetch_half board cfg master (hart_csr h) tlb1 ic1 (hart_priv h)
    (bv_add_Z (hart_pc h) 2) mid) as [[hi tlb2 ic2|exc bad tlb2] next] eqn:Hhigh;
    [|discriminate].
  intros [= <- <- <- <- <- <-].
  now rewrite (exec_fetch_half_preserves_icache _ _ _ _ _ _ _ _ _ _ _ _ _ Hhigh).
Qed.

Definition runner_source_put_hart (hid : nat) (h : HartState) (sys : SysState) : SysState :=
  BuildSysState (<[hid := h]> (sys_harts sys))
    (sys_rom sys) (sys_ram sys) (sys_clint sys)
    (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys).

Theorem sys_hart_icache_evict `{FloatOps} board hid sys h ic :
  sys_harts sys !! hid = Some h ->
  ic ⊆ hart_icache h ->
  sys_step board sys EvSilent (runner_source_put_hart hid (set_icache h ic) sys).
Proof.
  intros Hhart Hic. unfold runner_source_put_hart.
  eapply Sys_HartInternal; [exact Hhart|].
  unfold board_hart_step. destruct (vb_sail_profile board);
    now apply StepUsing_ICacheEvict.
Qed.

Corollary sys_hart_clear_icache `{FloatOps} board hid sys h :
  sys_harts sys !! hid = Some h ->
  sys_step board sys EvSilent (runner_source_put_hart hid (set_icache h ∅) sys).
Proof. intro Hhart. apply sys_hart_icache_evict; [exact Hhart|apply map_empty_subseteq]. Qed.

Theorem sys_hart_bus_then_clear_icache board hid sys bus_sys h h' txns :
  sys_harts sys !! hid = Some h ->
  board_hart_step board hid sys h (HBus txns) h' ->
  bus_txns_step (bus_route_step board (MasterHart hid)) txns sys bus_sys ->
  sys_silent_steps board sys (runner_source_put_hart hid (set_icache h' ∅) bus_sys).
Proof.
  intros Hhart Hstep Hbus.
  set (committed := runner_source_put_hart hid h' bus_sys).
  eapply SysSilentCons with (next := committed).
  - unfold committed, runner_source_put_hart.
    eapply Sys_HartBus; eassumption.
  - eapply SysSilentCons with (next := runner_source_put_hart hid (set_icache h' ∅) bus_sys).
    + pose proof (sys_hart_clear_icache board hid committed h'
        ltac:(unfold committed, runner_source_put_hart; apply lookup_insert_Some; left; auto)) as Hevict.
      unfold committed, runner_source_put_hart in Hevict. simpl in Hevict.
      rewrite insert_insert, decide_True in Hevict by reflexivity. exact Hevict.
    + constructor.
Qed.
