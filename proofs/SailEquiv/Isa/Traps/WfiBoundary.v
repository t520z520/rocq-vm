From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge PCBridge ClockBridge
  HartStateEquiv WfiEquiv PrivEquiv_MretSretMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

(* The architecturally visible relation describes active versus waiting.
   A scheduled WFI also needs the saved instruction and the fallthrough
   that Sail will commit when it wakes. *)
Definition R_wfi_boundary (h : HartState) (s : ST.regstate) : Prop :=
  hart_wait h = true ->
  exists info,
    sail_hart_state s = ST.HART_WAITING (ST.WAIT_WFI, info) /\
    ST.instr_info_instbits info = Z_to_bv 32 0x10500073 /\
    sail_nextpc s = bv_add_Z (hart_pc h) 4.

Lemma R_wfi_boundary_active h s :
  hart_wait h = false -> R_wfi_boundary h s.
Proof. unfold R_wfi_boundary. congruence. Qed.

Lemma R_wfi_boundary_tick h s :
  R_wfi_boundary h s -> R_wfi_boundary (tick_waiting_hart h) (tick_clock_state s).
Proof.
  intros Hrelation Hwait.
  destruct (Hrelation Hwait) as (info & Hstate & Hinsn & Hnext).
  exists info. split.
  - unfold sail_hart_state in *. rewrite tick_clock_lookup_other by reflexivity.
    exact Hstate.
  - split; [exact Hinsn |].
    unfold sail_nextpc in *. rewrite tick_clock_lookup_other by reflexivity.
    exact Hnext.
Qed.

Lemma R_wfi_boundary_entry cfg h s info len :
  cfg_wfi_is_nop cfg = false ->
  ST.instr_info_instbits info = Z_to_bv 32 0x10500073 ->
  sail_nextpc s = bv_add_Z (hart_pc h) 4 ->
  R_wfi_boundary (enter_wfi cfg h len) (tick_clock_state (sail_wfi_wait_state s info)).
Proof.
  intros Hnop Hinsn Hnext. unfold enter_wfi. rewrite Hnop.
  change (R_wfi_boundary (tick_waiting_hart (set_wait h true))
    (tick_clock_state (sail_wfi_wait_state s info))).
  apply R_wfi_boundary_tick. intros _.
  exists info. split; [apply sail_wfi_wait_state_hart |].
  split; [exact Hinsn |].
  unfold sail_nextpc, sail_wfi_wait_state in *.
  rewrite register_lookup_set_other by reflexivity. exact Hnext.
Qed.

(* This witnesses the missing hypothesis in R_hart: the saved fallthrough
   may be changed without affecting any of its architectural fields. *)
Theorem R_hart_allows_incorrect_wfi_fallthrough h s wrong_nextpc :
  R_hart h s -> hart_wait h = true ->
  wrong_nextpc <> bv_add_Z (hart_pc h) 4 ->
  R_hart h (put_sail_nextpc s wrong_nextpc) /\
  ~ R_wfi_boundary h (put_sail_nextpc s wrong_nextpc).
Proof.
  intros Hrel Hwait Hwrong. split.
  - now apply R_hart_put_sail_nextpc.
  - intro Hboundary.
    destruct (Hboundary Hwait) as (info & _ & _ & Hnext).
    rewrite sail_nextpc_put_nextpc in Hnext. contradiction.
Qed.
