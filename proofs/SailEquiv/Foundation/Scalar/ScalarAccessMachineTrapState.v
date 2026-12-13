(** * Full architectural state at a clocked nondelegated scalar trap *)
From Stdlib Require Import ZArith Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv EcallEbreakEquiv IrqEquivTrapBoundary
  IrqEquivMtiFullState WfiEquiv_EntryMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem scalar_machine_trap_clock_R_hart h s s_handler code addr :
  let body := trap_body_hart h false code addr in
  let source := apply_trap h false code addr in
  let dest := hart_pc source in
  let committed := interrupt_try_step_state (put_sail_nextpc s_handler dest) in
  R_hart h s ->
  hart_wait h = false ->
  (negb (bool_decide (hart_priv h = PrivM)) &&
    bv_bit (csr_medeleg (hart_csr h)) (Z.to_N code))%bool = false ->
  s_handler = sync_write_state s (sail_pc s) (Z_to_bv 6 code) addr ->
  R_privilege source s_handler ->
  ST.register_lookup sail_mstatus_reg s_handler = csr_mstatus (hart_csr source) ->
  ST.register_lookup sail_mcause_reg s_handler = csr_mcause (hart_csr source) ->
  ST.register_lookup sail_mepc_reg s_handler = csr_mepc (hart_csr source) ->
  ST.register_lookup sail_mtval_reg s_handler = csr_mtval (hart_csr source) ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) committed)
    (ST.register_lookup sail_priv_reg committed) = ('b"0") ->
  R_hart source (tick_clock_state committed).
Proof.
  intros body source dest committed Hrel Hwait Hnondeleg Hhandler Hprivs Hstatus Hcause Hepc Hval Hclock.
  assert (Hsource : source = tick_waiting_hart body).
  { unfold source, body, apply_trap, trap_body_hart, tick_waiting_hart.
    destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) false code addr) as [[p pc] cs].
    now rewrite Hwait. }
  assert (Hcontrol : hart_pc source = hart_pc body /\ hart_priv source = hart_priv body).
  { unfold source, body, apply_trap, trap_body_hart.
    destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) false code addr) as [[p pc] cs].
    split; reflexivity. }
  destruct Hcontrol as [Hdest Hmode].
  assert (Hcsrs :
    csr_mstatus (hart_csr source) = csr_mstatus (hart_csr body) /\
    csr_mcause (hart_csr source) = csr_mcause (hart_csr body) /\
    csr_mepc (hart_csr source) = csr_mepc (hart_csr body) /\
    csr_mtval (hart_csr source) = csr_mtval (hart_csr body)).
  { rewrite Hsource. unfold tick_waiting_hart, bump_counters, bump_counters_with.
    repeat split; reflexivity. }
  destruct Hcsrs as (Hms & Hmc & Hme & Hmt).
  assert (Hrel_pc : R_hart body (put_sail_pc s_handler dest)).
  { unfold body. eapply R_hart_trap_body_with_cause_nondelegated with (s := s); try eassumption.
    - rewrite sail_pc_put_pc. exact Hdest.
    - rewrite put_sail_pc_lookup_other by discriminate.
      change (ST.register_lookup sail_priv_reg_eb s_handler =
        sail_privilege_of (hart_priv source)) in Hprivs.
      now rewrite Hprivs, Hmode.
    - rewrite put_sail_pc_lookup_other by discriminate. now rewrite Hstatus, Hms.
    - rewrite put_sail_pc_lookup_other by discriminate. now rewrite Hepc, Hme.
    - rewrite put_sail_pc_lookup_other by discriminate. now rewrite Hcause, Hmc.
    - rewrite put_sail_pc_lookup_other by discriminate. now rewrite Hval, Hmt.
    - intros r H1 H2 H3 H4 H5 H6 H7 H8.
      rewrite put_sail_pc_lookup_other by exact H8.
      rewrite Hhandler. now apply sync_write_state_frame. }
  rewrite Hsource. apply R_hart_waiting_tick; [|exact Hclock].
  unfold committed. now apply R_hart_nonretiring_pc_commit.
Qed.
