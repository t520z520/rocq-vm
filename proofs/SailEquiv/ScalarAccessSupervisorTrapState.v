(** * Full architectural state at a clocked delegated scalar trap *)
From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge PCBridge XRegBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv EcallEbreakEquiv IrqEquivTrapBoundary
  IrqEquivMtiFullState WfiEquiv_EntryMacro ScalarAccessSupervisorTrap.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Ltac scalar_supervisor_distinct_from_ordinal Hrange :=
  let E := fresh "E" in
  let Hreg := fresh "Hreg" in
  intro E; first [discriminate E |
    injection E as Hreg;
    apply (f_equal ST.num_of_register_bitvector_64) in Hreg;
    cbn [ST.num_of_register_bitvector_64] in Hreg;
    lia].

Theorem scalar_supervisor_trap_handler_R_hart h s s_handler code addr :
  let body := trap_body_hart h false code addr in
  R_hart h s ->
  hart_priv h <> PrivM ->
  bv_bit (csr_medeleg (hart_csr h)) (Z.to_N code) = true ->
  s_handler = supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) addr ->
  R_privilege body s_handler ->
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s_handler = csr_mstatus (hart_csr body) ->
  ST.register_lookup (ST.R_bitvector_64 ST.scause) s_handler = csr_scause (hart_csr body) ->
  ST.register_lookup (ST.R_bitvector_64 ST.sepc) s_handler = csr_sepc (hart_csr body) ->
  ST.register_lookup (ST.R_bitvector_64 ST.stval) s_handler = csr_stval (hart_csr body) ->
  R_hart body (put_sail_pc s_handler (hart_pc body)).
Proof.
  intros body Hrel Hnotm Hdeleg Hhandler Hpriv Hstatus Hcause Hepc Hval.
  assert (Hselected : (negb (bool_decide (hart_priv h = PrivM)) &&
      bv_bit (csr_medeleg (hart_csr h)) (Z.to_N code))%bool = true).
  { rewrite bool_decide_eq_false_2 by exact Hnotm. exact Hdeleg. }
  set (s_pc := put_sail_pc s_handler (hart_pc body)).
  assert (Hframe : forall r : ST.register,
    r <> ST.R_bitvector_64 ST.scause ->
    r <> ST.R_bitvector_64 ST.mstatus ->
    r <> ST.R_bitvector_64 ST.hstatus ->
    r <> ST.R_bitvector_64 ST.stval ->
    r <> ST.R_bitvector_64 ST.htval ->
    r <> ST.R_bitvector_64 ST.htinst ->
    r <> ST.R_bitvector_64 ST.sepc ->
    r <> ST.R_Privilege ST.cur_privilege ->
    r <> sail_pc_reg ->
    ST.register_lookup r s_pc = ST.register_lookup r s).
  { intros r Hsc Hms Hhs Hst Hht Hhi Hse Hpr Hpc.
    unfold s_pc. rewrite put_sail_pc_lookup_other by exact Hpc.
    rewrite Hhandler. now apply supervisor_sync_store_state_frame. }
  assert (Hpc_commit : R_pc body s_pc).
  { unfold R_pc, s_pc. rewrite sail_pc_put_pc. reflexivity. }
  assert (Hpriv_commit : R_privilege body s_pc).
  { unfold R_privilege, s_pc, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in *.
    rewrite put_sail_pc_lookup_other by discriminate. exact Hpriv. }
  assert (Hs_pc : s_pc = put_sail_pc s_handler (hart_pc body)) by reflexivity.
  clearbody s_pc.
  unfold body, trap_body_hart, take_trap in *.
  cbn beta zeta in *.
  rewrite Hselected in *.
  cbn [hart_csr] in *.
  destruct Hrel as
    [Hpc Hx _ Hmachine Hsuper Hextra Hcount Hinh Hf Hfcsr Hpmp Hwait Hboundary].
  constructor.
  - exact Hpc_commit.
  - intro r. change (read_xreg h r = sail_xread s_pc r).
    rewrite (Hx r). unfold sail_xread.
    destruct (sail_xreg r) as [x |] eqn:Hxreg; [|reflexivity].
    symmetry. apply (Hframe (ST.R_bitvector_64 x));
      pose proof (sail_xreg_ordinal_range r x Hxreg) as Hrange;
      scalar_supervisor_distinct_from_ordinal Hrange.
  - exact Hpriv_commit.
  - destruct Hmachine as [Hmisa Hms0 Hmie Hmideleg Hmedeleg Hmtvec Hmepc Hmcause Hmtval].
    constructor; try (rewrite Hframe by discriminate; assumption).
    rewrite Hs_pc, put_sail_pc_lookup_other by discriminate. exact Hstatus.
  - destruct Hsuper as [Hstvec Hsscratch Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg Hstimecmp].
    constructor; try (rewrite Hframe by discriminate; assumption).
    + rewrite Hs_pc, put_sail_pc_lookup_other by discriminate. exact Hepc.
    + rewrite Hs_pc, put_sail_pc_lookup_other by discriminate. exact Hcause.
    + rewrite Hs_pc, put_sail_pc_lookup_other by discriminate. exact Hval.
  - destruct Hextra.
    constructor; rewrite Hframe by discriminate; assumption.
  - destruct Hcount. constructor; rewrite Hframe by discriminate; assumption.
  - unfold R_counter_inhibit in *. rewrite Hframe by discriminate. exact Hinh.
  - intro r. change (hart_fregs h r = sail_fread s_pc r).
    rewrite (Hf r). unfold sail_fread.
    symmetry. apply (Hframe (ST.R_bitvector_64 (sail_freg r)));
      pose proof (sail_freg_num_range r) as Hrange;
      scalar_supervisor_distinct_from_ordinal Hrange.
  - unfold R_fcsr in *. rewrite Hframe by discriminate. exact Hfcsr.
  - destruct Hpmp as [Hcfg Haddr]. constructor; intro i.
    + unfold sail_pmpcfg_at. rewrite Hframe by discriminate. exact (Hcfg i).
    + unfold sail_pmpaddr_at. rewrite Hframe by discriminate. exact (Haddr i).
  - unfold R_wait, sail_hart_state in *. cbn [hart_wait].
    rewrite Hframe by discriminate. exact Hwait.
  - destruct Hboundary as [Hsbuf Htrig Hevents Help].
    constructor; [exact Hsbuf | | |]; rewrite Hframe by discriminate; assumption.
Qed.

Theorem scalar_supervisor_trap_clock_R_hart h s s_handler code addr :
  let body := trap_body_hart h false code addr in
  let source := apply_trap h false code addr in
  let dest := hart_pc source in
  let committed := interrupt_try_step_state (put_sail_nextpc s_handler dest) in
  R_hart h s ->
  hart_wait h = false ->
  hart_priv h <> PrivM ->
  bv_bit (csr_medeleg (hart_csr h)) (Z.to_N code) = true ->
  s_handler = supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) addr ->
  R_privilege source s_handler ->
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s_handler = csr_mstatus (hart_csr source) ->
  ST.register_lookup (ST.R_bitvector_64 ST.scause) s_handler = csr_scause (hart_csr source) ->
  ST.register_lookup (ST.R_bitvector_64 ST.sepc) s_handler = csr_sepc (hart_csr source) ->
  ST.register_lookup (ST.R_bitvector_64 ST.stval) s_handler = csr_stval (hart_csr source) ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) committed)
    (ST.register_lookup sail_priv_reg committed) = ('b"0") ->
  R_hart source (tick_clock_state committed).
Proof.
  intros body source dest committed Hrel Hwait Hnotm Hdeleg Hhandler Hpriv Hstatus Hcause Hepc Hval Hclock.
  assert (Hsource : source = tick_waiting_hart body).
  { unfold source, body, apply_trap, trap_body_hart, tick_waiting_hart.
    destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) false code addr) as [[p pc] cs].
    now rewrite Hwait. }
  assert (Hdest : dest = hart_pc body) by (unfold dest; rewrite Hsource; reflexivity).
  assert (Hrel_pc : R_hart body (put_sail_pc s_handler dest)).
  { rewrite Hdest. unfold body. eapply scalar_supervisor_trap_handler_R_hart; try eassumption.
    - rewrite Hsource in Hpriv. exact Hpriv.
    - rewrite Hsource in Hstatus. exact Hstatus.
    - rewrite Hsource in Hcause. exact Hcause.
    - rewrite Hsource in Hepc. exact Hepc.
    - rewrite Hsource in Hval. exact Hval. }
  rewrite Hsource. apply R_hart_waiting_tick; [|exact Hclock].
  unfold committed. now apply R_hart_nonretiring_pc_commit.
Qed.
