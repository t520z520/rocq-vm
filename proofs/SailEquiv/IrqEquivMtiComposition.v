From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacro
  PCBridge ClockBridge RamReadAdapter SailIrqUpdate MachineRegisterEquiv
  IrqEquivSelect IrqEquivTimer IrqEquivTimerDispatch IrqEquivTimerProfile
  IrqEquivActive IrqEquivTryStep IrqEquivTrapBoundary
  TrapEquivEntry TrapEquivRegisters TrapEquivProjection TrapEquivMtiRun.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Definition mti_post_update s := ST.register_set r_mip sail_timer_word s.

(* No pending word equality, extension-query result, or monadic run is
   assumed here. The VM's timer pin is supplied by its platform. *)
Record mti_boundary_profile (h : HartState) (s : ST.regstate) (irqs : IrqLines) : Prop := {
  mti_regs : R_machine_csrs (hart_csr h) s;
  mti_priv : R_privilege h s;
  mti_machine : hart_priv h = PrivM;
  mti_not_waiting : hart_wait h = false;
  mti_hart_active : ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt;
  mti_empty : hart_sbuf h = nil;
  mti_old_mip : ST.register_lookup r_mip s = sail_zero64;
  mti_sail_msip : access_vec_dec (ST.register_lookup r_msip s) 0 = ('b"0");
  mti_sig_msip : ST.register_lookup r_sig_msip s = ('b"0");
  mti_expiry : Sail.zopz0zIzJ_u (ST.register_lookup r_mtimecmp s)
    (ST.register_lookup r_mtime s) = true;
  mti_stce : Sail._get_MEnvcfg_STCE (ST.register_lookup r_menvcfg s) = ('b"0");
  mti_s_enabled : @eq_vec 1 (Sail._get_Misa_S (csr_misa (hart_csr h))) ('b"1") = true;
  mti_mie7 : bv_bit (csr_mie (hart_csr h)) 7 = true;
  mti_global_mie : bv_bit (csr_mstatus (hart_csr h)) mstatus_MIE_bit = true;
  mti_no_delegate : csr_mideleg (hart_csr h) = sail_zero64;
  mti_sig_meip : ST.register_lookup r_sig_meip s = ('b"0");
  mti_timer_pin : irq_mtip irqs = Sail.zopz0zIzJ_u (ST.register_lookup r_mtimecmp s)
    (ST.register_lookup r_mtime s);
  mti_no_meip : irq_meip irqs = false;
  mti_no_msip : irq_msip irqs = false;
}.

Theorem paired_mti_macro_from_inner_exact `{FloatOps} cfg irqs mtime h s ram
    base size step_no exit_wait s_trap dest tt_inner :
  mti_boundary_profile h s irqs ->
  let s_irq := mti_post_update s in
  let s_body := sample_retirement_state s_irq in
  let h' := apply_trap h true (interrupt_code IrqMTimer) (Z_to_bv 64 0) in
  sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Machine (ST.Interrupt ST.I_M_Timer) (sail_pc s_body))
    s_body dest s_trap tt_inner ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  dest = hart_pc h' ->
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram nil h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    s' = tick_clock_state (interrupt_try_step_state (put_sail_nextpc s_trap dest)) /\
    R_pc h' s' /\
    ST.register_lookup sail_minstret_reg s' = ST.register_lookup sail_minstret_reg s_trap /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s_trap) 1.
Proof.
  intros Hp s_irq s_body h' Hinner Hafter Hno_trigger Hdest.
  destruct Hp as [Hr Hv Hmach Hwait Hactive Hempty Hmip Hmsip Hsig Htimer Hstce
    HS Hmie7 HMIE Hdeleg Hmeip Hpin Hno_meip Hno_msip].
  pose proof (R_mc_misa _ _ Hr) as Hmisa.
  pose proof (R_mc_mie _ _ Hr) as Hmie.
  pose proof (R_mc_mstatus _ _ Hr) as Hms.
  assert (Hmstat : @eq_vec 1 (Sail._get_Mstatus_MIE (csr_mstatus (hart_csr h))) ('b"1") = true).
  { rewrite <- (sail_mstatus_MIE_agrees _ _ Hr) in HMIE.
    now rewrite Hms in HMIE. }
  assert (Hmd : ST.register_lookup sail_r_mideleg s = sail_zero64).
  { unfold sail_r_mideleg. now rewrite (R_mc_mideleg _ _ Hr). }
  assert (Hmeip' : ST.register_lookup r_sig_meip s_irq = ('b"0")).
  { unfold s_irq, mti_post_update. now rewrite register_lookup_set_other by reflexivity. }
  destruct (update_mip_timer_dispatch_profile (hart_csr h) irqs mtime reject_effects s
    (csr_misa (hart_csr h)) (csr_mie (hart_csr h)) (csr_mstatus (hart_csr h))
    Hmip Hmsip Hsig Htimer Hstce Hmisa HS Hmie Hmie7 Hms Hmstat Hmd Hmeip'
    HMIE Hpin Hmie7 Hno_meip Hno_msip
    ltac:(rewrite Hdeleg; reflexivity) ltac:(rewrite Hdeleg; reflexivity)
    ltac:(rewrite Hdeleg; reflexivity))
    as ((ip & ipm & tu & tr & td & Hu & _ ) & _ & Hselect).
  assert (Hpriv' : ST.register_lookup sail_priv_reg s_irq = ST.Machine).
  { unfold s_irq, mti_post_update. rewrite timer_frame_priv.
    change (ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine).
    unfold R_privilege in Hv. rewrite Hv, Hmach. reflexivity. }
  destruct (sampled_run_hart_active_mti_short_circuit base size s_irq ram step_no
    (csr_misa (hart_csr h)) (csr_mie (hart_csr h)) (csr_mstatus (hart_csr h))
    ltac:(unfold s_irq, mti_post_update; apply register_lookup_set_same)
    ltac:(unfold s_irq, mti_post_update; now rewrite timer_frame_misa) HS
    ltac:(unfold s_irq, mti_post_update; now rewrite timer_frame_mie) Hmie7
    ltac:(unfold s_irq, mti_post_update; now rewrite timer_frame_mstatus) Hmstat
    ltac:(unfold s_irq, mti_post_update; now rewrite timer_frame_mideleg)
    Hpriv' Hmeip') as (im & ta & Ha & _).
  assert (Hu_ram : sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      (Sail.update_mip tt) (s, ram) tt (s_irq, ram) tu).
  { apply (sail_run_embed (with_registers reject_effects)
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      (fun x => (x, ram))); [|exact Hu].
    intros T oc p answer q Hrun. destruct oc; cbn [with_registers reject_effects] in Hrun;
      try discriminate; inversion Hrun; reflexivity. }
  assert (Ha_ram : sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      (Sail.run_hart_active step_no) (s_body, ram)
      (ST.Step_Pending_Interrupt (ST.I_M_Timer, ST.Machine)) (s_body, ram) ta).
  { apply (sail_run_embed (registers_and_ram_reads base size)
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      (fun x => x)); [|exact Ha].
    intros T oc [p b] answer q Hrun. destruct oc; exact Hrun. }
  assert (Hactive' : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { unfold s_irq, mti_post_update. now rewrite register_lookup_set_other by reflexivity. }
  destruct (sail_macro_machine_interrupt_from_inner_exact (with_plain_ram_reads base size reject_effects)
    step_no exit_wait s ram s_irq s_trap ST.I_M_Timer dest tu ta tt_inner Hu_ram Hactive'
    Ha_ram Hinner Hafter Hno_trigger) as (s' & tout & Hsail & Hstate & Hpc & Hret & Htime).
  exists s', tout. split.
  - apply hart_seq_macro_step_mti_empty; [exact Hempty | exact Hwait | now rewrite Hmach].
  - exact (conj Hsail (conj Hstate (conj (eq_sym (eq_trans Hpc Hdest)) (conj Hret Htime)))).
Qed.

Theorem paired_mti_macro_from_inner `{FloatOps} cfg irqs mtime h s ram
    base size step_no exit_wait s_trap dest tt_inner :
  mti_boundary_profile h s irqs ->
  let s_irq := mti_post_update s in
  let s_body := sample_retirement_state s_irq in
  let h' := apply_trap h true (interrupt_code IrqMTimer) (Z_to_bv 64 0) in
  sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Machine (ST.Interrupt ST.I_M_Timer) (sail_pc s_body))
    s_body dest s_trap tt_inner ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None ->
  dest = hart_pc h' ->
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram nil h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    R_pc h' s' /\
    ST.register_lookup sail_minstret_reg s' = ST.register_lookup sail_minstret_reg s_trap /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s_trap) 1.
Proof.
  intros Hp s_irq s_body h' Hinner Hafter Hno_trigger Hdest.
  destruct (paired_mti_macro_from_inner_exact cfg irqs mtime h s ram
    base size step_no exit_wait s_trap dest tt_inner
    Hp Hinner Hafter Hno_trigger Hdest)
    as (s' & tr & Hhart & Hmacro & _ & Hrest).
  exists s', tr. auto.
Qed.

(* ------------------------------------------------------------------ *)
(* Projection helpers for the MTI trap post-state.                     *)
(* ------------------------------------------------------------------ *)

Lemma bv_bit_extract_gen (n i w : N) (x : bv n) (k : N) (Hk : (k < w)%N) :
  bv_bit (bv_extract i w x) k = bv_bit x (i + k)%N.
Proof.
  unfold bv_bit.
  rewrite bv_extract_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  rewrite Z.testbit_mod_pow2 by lia.
  assert (Hlt : (Z.of_N k <? Z.of_N w)%Z = true).
  { apply Z.ltb_lt. apply (proj1 (N2Z.inj_lt k w)). exact Hk. }
  rewrite Hlt, andb_true_l.
  rewrite Z.shiftr_spec by lia.
  rewrite N2Z.inj_add, Z.add_comm.
  reflexivity.
Qed.

Lemma bv1_eq_of_bit (x y : bv 1) :
  bv_bit x 0 = bv_bit y 0 -> x = y.
Proof.
  intros H. apply bv_eq.
  assert (Hx : bv_unsigned x = Z.b2z (bv_bit x 0)).
  { unfold bv_bit.
    pose proof (bv_unsigned_in_range 1 x) as Hr.
    change (bv_modulus 1) with 2 in Hr.
    assert (Hu : bv_unsigned x = 0 \/ bv_unsigned x = 1) by lia.
    destruct Hu as [Hu0 | Hu1]; rewrite Hu0 || rewrite Hu1; reflexivity. }
  assert (Hy : bv_unsigned y = Z.b2z (bv_bit y 0)).
  { unfold bv_bit.
    pose proof (bv_unsigned_in_range 1 y) as Hr.
    change (bv_modulus 1) with 2 in Hr.
    assert (Hu : bv_unsigned y = 0 \/ bv_unsigned y = 1) by lia.
    destruct Hu as [Hu0 | Hu1]; rewrite Hu0 || rewrite Hu1; reflexivity. }
  rewrite Hx, Hy, H. reflexivity.
Qed.

Lemma bv2_eq_of_bits (x y : bv 2) :
  bv_bit x 0 = bv_bit y 0 ->
  bv_bit x 1 = bv_bit y 1 ->
  x = y.
Proof.
  intros H0 H1. apply bv_eq.
  assert (Hx : bv_unsigned x = Z.b2z (bv_bit x 1) * 2 + Z.b2z (bv_bit x 0)).
  { unfold bv_bit. rewrite !Z.testbit_spec' by lia.
    pose proof (bv_unsigned_in_range 2 x) as Hr.
    change (bv_modulus 2) with 4 in Hr.
    assert (Hu : bv_unsigned x = 0 \/ bv_unsigned x = 1 \/
                 bv_unsigned x = 2 \/ bv_unsigned x = 3) by lia.
    destruct Hu as [Hu0|[Hu1|[Hu2|Hu3]]];
      rewrite Hu0 || rewrite Hu1 || rewrite Hu2 || rewrite Hu3; reflexivity. }
  assert (Hy : bv_unsigned y = Z.b2z (bv_bit y 1) * 2 + Z.b2z (bv_bit y 0)).
  { unfold bv_bit. rewrite !Z.testbit_spec' by lia.
    pose proof (bv_unsigned_in_range 2 y) as Hr.
    change (bv_modulus 2) with 4 in Hr.
    assert (Hu : bv_unsigned y = 0 \/ bv_unsigned y = 1 \/
                 bv_unsigned y = 2 \/ bv_unsigned y = 3) by lia.
    destruct Hu as [Hu0|[Hu1|[Hu2|Hu3]]];
      rewrite Hu0 || rewrite Hu1 || rewrite Hu2 || rewrite Hu3; reflexivity. }
  rewrite Hx, Hy, H0, H1. reflexivity.
Qed.

Lemma bv_bit_bool_to_bv (b : bool) : bv_bit (bool_to_bv 1 b) 0 = b.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma extract7_ignore63 (ms : word64) (b : bool) :
  bv_extract 7 1 (bv_set_bit ms 63 b) = bv_extract 7 1 ms.
Proof.
  apply bv1_eq_of_bit.
  rewrite bv_bit_extract_gen by lia.
  rewrite bv_bit_extract_gen by lia.
  replace (7 + 0)%N with 7%N by reflexivity.
  apply bv_set_bit_other64; try lia; try reflexivity.
Qed.

Lemma extract3_ignore63 (ms : word64) (b : bool) :
  bv_extract 3 1 (bv_set_bit ms 63 b) = bv_extract 3 1 ms.
Proof.
  apply bv1_eq_of_bit.
  rewrite bv_bit_extract_gen by lia.
  rewrite bv_bit_extract_gen by lia.
  replace (3 + 0)%N with 3%N by reflexivity.
  apply bv_set_bit_other64; try lia; try reflexivity.
Qed.

Lemma extract11_ignore63 (ms : word64) (b : bool) :
  bv_extract 11 2 (bv_set_bit ms 63 b) = bv_extract 11 2 ms.
Proof.
  apply bv2_eq_of_bits.
  - rewrite bv_bit_extract_gen by lia.
    rewrite bv_bit_extract_gen by lia.
    replace (11 + 0)%N with 11%N by reflexivity.
    apply bv_set_bit_other64; try lia; try reflexivity.
  - rewrite bv_bit_extract_gen by lia.
    rewrite bv_bit_extract_gen by lia.
    replace (11 + 1)%N with 12%N by reflexivity.
    apply bv_set_bit_other64; try lia; try reflexivity.
Qed.

Lemma mstatus_sync_sd_extract7 (ms : word64) :
  bv_extract 7 1 (mstatus_sync_sd ms) = bv_extract 7 1 ms.
Proof. unfold mstatus_sync_sd. apply extract7_ignore63. Qed.

Lemma mstatus_sync_sd_extract3 (ms : word64) :
  bv_extract 3 1 (mstatus_sync_sd ms) = bv_extract 3 1 ms.
Proof. unfold mstatus_sync_sd. apply extract3_ignore63. Qed.

Lemma mstatus_sync_sd_extract11 (ms : word64) :
  bv_extract 11 2 (mstatus_sync_sd ms) = bv_extract 11 2 ms.
Proof. unfold mstatus_sync_sd. apply extract11_ignore63. Qed.

Lemma set_field11_ignore7 (dst : word64) (src : bv 2) :
  bv_bit (bv_set_field dst 11 src) 7 = bv_bit dst 7.
Proof.
  unfold bv_bit, bv_set_field.
  rewrite Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  rewrite Z.testbit_mod_pow2 by lia.
  assert (H7 : (7 <? 64)%Z = true) by reflexivity.
  rewrite H7, andb_true_l.
  rewrite Z.lor_spec, Z.land_spec, Z.lnot_spec by lia.
  assert (Hmask : Z.testbit (Z.shiftl (Z.ones 2) 11) 7 = false)
    by (vm_compute; reflexivity).
  assert (Hsrc : Z.testbit (Z.shiftl (bv_unsigned src) 11) 7 = false).
  { apply Z.shiftl_spec_low. lia. }
  rewrite Hmask, Hsrc. cbn. rewrite andb_true_r, orb_false_r. reflexivity.
Qed.

Lemma set_field11_ignore3 (dst : word64) (src : bv 2) :
  bv_bit (bv_set_field dst 11 src) 3 = bv_bit dst 3.
Proof.
  unfold bv_bit, bv_set_field.
  rewrite Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  rewrite Z.testbit_mod_pow2 by lia.
  assert (H3 : (3 <? 64)%Z = true) by reflexivity.
  rewrite H3, andb_true_l.
  rewrite Z.lor_spec, Z.land_spec, Z.lnot_spec by lia.
  assert (Hmask : Z.testbit (Z.shiftl (Z.ones 2) 11) 3 = false)
    by (vm_compute; reflexivity).
  assert (Hsrc : Z.testbit (Z.shiftl (bv_unsigned src) 11) 3 = false).
  { apply Z.shiftl_spec_low. lia. }
  rewrite Hmask, Hsrc. cbn. rewrite andb_true_r, orb_false_r. reflexivity.
Qed.

Lemma extract7_ignore_field11 (ms : word64) (src : bv 2) :
  bv_extract 7 1 (bv_set_field ms 11 src) = bv_extract 7 1 ms.
Proof.
  apply bv1_eq_of_bit.
  rewrite bv_bit_extract_gen by lia.
  rewrite bv_bit_extract_gen by lia.
  replace (7 + 0)%N with 7%N by reflexivity.
  apply set_field11_ignore7.
Qed.

Lemma extract3_ignore_field11 (ms : word64) (src : bv 2) :
  bv_extract 3 1 (bv_set_field ms 11 src) = bv_extract 3 1 ms.
Proof.
  apply bv1_eq_of_bit.
  rewrite bv_bit_extract_gen by lia.
  rewrite bv_bit_extract_gen by lia.
  replace (3 + 0)%N with 3%N by reflexivity.
  apply set_field11_ignore3.
Qed.

Lemma set_field11_bit11 (dst : word64) (src : bv 2) :
  bv_bit (bv_set_field dst 11 src) 11 = bv_bit src 0.
Proof.
  unfold bv_bit, bv_set_field.
  rewrite Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  rewrite Z.testbit_mod_pow2 by lia.
  assert (H11 : (11 <? 64)%Z = true) by reflexivity.
  rewrite H11, andb_true_l.
  rewrite Z.lor_spec, Z.land_spec, Z.lnot_spec by lia.
  assert (Hmask : Z.testbit (Z.shiftl (Z.ones 2) 11) 11 = true)
    by (vm_compute; reflexivity).
  rewrite Hmask, andb_false_r, orb_false_l.
  rewrite (Z.shiftl_spec_high (bv_unsigned src) 11 11 ltac:(lia) ltac:(lia)).
  replace (11 - 11)%Z with 0 by lia.
  reflexivity.
Qed.

Lemma set_field11_bit12 (dst : word64) (src : bv 2) :
  bv_bit (bv_set_field dst 11 src) 12 = bv_bit src 1.
Proof.
  unfold bv_bit, bv_set_field.
  rewrite Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  rewrite Z.testbit_mod_pow2 by lia.
  assert (H12 : (12 <? 64)%Z = true) by reflexivity.
  rewrite H12, andb_true_l.
  rewrite Z.lor_spec, Z.land_spec, Z.lnot_spec by lia.
  assert (Hmask : Z.testbit (Z.shiftl (Z.ones 2) 11) 12 = true)
    by (vm_compute; reflexivity).
  rewrite Hmask, andb_false_r, orb_false_l.
  rewrite (Z.shiftl_spec_high (bv_unsigned src) 11 12 ltac:(lia) ltac:(lia)).
  replace (12 - 11)%Z with 1 by lia.
  reflexivity.
Qed.

Lemma extract11_set_field11 (dst : word64) (src : bv 2) :
  bv_extract 11 2 (bv_set_field dst 11 src) = src.
Proof.
  apply bv2_eq_of_bits.
  - rewrite bv_bit_extract_gen by lia.
    replace (11 + 0)%N with 11%N by reflexivity.
    apply set_field11_bit11.
  - rewrite bv_bit_extract_gen by lia.
    replace (11 + 1)%N with 12%N by reflexivity.
    apply set_field11_bit12.
Qed.

Lemma extract7_set7_bool (ms : word64) (b : bool) :
  bv_extract 7 1 (bv_set_bit ms 7 b) = bool_to_bv 1 b.
Proof.
  apply bv1_eq_of_bit.
  rewrite bv_bit_extract_gen by lia.
  replace (7 + 0)%N with 7%N by reflexivity.
  rewrite bv_bit_bool_to_bv.
  apply bv_set_bit_same64. lia.
Qed.

Lemma extract3_set3_bool (ms : word64) (b : bool) :
  bv_extract 3 1 (bv_set_bit ms 3 b) = bool_to_bv 1 b.
Proof.
  apply bv1_eq_of_bit.
  rewrite bv_bit_extract_gen by lia.
  replace (3 + 0)%N with 3%N by reflexivity.
  rewrite bv_bit_bool_to_bv.
  apply bv_set_bit_same64. lia.
Qed.

Lemma extract7_ignore3 (ms : word64) (b : bool) :
  bv_extract 7 1 (bv_set_bit ms 3 b) = bv_extract 7 1 ms.
Proof.
  apply bv1_eq_of_bit.
  rewrite bv_bit_extract_gen by lia.
  rewrite bv_bit_extract_gen by lia.
  replace (7 + 0)%N with 7%N by reflexivity.
  apply bv_set_bit_other64; try lia; try reflexivity.
Qed.

Lemma extract3_ignore7 (ms : word64) (b : bool) :
  bv_extract 3 1 (bv_set_bit ms 7 b) = bv_extract 3 1 ms.
Proof.
  apply bv1_eq_of_bit.
  rewrite bv_bit_extract_gen by lia.
  rewrite bv_bit_extract_gen by lia.
  replace (3 + 0)%N with 3%N by reflexivity.
  apply bv_set_bit_other64; try lia; try reflexivity.
Qed.

Lemma mstatus_post_fields h s pc
    (Hpriv : hart_priv h = PrivM)
    (Hms : ST.register_lookup mstatus_reg s = csr_mstatus (hart_csr h))
    (Hp : ST.register_lookup priv_reg s = sail_privilege_of (hart_priv h))
    (HMIEs : @eq_vec 1 (Sail._get_Mstatus_MIE (ST.register_lookup mstatus_reg s)) ('b"1") = true)
    (HMIEb : bv_bit (csr_mstatus (hart_csr h)) mstatus_MIE_bit = true) :
  bv_extract 7 1 (ST.register_lookup mstatus_reg (trap_machine_post_state s pc)) =
    bv_extract 7 1 (csr_mstatus
      (hart_csr (apply_trap h true (interrupt_code IrqMTimer) (Z_to_bv 64 0)))) /\
  bv_extract 3 1 (ST.register_lookup mstatus_reg (trap_machine_post_state s pc)) =
    bv_extract 3 1 (csr_mstatus
      (hart_csr (apply_trap h true (interrupt_code IrqMTimer) (Z_to_bv 64 0)))) /\
  bv_extract 11 2 (ST.register_lookup mstatus_reg (trap_machine_post_state s pc)) =
    bv_extract 11 2 (csr_mstatus
      (hart_csr (apply_trap h true (interrupt_code IrqMTimer) (Z_to_bv 64 0)))).
Proof.
  intros.
  apply eq_vec_true_iff in HMIEs.
  set (h' := apply_trap h true (interrupt_code IrqMTimer) (Z_to_bv 64 0)).
  fold h'.
  assert (Hh'ms : csr_mstatus (hart_csr h') =
    mstatus_sync_sd
      (bv_set_field
        (bv_set_bit
          (bv_set_bit (csr_mstatus (hart_csr h)) mstatus_MPIE_bit
            (bv_bit (csr_mstatus (hart_csr h)) mstatus_MIE_bit))
          mstatus_MIE_bit false)
        mstatus_MPP_lo (priv_to_bv (hart_priv h)))).
  { unfold h'. unfold apply_trap, take_trap. rewrite Hpriv. cbn. reflexivity. }
  assert (Hms' : ST.register_lookup mstatus_reg (trap_machine_post_state s pc) =
    trap_post_mstatus s).
  { apply trap_machine_post_state_mstatus. }
  repeat split.
  - rewrite Hms'.
    rewrite trap_post_mstatus_MPIE.
    rewrite HMIEs.
    rewrite Hh'ms.
    rewrite mstatus_sync_sd_extract7.
    rewrite extract7_ignore_field11.
    rewrite extract7_ignore3.
    rewrite extract7_set7_bool.
    rewrite HMIEb.
    reflexivity.
  - rewrite Hms'.
    rewrite trap_post_mstatus_MIE.
    rewrite Hh'ms.
    rewrite mstatus_sync_sd_extract3.
    rewrite extract3_ignore_field11.
    rewrite extract3_set3_bool.
    reflexivity.
  - rewrite Hms'.
    rewrite trap_post_mstatus_MPP.
    rewrite Hp, Hpriv.
    rewrite Hh'ms.
    rewrite mstatus_sync_sd_extract11.
    rewrite extract11_set_field11.
    rewrite Hpriv.
    reflexivity.
Qed.

Theorem paired_mti_macro_exact `{FloatOps} cfg irqs mtime h s ram
    base size step_no exit_wait
    (Hp : mti_boundary_profile h s irqs)
    (Hpc : R_pc h s)
    (Hs_no_trigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None)
    (Hmtvec : bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
              bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1 \/
              tvec_addr (csr_mtvec (hart_csr h)) mcause_mti =
                Some (hart_pc (apply_trap h true (interrupt_code IrqMTimer)
                  (Z_to_bv 64 0))))
    (Hlegal : legalize_epc (hart_pc h) = hart_pc h) :
  let h' := apply_trap h true (interrupt_code IrqMTimer) (Z_to_bv 64 0) in
  let s_body := sample_retirement_state (mti_post_update s) in
  exists s' s_trap tr tr_writes,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram nil h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    s' = tick_clock_state (interrupt_try_step_state (put_sail_nextpc s_trap (hart_pc h'))) /\
    s_trap = trap_machine_post_state s_body (hart_pc h) /\
    sail_run (with_registers reject_effects)
      (trap_machine_write_fragment (hart_pc h)) s_body tt s_trap tr_writes /\
    R_pc h' s' /\
    ST.register_lookup sail_minstret_reg s' = ST.register_lookup sail_minstret_reg s_trap /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s_trap) 1 /\
    ST.register_lookup mcause_mti_reg s_trap = csr_mcause (hart_csr h') /\
    ST.register_lookup mtval_reg s_trap = csr_mtval (hart_csr h') /\
    ST.register_lookup priv_reg s_trap = sail_privilege_of (hart_priv h') /\
    bv_extract 7 1 (ST.register_lookup mstatus_reg s_trap) =
      bv_extract 7 1 (csr_mstatus (hart_csr h')) /\
    bv_extract 3 1 (ST.register_lookup mstatus_reg s_trap) =
      bv_extract 3 1 (csr_mstatus (hart_csr h')) /\
    bv_extract 11 2 (ST.register_lookup mstatus_reg s_trap) =
      bv_extract 11 2 (csr_mstatus (hart_csr h')) /\
    ST.register_lookup mepc_reg s_trap = csr_mepc (hart_csr h').
Proof.
  intros h' s_body.
  pose proof Hp as Hp_full.
  destruct Hp as [Hr Hv Hmach Hwait Hactive Hempty Hmip Hmsip Hsig Htimer Hstce
    HS Hmie7 HMIE Hdeleg Hmeip Hpin Hno_meip Hno_msip].
  set (s_irq := mti_post_update s).
  fold s_irq in s_body.
  assert (Hbody_mtvec :
    ST.register_lookup TrapEquivEntry.sail_mtvec_reg s_body = csr_mtvec (hart_csr h)).
  { unfold s_body, s_irq, mti_post_update.
    rewrite sample_retirement_lookup_other by reflexivity.
    rewrite register_lookup_set_other by reflexivity.
    apply (R_mc_mtvec _ _ Hr). }
  assert (Hbody_pc : sail_pc s_body = sail_pc s).
  { unfold s_body, s_irq, mti_post_update, sail_pc.
    rewrite sample_retirement_lookup_other by reflexivity.
    rewrite register_lookup_set_other by reflexivity.
    reflexivity. }
  assert (Hbody_active :
    ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt).
  { unfold s_body, s_irq, mti_post_update.
    rewrite sample_retirement_lookup_other by reflexivity.
    rewrite register_lookup_set_other by reflexivity.
    exact Hactive. }
  assert (Hbody_no_trigger :
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None).
  { unfold s_body, s_irq, mti_post_update.
    rewrite sample_retirement_lookup_other by reflexivity.
    rewrite register_lookup_set_other by reflexivity.
    exact Hs_no_trigger. }
  assert (Hbody_ms :
    ST.register_lookup mstatus_reg s_body = csr_mstatus (hart_csr h)).
  { unfold s_body, s_irq, mti_post_update, mstatus_reg.
    rewrite sample_retirement_lookup_other by reflexivity.
    rewrite register_lookup_set_other by reflexivity.
    apply (R_mc_mstatus _ _ Hr). }
  assert (Hbody_priv :
    ST.register_lookup priv_reg s_body = sail_privilege_of (hart_priv h)).
  { unfold s_body, s_irq, mti_post_update, priv_reg.
    rewrite sample_retirement_lookup_other by reflexivity.
    rewrite register_lookup_set_other by reflexivity.
    unfold R_privilege in Hv. exact Hv. }
  assert (Hmstat :
    @eq_vec 1 (Sail._get_Mstatus_MIE (csr_mstatus (hart_csr h))) ('b"1") = true).
  { rewrite <- (sail_mstatus_MIE_agrees _ _ Hr) in HMIE.
    now rewrite (R_mc_mstatus _ _ Hr) in HMIE. }
  assert (Htarget :
    tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg s_body) mcause_mti =
      Some (hart_pc h')).
  { rewrite Hbody_mtvec.
    destruct Hmtvec as [Hd | [Hv_mode | Ht]].
    - unfold h'. cbn [interrupt_code].
      apply (TrapEquivEntry.apply_trap_mti_direct_pc_agrees h
        (Z_to_bv 64 0) Hmach Hd).
    - unfold h'. cbn [interrupt_code].
      apply (TrapEquivEntry.apply_trap_mti_vectored_pc_agrees h
        (Z_to_bv 64 0) Hmach Hv_mode).
    - unfold h'. exact Ht. }
  destruct (TrapEquivMtiRun.sail_trap_handler_mti_run s_body (sail_pc s_body)
    (hart_pc h') Htarget) as (s_trap & tr_inner & Hinner & Hs_trap & Hfrag).
  assert (Hafter :
    ST.register_lookup SailPostlude.sail_hart_state_reg s_trap = ST.HART_ACTIVE tt).
  { rewrite Hs_trap. rewrite TrapEquivMtiRun.trap_machine_post_state_preserves_hart_state.
    exact Hbody_active. }
  assert (Hno_trigger_trap :
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_trap = None).
  { rewrite Hs_trap.
    rewrite TrapEquivMtiRun.trap_machine_post_state_preserves_trigger_index.
    exact Hbody_no_trigger. }
  destruct (paired_mti_macro_from_inner_exact cfg irqs mtime h s ram base size step_no
    exit_wait s_trap (hart_pc h') tr_inner Hp_full Hinner Hafter
    Hno_trigger_trap eq_refl)
    as (s' & tr & Hhart & Hsail & Hstate & Hpc' & Hret & Htime).
  assert (Hh'_mcause : csr_mcause (hart_csr h') = mcause_mti).
  { unfold h'. cbn [interrupt_code].
    apply TrapEquivEntry.apply_trap_mti_mcause. exact Hmach. }
  assert (Hh'_mtval : csr_mtval (hart_csr h') = Z_to_bv 64 0).
  { unfold h'. cbn [interrupt_code].
    apply TrapEquivProjection.apply_trap_machine_mtval. exact Hmach. }
  assert (Hh'_priv : hart_priv h' = PrivM).
  { unfold h'. cbn [interrupt_code].
    apply TrapEquivProjection.apply_trap_machine_priv. exact Hmach. }
  assert (Hh'_mepc : csr_mepc (hart_csr h') = hart_pc h).
  { unfold h'. cbn [interrupt_code].
    rewrite TrapEquivProjection.apply_trap_machine_mepc by exact Hmach.
    rewrite Hlegal. reflexivity. }
  assert (Hmstat_body :
    @eq_vec 1 (Sail._get_Mstatus_MIE (ST.register_lookup mstatus_reg s_body))
      ('b"1") = true).
  { rewrite Hbody_ms. exact Hmstat. }
  destruct (mstatus_post_fields h s_body (sail_pc s_body) Hmach Hbody_ms
    Hbody_priv Hmstat_body HMIE) as [Hms_MPIE [Hms_MIE Hms_MPP]].
  destruct Hfrag as [tr_writes Hfrag].
  exists s', s_trap, tr, tr_writes.
  repeat split.
  - exact Hhart.
  - exact Hsail.
  - exact Hstate.
  - rewrite Hs_trap, Hbody_pc. now rewrite Hpc.
  - rewrite Hbody_pc, <- Hpc in Hfrag. exact Hfrag.
  - exact Hpc'.
  - exact Hret.
  - exact Htime.
  - rewrite Hs_trap.
    rewrite TrapEquivMtiRun.trap_machine_post_state_mcause.
    symmetry. exact Hh'_mcause.
  - rewrite Hs_trap.
    rewrite TrapEquivMtiRun.trap_machine_post_state_mtval.
    rewrite Hh'_mtval.
    apply bv_eq. cbn. reflexivity.
  - rewrite Hs_trap.
    rewrite TrapEquivMtiRun.trap_machine_post_state_priv.
    unfold sail_privilege_of. rewrite Hh'_priv. reflexivity.
  - rewrite Hs_trap. exact Hms_MPIE.
  - rewrite Hs_trap. exact Hms_MIE.
  - rewrite Hs_trap. exact Hms_MPP.
  - rewrite Hs_trap.
    rewrite TrapEquivMtiRun.trap_machine_post_state_mepc.
    rewrite Hh'_mepc.
    rewrite Hbody_pc.
    symmetry. exact Hpc.
Qed.

Theorem paired_mti_macro `{FloatOps} cfg irqs mtime h s ram
    base size step_no exit_wait
    (Hp : mti_boundary_profile h s irqs)
    (Hpc : R_pc h s)
    (Hs_no_trigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None)
    (Hmtvec : bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
              bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1 \/
              tvec_addr (csr_mtvec (hart_csr h)) mcause_mti =
                Some (hart_pc (apply_trap h true (interrupt_code IrqMTimer)
                  (Z_to_bv 64 0))))
    (Hlegal : legalize_epc (hart_pc h) = hart_pc h) :
  let h' := apply_trap h true (interrupt_code IrqMTimer) (Z_to_bv 64 0) in
  exists s' s_trap tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram nil h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    R_pc h' s' /\
    ST.register_lookup sail_minstret_reg s' = ST.register_lookup sail_minstret_reg s_trap /\
    ST.register_lookup sail_mtime_reg s' = bv_add_Z (ST.register_lookup sail_mtime_reg s_trap) 1 /\
    ST.register_lookup mcause_mti_reg s_trap = csr_mcause (hart_csr h') /\
    ST.register_lookup mtval_reg s_trap = csr_mtval (hart_csr h') /\
    ST.register_lookup priv_reg s_trap = sail_privilege_of (hart_priv h') /\
    bv_extract 7 1 (ST.register_lookup mstatus_reg s_trap) =
      bv_extract 7 1 (csr_mstatus (hart_csr h')) /\
    bv_extract 3 1 (ST.register_lookup mstatus_reg s_trap) =
      bv_extract 3 1 (csr_mstatus (hart_csr h')) /\
    bv_extract 11 2 (ST.register_lookup mstatus_reg s_trap) =
      bv_extract 11 2 (csr_mstatus (hart_csr h')) /\
    ST.register_lookup mepc_reg s_trap = csr_mepc (hart_csr h').
Proof.
  intros h'.
  destruct (paired_mti_macro_exact cfg irqs mtime h s ram
    base size step_no exit_wait Hp Hpc Hs_no_trigger Hmtvec Hlegal)
    as (s' & s_trap & tr & tr_writes & Hhart & Hmacro & _ & _ & _ & Hrest).
  exists s', s_trap, tr. auto.
Qed.
