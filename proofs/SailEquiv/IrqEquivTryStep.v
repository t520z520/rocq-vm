(* Retirement-sampled MTI dispatch and active short circuit.

   The timer materialization/dispatch profile is evaluated on
   [sample_retirement_state s_irq], the state produced by try_step's
   retirement-sampling prelude (read privilege, should_inc_minstret, write
   minstret_increment).  Dispatch and the active MTI branch are derived from
   the sampled state's register reads and frame lemmas; no unrelated
   extension check is assumed.

   This is the sampled-state half of the try_step interruption shell.  The
   remaining trap-handler suffix is the explicit premise owned by the trap
   integration; this file does not duplicate TrapEquivRegisters' inner CSR
   writes. *)

From Stdlib Require Import List ZArith Lia Bool NArith.
From stdpp Require Import decidable bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn SailMacro
  SeqMacro StoreBuffer RamReadAdapter RamWriteAdapter SailPostlude SailIrqUpdate
  IrqEquivSelect IrqEquivTimer IrqEquivTimerDispatch IrqEquivTimerProfile
  IrqEquivActive ClockBridge PCBridge.
Open Scope Z_scope.

(* sample-state frames *)
Lemma sample_frame_mip s :
  ST.register_lookup r_mipt (sample_retirement_state s) = ST.register_lookup r_mipt s.
Proof. apply sample_retirement_lookup_other. reflexivity. Qed.
Lemma sample_frame_mie s :
  ST.register_lookup r_mie (sample_retirement_state s) = ST.register_lookup r_mie s.
Proof. apply sample_retirement_lookup_other. reflexivity. Qed.
Lemma sample_frame_mstatus s :
  ST.register_lookup sail_r_mstatus (sample_retirement_state s) =
  ST.register_lookup sail_r_mstatus s.
Proof. apply sample_retirement_lookup_other. reflexivity. Qed.
Lemma sample_frame_mideleg s :
  ST.register_lookup sail_r_mideleg (sample_retirement_state s) =
  ST.register_lookup sail_r_mideleg s.
Proof. apply sample_retirement_lookup_other. reflexivity. Qed.
Lemma sample_frame_misa s :
  ST.register_lookup sail_r_misa (sample_retirement_state s) =
  ST.register_lookup sail_r_misa s.
Proof. apply sample_retirement_lookup_other. reflexivity. Qed.
Lemma sample_frame_priv s :
  ST.register_lookup sail_priv_reg (sample_retirement_state s) =
  ST.register_lookup sail_priv_reg s.
Proof. apply sample_retirement_lookup_other. reflexivity. Qed.
Lemma sample_frame_meip s :
  ST.register_lookup r_sig_meip (sample_retirement_state s) =
  ST.register_lookup r_sig_meip s.
Proof. apply sample_retirement_lookup_other. reflexivity. Qed.

(* dispatch and active short circuit on the sampled post-update state *)
Lemma sampled_mti_dispatch_runs s_irq Misa M MS
    (Hmip_irq : ST.register_lookup r_mipt s_irq = sail_timer_word)
    (Hmisa : ST.register_lookup sail_r_misa s_irq = Misa)
    (HS : @eq_vec 1 (Sail._get_Misa_S Misa) ('b"1") = true)
    (Hmie : ST.register_lookup r_mie s_irq = M)
    (Hmie7 : bv_bit M 7 = true)
    (Hms : ST.register_lookup sail_r_mstatus s_irq = MS)
    (HMIE : @eq_vec 1 (Sail._get_Mstatus_MIE MS) ('b"1") = true)
    (Hmd : ST.register_lookup sail_r_mideleg s_irq = sail_zero64)
    (Hmeip_zero : ST.register_lookup r_sig_meip s_irq = ('b"0")) :
  exists (ipm : mword 64), exists trD,
    sail_run (with_registers reject_effects) (Sail.dispatchInterrupt ST.Machine)
      (sample_retirement_state s_irq)
      (Some (ST.I_M_Timer, ST.Machine))
      (sample_retirement_state s_irq) trD /\
    bv_bit ipm 7 = true /\ bv_bit ipm 11 = false /\ bv_bit ipm 3 = false.
Proof.
  set (samp := sample_retirement_state s_irq).
  assert (Hmip' : ST.register_lookup r_mipt samp = sail_timer_word).
  { unfold samp. rewrite sample_frame_mip. exact Hmip_irq. }
  assert (Hmisa' : ST.register_lookup sail_r_misa samp = Misa).
  { unfold samp. rewrite sample_frame_misa. exact Hmisa. }
  assert (Hmie' : ST.register_lookup r_mie samp = M).
  { unfold samp. rewrite sample_frame_mie. exact Hmie. }
  assert (Hms' : ST.register_lookup sail_r_mstatus samp = MS).
  { unfold samp. rewrite sample_frame_mstatus. exact Hms. }
  assert (Hmd' : ST.register_lookup sail_r_mideleg samp = sail_zero64).
  { unfold samp. rewrite sample_frame_mideleg. exact Hmd. }
  assert (Hmeip' : ST.register_lookup r_sig_meip samp = ('b"0")).
  { unfold samp. rewrite sample_frame_meip. exact Hmeip_zero. }
  destruct (Ext_S_true_runs reject_effects samp Misa Hmisa' HS) as [trS HrunS].
  destruct (Ext_H_false_runs reject_effects samp) as [trH HrunH].
  destruct (read_reg_runs reject_effects samp r_sig_meip) as [trMeip HrunMeip].
  destruct (sail_raw_seip_runs reject_effects samp true) as [seip [trSeip HrunSeip]].
  rewrite sail_raw_seip_eq in HrunSeip.
  destruct (read_reg_runs reject_effects samp r_sig_ssip) as [trSsip HrunSsip].
  destruct (raw_hideleg_runs reject_effects samp false) as [dH [trHd HrunHd]].
  assert (Hmeip0 : bv_bit (ST.register_lookup r_sig_meip samp) 0 = false).
  { rewrite Hmeip'. apply bv_bit_one_zero_0. }
  destruct (dispatch_after_timer_runs reject_effects samp true false M MS
    (ST.register_lookup r_sig_meip samp) seip (ST.register_lookup r_sig_ssip samp) dH
    Hmip' Hmeip0 (ex_intro _ trS HrunS) (ex_intro _ trH HrunH)
    (ex_intro _ trMeip HrunMeip) (ex_intro _ trSeip HrunSeip)
    (ex_intro _ trSsip HrunSsip) Hmie' Hmie7 Hms' HMIE Hmd'
    (ex_intro _ trHd HrunHd)) as [ipm [trD [Hdisp [Hipm7 [Hipm11 Hipm3]]]]].
  exists ipm, trD. split; [exact Hdisp|].
  split; [exact Hipm7|]. split; assumption.
Qed.

Lemma sampled_run_hart_active_mti_short_circuit
    base size s_irq ram step_no Misa M MS
    (Hmip_irq : ST.register_lookup r_mipt s_irq = sail_timer_word)
    (Hmisa : ST.register_lookup sail_r_misa s_irq = Misa)
    (HS : @eq_vec 1 (Sail._get_Misa_S Misa) ('b"1") = true)
    (Hmie : ST.register_lookup r_mie s_irq = M)
    (Hmie7 : bv_bit M 7 = true)
    (Hms : ST.register_lookup sail_r_mstatus s_irq = MS)
    (HMIE : @eq_vec 1 (Sail._get_Mstatus_MIE MS) ('b"1") = true)
    (Hmd : ST.register_lookup sail_r_mideleg s_irq = sail_zero64)
    (Hpriv : ST.register_lookup sail_priv_reg s_irq = ST.Machine)
    (Hmeip_zero : ST.register_lookup r_sig_meip s_irq = ('b"0")) :
  exists (ipm : mword 64), exists trA,
    sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
      (sample_retirement_state s_irq, ram)
      (ST.Step_Pending_Interrupt (ST.I_M_Timer, ST.Machine))
      (sample_retirement_state s_irq, ram) trA /\
    bv_bit ipm 7 = true /\ bv_bit ipm 11 = false /\ bv_bit ipm 3 = false.
Proof.
  destruct (sampled_mti_dispatch_runs s_irq Misa M MS Hmip_irq Hmisa HS Hmie Hmie7
    Hms HMIE Hmd Hmeip_zero) as [ipm [trD [Hdisp [Hipm7 [Hipm11 Hipm3]]]]].
  assert (Hpriv' : ST.register_lookup sail_priv_reg
      (sample_retirement_state s_irq) = ST.Machine).
  { rewrite sample_frame_priv. exact Hpriv. }
  pose proof (register_run_embeds_into_ram_reads base size ram _
    (Sail.dispatchInterrupt ST.Machine) (sample_retirement_state s_irq)
    (Some (ST.I_M_Timer, ST.Machine)) (sample_retirement_state s_irq)
    trD Hdisp) as HdispRam.
  pose proof HdispRam as HdispLookup.
  rewrite <- Hpriv' in HdispLookup.
  destruct (run_hart_active_pending_interrupt base size
    (sample_retirement_state s_irq) ram step_no
    ST.I_M_Timer (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq))
    (ex_intro _ trD HdispLookup)) as [trA Hactive].
  rewrite Hpriv' in Hactive.
  exists ipm, trA. split; [exact Hactive|].
  split; [exact Hipm7|]. split; assumption.
Qed.

