From Stdlib Require Import List ZArith Lia Bool NArith.
From stdpp Require Import decidable bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate.

Open Scope Z_scope.

(* Non-quiescent machine-mode interrupt selection.

   This file advances [SailIrqUpdate] from the empty-[mie] case to a
   machine-timer-only pending set.  It keeps the selection/dispatch layer
   separate from trap entry: nothing here writes [mepc], [mcause], [mtval],
   [mstatus], or the PC.  The Sail side runs the generated [getPendingSet]
   and [dispatchInterrupt]; the handwritten side runs
   [select_pending_interrupt].  The two are related by an explicit pending
   word and privilege-state relation, and both are proved to pick the
   machine timer interrupt. *)

(* ------------------------------------------------------------------ *)
(* Bit-level helpers for the handwritten priority arbiter.            *)
(* ------------------------------------------------------------------ *)

Lemma word64_modulus : bv_modulus 64 = 2^64.
Proof. vm_compute. reflexivity. Qed.

Lemma bv_bit_and_64 (a b : word64) (i : N) :
  bv_bit (bv_and a b) i = andb (bv_bit a i) (bv_bit b i).
Proof.
  unfold bv_bit. rewrite bv_and_unsigned, Z.land_spec. reflexivity.
Qed.

Lemma bv_bit_or_64 (a b : word64) (i : N) :
  bv_bit (bv_or a b) i = orb (bv_bit a i) (bv_bit b i).
Proof.
  unfold bv_bit. rewrite bv_or_unsigned, Z.lor_spec. reflexivity.
Qed.

Lemma bv_bit_not_64 (a : word64) (i : N) (Hi : (i < 64)%N) :
  bv_bit (bv_not a) i = negb (bv_bit a i).
Proof.
  unfold bv_bit. rewrite bv_not_unsigned. unfold bv_wrap.
  rewrite word64_modulus.
  rewrite Z.mod_pow2_bits_low with (n := 64) (m := Z.of_N i).
  - rewrite Z.lnot_spec by lia. reflexivity.
  - apply (proj1 (N2Z.inj_lt i 64)) in Hi. cbn in Hi. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Handwritten machine-timer selection.                                *)
(* ------------------------------------------------------------------ *)

Lemma pick_highest_irq_mti (mask : word64)
    (H11 : bv_bit mask 11 = false)
    (H3 : bv_bit mask 3 = false)
    (H7 : bv_bit mask 7 = true) :
  pick_highest_irq mask = Some IrqMTimer.
Proof.
  unfold pick_highest_irq. rewrite H11, H3, H7. reflexivity.
Qed.

Lemma select_pending_interrupt_mti cs irqs mtime
    (HMIE : bv_bit (csr_mstatus cs) mstatus_MIE_bit = true)
    (Hp11 : bv_bit (pending_interrupts cs irqs mtime) 11 = false)
    (Hp3 : bv_bit (pending_interrupts cs irqs mtime) 3 = false)
    (Hp7 : bv_bit (pending_interrupts cs irqs mtime) 7 = true)
    (Hd11 : bv_bit (csr_mideleg cs) 11 = false)
    (Hd3 : bv_bit (csr_mideleg cs) 3 = false)
    (Hd7 : bv_bit (csr_mideleg cs) 7 = false) :
  select_pending_interrupt cs PrivM irqs mtime = Some IrqMTimer.
Proof.
  unfold select_pending_interrupt.
  cbn beta iota.
  rewrite HMIE. cbn iota.
  erewrite pick_highest_irq_mti.
  reflexivity.
  - rewrite bv_bit_and_64.
    rewrite (bv_bit_not_64 (csr_mideleg cs) 11 ltac:(lia)).
    rewrite Hp11, Hd11. reflexivity.
  - rewrite bv_bit_and_64.
    rewrite (bv_bit_not_64 (csr_mideleg cs) 3 ltac:(lia)).
    rewrite Hp3, Hd3. reflexivity.
  - rewrite bv_bit_and_64.
    rewrite (bv_bit_not_64 (csr_mideleg cs) 7 ltac:(lia)).
    rewrite Hp7, Hd7. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Sail interrupt-bit accessors versus the handwritten bit predicate.  *)
(* ------------------------------------------------------------------ *)

Lemma sail_bit_one_unsigned : bv_unsigned (1 'b "1" : bv 1) = 1.
Proof. vm_compute. reflexivity. Qed.

Lemma testbit_conv (x : mword 64) (pos : Z) (Hpos : 0 <= pos) :
  (bv_unsigned x ≫ pos) mod 2 = 1 <->
  Z.testbit (bv_unsigned x) pos = true.
Proof.
  rewrite Z.testbit_true by lia.
  rewrite Z.shiftr_div_pow2 by lia.
  reflexivity.
Qed.

Lemma extract7_unsigned (x : mword 64) :
  bv_unsigned (bv_extract 7 1 x) = (bv_unsigned x ≫ 7) mod 2.
Proof. rewrite bv_extract_unsigned. reflexivity. Qed.

Lemma extract11_unsigned (x : mword 64) :
  bv_unsigned (bv_extract 11 1 x) = (bv_unsigned x ≫ 11) mod 2.
Proof. rewrite bv_extract_unsigned. reflexivity. Qed.

Lemma extract3_unsigned (x : mword 64) :
  bv_unsigned (bv_extract 3 1 x) = (bv_unsigned x ≫ 3) mod 2.
Proof. rewrite bv_extract_unsigned. reflexivity. Qed.

Lemma sail_bit7 (x : mword 64) :
  @eq_vec 1 (Sail._get_Minterrupts_MTI x) ('b"1") = bv_bit x 7.
Proof.
  unfold Sail._get_Minterrupts_MTI.
  unfold subrange_vec_dec.
  rewrite autocast_refl.
  unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl.
  unfold bv_bit.
  cbv [eq_vec MachineWord.MachineWord.eqb MachineWord.MachineWord.slice MachineWord.Z_idx].
  change (Z.to_N 7) with (7%N).
  change (Z.to_N (7 - 7 + 1)) with (1%N).
  change (Z.to_N 1) with (1%N).
  change (Z.of_N 7) with 7.
  apply eq_true_iff_eq.
  rewrite bool_decide_eq_true. split; intro H.
  - apply (proj1 (testbit_conv x 7 ltac:(lia))).
    apply bv_eq in H. rewrite extract7_unsigned in H.
    rewrite sail_bit_one_unsigned in H. exact H.
  - apply bv_eq. rewrite extract7_unsigned.
    rewrite sail_bit_one_unsigned.
    exact (proj2 (testbit_conv x 7 ltac:(lia)) H).
Qed.

Lemma sail_bit11 (x : mword 64) :
  @eq_vec 1 (Sail._get_Minterrupts_MEI x) ('b"1") = bv_bit x 11.
Proof.
  unfold Sail._get_Minterrupts_MEI.
  unfold subrange_vec_dec.
  rewrite autocast_refl.
  unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl.
  unfold bv_bit.
  cbv [eq_vec MachineWord.MachineWord.eqb MachineWord.MachineWord.slice MachineWord.Z_idx].
  change (Z.to_N 11) with (11%N).
  change (Z.to_N (11 - 11 + 1)) with (1%N).
  change (Z.to_N 1) with (1%N).
  change (Z.of_N 11) with 11.
  apply eq_true_iff_eq.
  rewrite bool_decide_eq_true. split; intro H.
  - apply (proj1 (testbit_conv x 11 ltac:(lia))).
    apply bv_eq in H. rewrite extract11_unsigned in H.
    rewrite sail_bit_one_unsigned in H. exact H.
  - apply bv_eq. rewrite extract11_unsigned.
    rewrite sail_bit_one_unsigned.
    exact (proj2 (testbit_conv x 11 ltac:(lia)) H).
Qed.

Lemma sail_bit3 (x : mword 64) :
  @eq_vec 1 (Sail._get_Minterrupts_MSI x) ('b"1") = bv_bit x 3.
Proof.
  unfold Sail._get_Minterrupts_MSI.
  unfold subrange_vec_dec.
  rewrite autocast_refl.
  unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl.
  unfold bv_bit.
  cbv [eq_vec MachineWord.MachineWord.eqb MachineWord.MachineWord.slice MachineWord.Z_idx].
  change (Z.to_N 3) with (3%N).
  change (Z.to_N (3 - 3 + 1)) with (1%N).
  change (Z.to_N 1) with (1%N).
  change (Z.of_N 3) with 3.
  apply eq_true_iff_eq.
  rewrite bool_decide_eq_true. split; intro H.
  - apply (proj1 (testbit_conv x 3 ltac:(lia))).
    apply bv_eq in H. rewrite extract3_unsigned in H.
    rewrite sail_bit_one_unsigned in H. exact H.
  - apply bv_eq. rewrite extract3_unsigned.
    rewrite sail_bit_one_unsigned.
    exact (proj2 (testbit_conv x 3 ltac:(lia)) H).
Qed.

(* An abstract non-quiescent machine-timer-only pending set, stated with the
   same bit accessors the generated Sail priority function uses. *)
Definition sail_mti_only (ip : mword 64) : Prop :=
  @eq_vec 1 (Sail._get_Minterrupts_MEI ip) ('b"1") = false /\
  @eq_vec 1 (Sail._get_Minterrupts_MSI ip) ('b"1") = false /\
  @eq_vec 1 (Sail._get_Minterrupts_MTI ip) ('b"1") = true.

Lemma findPendingInterrupt_mti (ip : mword 64)
    (Hmti : sail_mti_only ip) :
  Sail.findPendingInterrupt ip = Some ST.I_M_Timer.
Proof.
  destruct Hmti as (Hmei & Hmsi & Hmti).
  unfold Sail.findPendingInterrupt.
  cbn beta.
  replace (Sail.Mk_Minterrupts ip) with ip in * by reflexivity.
  rewrite Hmei, Hmsi, Hmti.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Actual generated Sail getPendingSet for a machine-mode MTI request. *)
(* ------------------------------------------------------------------ *)

Definition sail_r_mideleg : ST.register := ST.R_bitvector_64 ST.mideleg.
Definition sail_r_hideleg : ST.register := ST.R_bitvector_64 ST.hideleg.
Definition sail_r_mstatus : ST.register := ST.R_bitvector_64 ST.mstatus.

(* The machine-interrupt-enable latch expression of getPendingSet.  It
   reads mstatus and returns true exactly when MIE is set. *)
Lemma machine_mie_latch_runs fallback s MS
    (Hms : ST.register_lookup sail_r_mstatus s = MS)
    (HMIE : @eq_vec 1 (Sail._get_Mstatus_MIE MS) ('b"1") = true) :
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.or_boolM
       (ST.Defs.and_boolM
          (ST.returnM (Instances.generic_eq ST.Machine ST.Machine))
          (ST.Defs.bind (ST.Defs.read_reg sail_r_mstatus)
             (fun w => ST.returnM (@eq_vec 1 (Sail._get_Mstatus_MIE w) ('b"1")))))
       (ST.returnM (Instances.generic_neq ST.Machine ST.Machine)))
    s true s tr.
Proof.
  unfold ST.Defs.or_boolM.
  eapply bind_exists with (v := true) (s1 := s).
  { unfold ST.Defs.and_boolM.
    eapply bind_exists with (v := true) (s1 := s).
    { replace (Instances.generic_eq ST.Machine ST.Machine) with true
        by (vm_compute; reflexivity).
      apply return_runs. }
    cbn beta.
    eapply bind_exists with (v := ST.register_lookup sail_r_mstatus s) (s1 := s).
    { apply read_reg_runs. }
    cbn beta. rewrite Hms.
    rewrite HMIE. apply return_runs. }
  cbn beta iota. apply return_runs.
Qed.

(* For machine mode the supervisor and VS enable latches are false; both
   short-circuit before reading mstatus or vsstatus. *)
Lemma machine_sie_latch_runs fallback s :
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.or_boolM
       (ST.Defs.and_boolM
          (ST.returnM (Instances.generic_eq ST.Machine ST.Supervisor))
          (ST.Defs.bind (ST.Defs.read_reg sail_r_mstatus)
             (fun w => ST.returnM (@eq_vec 1 (Sail._get_Mstatus_SIE w) ('b"1")))))
       (ST.returnM (orb (Instances.generic_eq ST.Machine ST.User)
          (orb (Instances.generic_eq ST.Machine ST.VirtualSupervisor)
               (Instances.generic_eq ST.Machine ST.VirtualUser)))))
    s false s tr.
Proof.
  unfold ST.Defs.or_boolM.
  eapply bind_exists with (v := false) (s1 := s).
  { unfold ST.Defs.and_boolM.
    replace (Instances.generic_eq ST.Machine ST.Supervisor) with false
      by (vm_compute; reflexivity).
    apply return_runs. }
  cbn beta iota.
  replace (orb (Instances.generic_eq ST.Machine ST.User)
          (orb (Instances.generic_eq ST.Machine ST.VirtualSupervisor)
               (Instances.generic_eq ST.Machine ST.VirtualUser))) with false
    by (vm_compute; reflexivity).
  apply return_runs.
Qed.

Lemma machine_vsie_latch_runs fallback s :
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.or_boolM
       (ST.Defs.and_boolM
          (ST.returnM (Instances.generic_eq ST.Machine ST.VirtualSupervisor))
          (ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.vsstatus))
             (fun w => ST.returnM (@eq_vec 1 (Sail._get_Mstatus_SIE w) ('b"1")))))
       (ST.returnM (Instances.generic_eq ST.Machine ST.VirtualUser)))
    s false s tr.
Proof.
  unfold ST.Defs.or_boolM.
  eapply bind_exists with (v := false) (s1 := s).
  { unfold ST.Defs.and_boolM.
    replace (Instances.generic_eq ST.Machine ST.VirtualSupervisor) with false
      by (vm_compute; reflexivity).
    apply return_runs. }
  cbn beta iota.
  replace (Instances.generic_eq ST.Machine ST.VirtualUser) with false
    by (vm_compute; reflexivity).
  apply return_runs.
Qed.

(* Symbolic execution of the real [getPendingSet ST.Machine].  No branch is
   reduced by evaluating a whole run; each effect is discharged separately.
   The premises record the generated branches:
   - [mie] is non-zero, so the early None return is not taken;
   - the effective [mideleg] value is zero (no delegation);
   - the machine enable latch reads MIE = 1;
   - the masked pending set is [ipm] and is non-empty.
   The result is [Some (ipm, Machine)] with no state change. *)
Lemma getPendingSet_machine_mti_runs fallback s bS bH dH ip M MS ipm
    (HrunS : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_S) s bS s tr)
    (HrunH : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_H) s bH s tr)
    (HrunD : exists tr, sail_run (with_registers fallback)
       (if bS then ST.Defs.read_reg sail_r_mideleg else ST.returnM sail_zero64)
       s sail_zero64 s tr)
    (HrunHd : exists tr, sail_run (with_registers fallback)
       (if bH then ST.Defs.read_reg sail_r_hideleg else ST.returnM sail_zero64)
       s dH s tr)
    (HrunMip : exists tr, sail_run (with_registers fallback)
       (Sail.read_mip ST.IncludePlatformInterrupts) s ip s tr)
    (Hmie : ST.register_lookup r_mie s = M)
    (Hmieneq : @eq_vec 64 M sail_zero64 = false)
    (Hms : ST.register_lookup sail_r_mstatus s = MS)
    (HMIE : @eq_vec 1 (Sail._get_Mstatus_MIE MS) ('b"1") = true)
    (Hpm : and_vec (and_vec ip M) (not_vec sail_zero64) = ipm)
    (Hpmneq : neq_vec ipm sail_zero64 = true) :
  exists tr, sail_run (with_registers fallback) (Sail.getPendingSet ST.Machine)
    s (Some (ipm, ST.Machine)) s tr.
Proof.
  unfold Sail.getPendingSet.
  eapply bind_exists with (v := ST.register_lookup r_mie s) (s1 := s).
  { apply read_reg_runs. }
  cbn beta. rewrite Hmie.
  rewrite zeros64_eq.
  rewrite Hmieneq.
  cbn beta iota.
  eapply bind_exists with (v := bS) (s1 := s).
  { exact HrunS. }
  cbn beta.
  eapply bind_exists with (v := sail_zero64) (s1 := s).
  { exact HrunD. }
  cbn beta.
  eapply bind_exists with (v := bH) (s1 := s).
  { exact HrunH. }
  cbn beta.
  eapply bind_exists with (v := dH) (s1 := s).
  { exact HrunHd. }
  cbn beta.
  eapply bind_exists with (v := ip) (s1 := s).
  { exact HrunMip. }
  cbn beta.
  eapply bind_exists with (v := ST.register_lookup r_mie s) (s1 := s).
  { apply read_reg_runs. }
  cbn beta. rewrite Hmie.
  cbn beta iota.
  eapply bind_exists with (v := true) (s1 := s).
  { apply (machine_mie_latch_runs fallback s MS Hms HMIE). }
  cbn beta iota.
  eapply bind_exists with (v := false) (s1 := s).
  { apply machine_sie_latch_runs. }
  cbn beta iota.
  eapply bind_exists with (v := false) (s1 := s).
  { apply machine_vsie_latch_runs. }
  cbn beta iota.
  rewrite Hpm, Hpmneq.
  cbn beta iota. apply return_runs.
Qed.

Lemma dispatchInterrupt_mti_runs fallback s ipm
    (Hset : exists tr, sail_run (with_registers fallback)
       (Sail.getPendingSet ST.Machine) s (Some (ipm, ST.Machine)) s tr)
    (Hmti : sail_mti_only ipm) :
  exists tr, sail_run (with_registers fallback)
    (Sail.dispatchInterrupt ST.Machine) s
    (Some (ST.I_M_Timer, ST.Machine)) s tr.
Proof.
  unfold Sail.dispatchInterrupt.
  eapply bind_exists with (v := Some (ipm, ST.Machine)) (s1 := s).
  { exact Hset. }
  cbn beta iota.
  rewrite (findPendingInterrupt_mti ipm Hmti).
  apply return_runs.
Qed.

(* End-to-end selection on the generated Sail side: the real getPendingSet
   followed by dispatchInterrupt chooses the machine timer interrupt. *)
Theorem sail_machine_mti_dispatch_runs fallback s bS bH dH ip M MS ipm
    (HrunS : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_S) s bS s tr)
    (HrunH : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_H) s bH s tr)
    (HrunD : exists tr, sail_run (with_registers fallback)
       (if bS then ST.Defs.read_reg sail_r_mideleg else ST.returnM sail_zero64)
       s sail_zero64 s tr)
    (HrunHd : exists tr, sail_run (with_registers fallback)
       (if bH then ST.Defs.read_reg sail_r_hideleg else ST.returnM sail_zero64)
       s dH s tr)
    (HrunMip : exists tr, sail_run (with_registers fallback)
       (Sail.read_mip ST.IncludePlatformInterrupts) s ip s tr)
    (Hmie : ST.register_lookup r_mie s = M)
    (Hmieneq : @eq_vec 64 M sail_zero64 = false)
    (Hms : ST.register_lookup sail_r_mstatus s = MS)
    (HMIE : @eq_vec 1 (Sail._get_Mstatus_MIE MS) ('b"1") = true)
    (Hpm : and_vec (and_vec ip M) (not_vec sail_zero64) = ipm)
    (Hpmneq : neq_vec ipm sail_zero64 = true)
    (Hmti : sail_mti_only ipm) :
  exists tr, sail_run (with_registers fallback)
    (Sail.dispatchInterrupt ST.Machine) s
    (Some (ST.I_M_Timer, ST.Machine)) s tr.
Proof.
  apply dispatchInterrupt_mti_runs with (ipm := ipm).
  - apply getPendingSet_machine_mti_runs with
      (bS := bS) (bH := bH) (dH := dH) (ip := ip) (M := M) (MS := MS);
      assumption.
  - exact Hmti.
Qed.

(* ------------------------------------------------------------------ *)
(* Relation: the same non-quiescent MTI request selects MTI on both    *)
(* models.  This is selection only, not trap entry.                    *)
(* ------------------------------------------------------------------ *)

Theorem select_pending_interrupt_matches_sail_dispatch_mti
    cs irqs mtime fallback s bS bH dH ip M MS (ipm : mword 64)
    (Hpend : pending_interrupts cs irqs mtime = ipm)
    (HcsMIE : bv_bit (csr_mstatus cs) mstatus_MIE_bit = true)
    (Hdeleg11 : bv_bit (csr_mideleg cs) 11 = false)
    (Hdeleg3 : bv_bit (csr_mideleg cs) 3 = false)
    (Hdeleg7 : bv_bit (csr_mideleg cs) 7 = false)
    (HrunS : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_S) s bS s tr)
    (HrunH : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_H) s bH s tr)
    (HrunD : exists tr, sail_run (with_registers fallback)
       (if bS then ST.Defs.read_reg sail_r_mideleg else ST.returnM sail_zero64)
       s sail_zero64 s tr)
    (HrunHd : exists tr, sail_run (with_registers fallback)
       (if bH then ST.Defs.read_reg sail_r_hideleg else ST.returnM sail_zero64)
       s dH s tr)
    (HrunMip : exists tr, sail_run (with_registers fallback)
       (Sail.read_mip ST.IncludePlatformInterrupts) s ip s tr)
    (Hmie : ST.register_lookup r_mie s = M)
    (Hmieneq : @eq_vec 64 M sail_zero64 = false)
    (Hms : ST.register_lookup sail_r_mstatus s = MS)
    (HMIE : @eq_vec 1 (Sail._get_Mstatus_MIE MS) ('b"1") = true)
    (Hpm : and_vec (and_vec ip M) (not_vec sail_zero64) = ipm)
    (Hpmneq : neq_vec ipm sail_zero64 = true)
    (Hmti : sail_mti_only ipm) :
  select_pending_interrupt cs PrivM irqs mtime = Some IrqMTimer /\
  (exists tr, sail_run (with_registers fallback)
     (Sail.dispatchInterrupt ST.Machine) s
     (Some (ST.I_M_Timer, ST.Machine)) s tr).
Proof.
  split.
  - destruct Hmti as (Hmei & Hmsi & Hmti).
    apply select_pending_interrupt_mti with (irqs := irqs) (mtime := mtime).
    + exact HcsMIE.
    + rewrite Hpend. rewrite (sail_bit11 ipm) in Hmei. exact Hmei.
    + rewrite Hpend. rewrite (sail_bit3 ipm) in Hmsi. exact Hmsi.
    + rewrite Hpend. rewrite (sail_bit7 ipm) in Hmti. exact Hmti.
    + exact Hdeleg11.
    + exact Hdeleg3.
    + exact Hdeleg7.
  - apply sail_machine_mti_dispatch_runs with
      (bS := bS) (bH := bH) (dH := dH) (ip := ip) (M := M) (MS := MS)
      (ipm := ipm); assumption.
Qed.

Definition sail_interrupt_of i : ST.InterruptType :=
  match i with
  | IrqMExternal => ST.I_M_External
  | IrqMSoftware => ST.I_M_Software
  | IrqMTimer => ST.I_M_Timer
  | IrqSExternal => ST.I_S_External
  | IrqSSoftware => ST.I_S_Software
  | IrqSTimer => ST.I_S_Timer
  end.

Local Lemma irq_extract_bit (mask : word64) (i : N) :
  @eq_vec 1 (bv_extract i 1 mask) ('b"1") = bv_bit mask i.
Proof.
  unfold bv_bit. apply eq_true_iff_eq.
  rewrite eq_vec_true_iff. split; intro H.
  - apply (proj1 (testbit_conv mask (Z.of_N i) ltac:(lia))).
    apply bv_eq in H. rewrite bv_extract_unsigned in H.
    change (bv_modulus 1) with 2 in H.
    exact H.
  - apply bv_eq. rewrite bv_extract_unsigned.
    change (bv_modulus 1) with 2.
    exact (proj2 (testbit_conv mask (Z.of_N i) ltac:(lia)) H).
Qed.

Local Ltac solve_irq_field get n mask :=
  unfold get, subrange_vec_dec;
  rewrite autocast_refl;
  unfold to_word_idx;
  rewrite MachineWord.cast_idx_refl;
  exact (irq_extract_bit mask n).

Lemma sail_bit9 (x : word64) :
  @eq_vec 1 (Sail._get_Minterrupts_SEI x) ('b"1") = bv_bit x 9.
Proof. solve_irq_field Sail._get_Minterrupts_SEI (9%N) x. Qed.

Lemma sail_bit1 (x : word64) :
  @eq_vec 1 (Sail._get_Minterrupts_SSI x) ('b"1") = bv_bit x 1.
Proof. solve_irq_field Sail._get_Minterrupts_SSI (1%N) x. Qed.

Lemma sail_bit5 (x : word64) :
  @eq_vec 1 (Sail._get_Minterrupts_STI x) ('b"1") = bv_bit x 5.
Proof. solve_irq_field Sail._get_Minterrupts_STI (5%N) x. Qed.

Lemma sail_bit12 (x : word64) :
  @eq_vec 1 (Sail._get_Minterrupts_SGEI x) ('b"1") = bv_bit x 12.
Proof. solve_irq_field Sail._get_Minterrupts_SGEI (12%N) x. Qed.

Lemma sail_bit10 (x : word64) :
  @eq_vec 1 (Sail._get_Minterrupts_VSEI x) ('b"1") = bv_bit x 10.
Proof. solve_irq_field Sail._get_Minterrupts_VSEI (10%N) x. Qed.

Lemma sail_bit2 (x : word64) :
  @eq_vec 1 (Sail._get_Minterrupts_VSSI x) ('b"1") = bv_bit x 2.
Proof. solve_irq_field Sail._get_Minterrupts_VSSI (2%N) x. Qed.

Lemma sail_bit6 (x : word64) :
  @eq_vec 1 (Sail._get_Minterrupts_VSTI x) ('b"1") = bv_bit x 6.
Proof. solve_irq_field Sail._get_Minterrupts_VSTI (6%N) x. Qed.

Lemma sail_bit13 (x : word64) :
  @eq_vec 1 (Sail._get_Minterrupts_LCOFI x) ('b"1") = bv_bit x 13.
Proof. solve_irq_field Sail._get_Minterrupts_LCOFI (13%N) x. Qed.

(* On the configured non-H profile, both priority functions select the
   same standard interrupt from either privilege group's pending word. *)
Theorem sail_priority_matches_six_irqs (mask : word64) :
  bv_bit mask 12 = false ->
  bv_bit mask 10 = false ->
  bv_bit mask 2 = false ->
  bv_bit mask 6 = false ->
  bv_bit mask 13 = false ->
  Sail.findPendingInterrupt mask = option_map sail_interrupt_of (pick_highest_irq mask).
Proof.
  intros H12 H10 H2 H6 H13.
  unfold Sail.findPendingInterrupt, Sail.Mk_Minterrupts, pick_highest_irq.
  rewrite sail_bit11, sail_bit3, sail_bit7, sail_bit9, sail_bit1, sail_bit5.
  rewrite sail_bit12, sail_bit10, sail_bit2, sail_bit6, sail_bit13.
  cbn [MachineWord.Z_idx Z.to_N] in *.
  rewrite ?H12, ?H10, ?H2, ?H6, ?H13.
  destruct (bv_bit mask 11), (bv_bit mask 3), (bv_bit mask 7),
    (bv_bit mask 9), (bv_bit mask 1), (bv_bit mask 5); reflexivity.
Qed.

Definition six_irq_mask (mask : word64) : Prop :=
  forall k : N, k <> 1%N -> k <> 3%N -> k <> 5%N ->
    k <> 7%N -> k <> 9%N -> k <> 11%N -> bv_bit mask k = false.

Lemma six_irq_mask_zero_when_no_irq mask :
  six_irq_mask mask -> pick_highest_irq mask = None -> mask = Z_to_bv 64 0.
Proof.
  intros Hmask Hpick. unfold pick_highest_irq in Hpick.
  destruct (bv_bit mask 11) eqn:H11; try discriminate.
  destruct (bv_bit mask 3) eqn:H3; try discriminate.
  destruct (bv_bit mask 7) eqn:H7; try discriminate.
  destruct (bv_bit mask 9) eqn:H9; try discriminate.
  destruct (bv_bit mask 1) eqn:H1; try discriminate.
  destruct (bv_bit mask 5) eqn:H5; try discriminate.
  apply bv_eq. cbn. apply Z.bits_inj_iff'. intros k Hk.
  rewrite Z.testbit_0_l.
  replace k with (Z.of_N (Z.to_N k)) by now rewrite Z2N.id.
  change (bv_bit mask (Z.to_N k) = false).
  destruct (N.eq_dec (Z.to_N k) 1) as [-> | Hneq1]; [exact H1 |].
  destruct (N.eq_dec (Z.to_N k) 3) as [-> | Hneq3]; [exact H3 |].
  destruct (N.eq_dec (Z.to_N k) 5) as [-> | Hneq5]; [exact H5 |].
  destruct (N.eq_dec (Z.to_N k) 7) as [-> | Hneq7]; [exact H7 |].
  destruct (N.eq_dec (Z.to_N k) 9) as [-> | Hneq9]; [exact H9 |].
  destruct (N.eq_dec (Z.to_N k) 11) as [-> | Hneq11]; [exact H11 |].
  now apply Hmask.
Qed.

Lemma six_irq_mask_priority mask :
  six_irq_mask mask ->
  Sail.findPendingInterrupt mask = option_map sail_interrupt_of (pick_highest_irq mask).
Proof. intro H. apply sail_priority_matches_six_irqs; apply H; discriminate. Qed.

Lemma six_irq_nonzero_matches_pick mask :
  six_irq_mask mask ->
  @neq_vec 64 mask (Z_to_bv 64 0) =
    match pick_highest_irq mask with Some _ => true | None => false end.
Proof.
  intro Hmask. destruct (pick_highest_irq mask) as [irq |] eqn:Hpick.
  - unfold neq_vec. apply negb_true_iff, eq_vec_false_iff.
    intros ->. vm_compute in Hpick. discriminate.
  - rewrite (six_irq_mask_zero_when_no_irq mask Hmask Hpick). reflexivity.
Qed.

(* This is the final privilege-group choice in [Sail.getPendingSet] and
   the priority decode in [Sail.dispatchInterrupt] when H is disabled. *)
Theorem priority_groups_agree pm ps m_enabled s_enabled :
  six_irq_mask pm -> six_irq_mask ps ->
  (if m_enabled && @neq_vec 64 pm (Z_to_bv 64 0) then
      option_map (fun intr => (intr, ST.Machine)) (Sail.findPendingInterrupt pm)
   else if s_enabled && @neq_vec 64 ps (Z_to_bv 64 0) then
      option_map (fun intr => (intr, ST.Supervisor)) (Sail.findPendingInterrupt ps)
   else None) =
  match (if m_enabled then pick_highest_irq pm else None) with
  | Some i => Some (sail_interrupt_of i, ST.Machine)
  | None =>
      if s_enabled then option_map (fun i => (sail_interrupt_of i, ST.Supervisor))
        (pick_highest_irq ps)
      else None
  end.
Proof.
  intros Hm Hs.
  rewrite (six_irq_nonzero_matches_pick pm Hm), (six_irq_nonzero_matches_pick ps Hs).
  rewrite (six_irq_mask_priority pm Hm), (six_irq_mask_priority ps Hs).
  destruct m_enabled, s_enabled, (pick_highest_irq pm), (pick_highest_irq ps);
    reflexivity.
Qed.
