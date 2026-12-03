(** * Full [R_hart] preservation for the canonical Bare ALU Sail endpoint

    This file packages the reusable part of Q10 around the explicit endpoint
    [bare_alu_sail_final] from [StepEquiv_AluState.v]:

    - a frame predicate listing exactly which registers the active ALU path
      may change;
    - the composed frame lemma for [bare_alu_sail_final];
    - the complete [R_hart] assembly from that frame plus the endpoint
      [R_pc]/[R_xregs]/[R_counters] conclusions already supplied by the
      caller;
    - the handwritten [retire_base_alu] projection facts.

    It deliberately does not reprove [try_step] or the fetch/decode path. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Hart CSR.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun XRegBridge PCBridge ClockBridge SailPostlude SailIrqUpdate
  MachineRegisterEquiv HartStateEquiv DecodedBaseALU ActiveOpImm
  StepEquiv_AluState CsrEquiv_PlainRw.

Module ST := sail_riscv_types.
Import ListNotations.
Open Scope Z_scope.

(** ** The changed-register frame

    The successful active ALU path can write only these buckets:

    - [PC] and [nextPC];
    - the destination GPR [xreg rd];
    - [mtime], [mcycle], [minstret] in the clock/retirement suffix;
    - the sampled retirement latch [minstret_increment];
    - the cleared event index [written_event_index];
    - [mip] in the quiescent [update_mip] prelude.

    Every other register is framed.  Keeping this as a record makes the
    disjointness obligations explicit at each use site. *)

Record alu_frame (rd : reg_id) (q : ST.register) : Prop := {
  af_pc : ST.register_beq q sail_pc_reg = false;
  af_nextpc : ST.register_beq q sail_nextpc_reg = false;
  af_xreg : forall x : ST.register_bitvector_64,
    sail_xreg rd = Some x ->
    ST.register_beq q (ST.R_bitvector_64 x) = false;
  af_mtime : ST.register_beq q sail_mtime_reg = false;
  af_mcycle : ST.register_beq q sail_mcycle_reg = false;
  af_minstret : ST.register_beq q sail_minstret_reg = false;
  af_latch : ST.register_beq q sail_minstret_increment_reg = false;
  af_event : ST.register_beq q sail_written_event_index_reg = false;
  af_mip : ST.register_beq q SailIrqUpdate.r_mip = false
}.

(** Constructor-bucket disjointness helpers.  They destruct the register
    tag once and leave a single nontrivial bucket case. *)

Lemma register_beq_bv64_false_of_not_bv64 q b :
  (forall b0 : ST.register_bitvector_64,
      q <> ST.R_bitvector_64 b0) ->
  ST.register_beq q (ST.R_bitvector_64 b) = false.
Proof.
  intro H. destruct q; cbn [ST.register_beq]; try reflexivity.
  exfalso. eapply (H _). reflexivity.
Qed.

Lemma register_beq_bool_false_of_not_bool q b :
  (forall b0 : ST.register_bool, q <> ST.R_bool b0) ->
  ST.register_beq q (ST.R_bool b) = false.
Proof.
  intro H. destruct q; cbn [ST.register_beq]; try reflexivity.
  exfalso. eapply (H _). reflexivity.
Qed.

Lemma register_beq_event_false_of_not_event q r :
  (forall r0 : ST.register_option_tuple__range_3_31_event_csr,
      q <> ST.R_option_tuple__range_3_31_event_csr r0) ->
  ST.register_beq q (ST.R_option_tuple__range_3_31_event_csr r) = false.
Proof.
  intro H. destruct q; cbn [ST.register_beq]; try reflexivity.
  exfalso. eapply (H _). reflexivity.
Qed.

(** A register whose tag is outside the three writable buckets is framed. *)

Lemma alu_frame_other rd q
    (Hb : forall b : ST.register_bitvector_64,
      q <> ST.R_bitvector_64 b)
    (Hbool : forall b : ST.register_bool, q <> ST.R_bool b)
    (Hevent : forall r : ST.register_option_tuple__range_3_31_event_csr,
      q <> ST.R_option_tuple__range_3_31_event_csr r) :
  alu_frame rd q.
Proof.
  constructor.
  - change (ST.register_beq q (ST.R_bitvector_64 ST.PC) = false).
    apply register_beq_bv64_false_of_not_bv64. exact Hb.
  - change (ST.register_beq q (ST.R_bitvector_64 ST.nextPC) = false).
    apply register_beq_bv64_false_of_not_bv64. exact Hb.
  - intros x Hx.
    apply register_beq_bv64_false_of_not_bv64. exact Hb.
  - change (ST.register_beq q (ST.R_bitvector_64 ST.mtime) = false).
    apply register_beq_bv64_false_of_not_bv64. exact Hb.
  - change (ST.register_beq q (ST.R_bitvector_64 ST.mcycle) = false).
    apply register_beq_bv64_false_of_not_bv64. exact Hb.
  - change (ST.register_beq q (ST.R_bitvector_64 ST.minstret) = false).
    apply register_beq_bv64_false_of_not_bv64. exact Hb.
  - change (ST.register_beq q (ST.R_bool ST.minstret_increment) = false).
    apply register_beq_bool_false_of_not_bool. exact Hbool.
  - change (ST.register_beq q
      (ST.R_option_tuple__range_3_31_event_csr ST.written_event_index) = false).
    apply register_beq_event_false_of_not_event. exact Hevent.
  - change (ST.register_beq q (ST.R_bitvector_64 ST.mip) = false).
    apply register_beq_bv64_false_of_not_bv64. exact Hb.
Qed.

(** Numeric exclusions for the [R_bitvector_64] bucket.  The concrete
    ordinals 18/19/57/58/87/91 are [PC], [nextPC], [mcycle], [minstret],
    [mip], and [mtime] respectively.  The x-registers occupy 20..50. *)

Record alu_bv64_ok (rd : reg_id) (b : ST.register_bitvector_64) : Prop := {
  abo_pc : ST.num_of_register_bitvector_64 b <> 18;
  abo_nextpc : ST.num_of_register_bitvector_64 b <> 19;
  abo_mtime : ST.num_of_register_bitvector_64 b <> 91;
  abo_mcycle : ST.num_of_register_bitvector_64 b <> 57;
  abo_minstret : ST.num_of_register_bitvector_64 b <> 58;
  abo_mip : ST.num_of_register_bitvector_64 b <> 87;
  abo_xreg : forall x : ST.register_bitvector_64,
    sail_xreg rd = Some x ->
    ST.num_of_register_bitvector_64 b <>
      ST.num_of_register_bitvector_64 x
}.

Ltac solve_abo rd :=
  constructor;
  [ cbn [ST.num_of_register_bitvector_64]; lia
  | cbn [ST.num_of_register_bitvector_64]; lia
  | cbn [ST.num_of_register_bitvector_64]; lia
  | cbn [ST.num_of_register_bitvector_64]; lia
  | cbn [ST.num_of_register_bitvector_64]; lia
  | cbn [ST.num_of_register_bitvector_64]; lia
  | intros x Hx;
    pose proof (sail_xreg_ordinal_range rd x Hx) as Hxr;
    cbn [ST.num_of_register_bitvector_64]; lia ].

Lemma alu_frame_bv64 rd b (H : alu_bv64_ok rd b) :
  alu_frame rd (ST.R_bitvector_64 b).
Proof.
  constructor.
  - change (ST.register_beq (ST.R_bitvector_64 b)
      (ST.R_bitvector_64 ST.PC) = false).
    apply register_bitvector_64_beq_false. exact (abo_pc _ _ H).
  - change (ST.register_beq (ST.R_bitvector_64 b)
      (ST.R_bitvector_64 ST.nextPC) = false).
    apply register_bitvector_64_beq_false. exact (abo_nextpc _ _ H).
  - intros x Hx.
    apply register_bitvector_64_beq_false. exact (abo_xreg _ _ H x Hx).
  - change (ST.register_beq (ST.R_bitvector_64 b)
      (ST.R_bitvector_64 ST.mtime) = false).
    apply register_bitvector_64_beq_false. exact (abo_mtime _ _ H).
  - change (ST.register_beq (ST.R_bitvector_64 b)
      (ST.R_bitvector_64 ST.mcycle) = false).
    apply register_bitvector_64_beq_false. exact (abo_mcycle _ _ H).
  - change (ST.register_beq (ST.R_bitvector_64 b)
      (ST.R_bitvector_64 ST.minstret) = false).
    apply register_bitvector_64_beq_false. exact (abo_minstret _ _ H).
  - change (ST.register_beq (ST.R_bitvector_64 b)
      (ST.R_bool ST.minstret_increment) = false).
    cbn [ST.register_beq]. reflexivity.
  - change (ST.register_beq (ST.R_bitvector_64 b)
      (ST.R_option_tuple__range_3_31_event_csr ST.written_event_index) = false).
    cbn [ST.register_beq]. reflexivity.
  - change (ST.register_beq (ST.R_bitvector_64 b)
      (ST.R_bitvector_64 ST.mip) = false).
    apply register_bitvector_64_beq_false. exact (abo_mip _ _ H).
Qed.

(** Floating-point register names sit in ordinals 96..127, disjoint from
    every bitvector-64 write above (and from the x-register window 20..50). *)

Lemma sail_freg_num_range (r : freg_id) :
  96 <= ST.num_of_register_bitvector_64 (sail_freg r) <= 127.
Proof.
  unfold sail_freg.
  pose proof (bv_unsigned_in_range 5 r) as Hr.
  change (0 <= bv_unsigned r < 32) in Hr.
  assert (Hlen : (Z.to_nat (bv_unsigned r) < length sail_freg_names)%nat).
  { change (length sail_freg_names) with 32%nat. lia. }
  assert (Hf : Forall
      (fun f => 96 <= ST.num_of_register_bitvector_64 f <= 127)
      sail_freg_names).
  { unfold sail_freg_names.
    repeat constructor; cbn [ST.num_of_register_bitvector_64]; lia. }
  rewrite Forall_forall in Hf.
  apply Hf. apply nth_In. exact Hlen.
Qed.

Lemma alu_frame_freg rd r :
  alu_frame rd (ST.R_bitvector_64 (sail_freg r)).
Proof.
  constructor.
  - change (ST.register_beq (ST.R_bitvector_64 (sail_freg r))
      (ST.R_bitvector_64 ST.PC) = false).
    apply register_bitvector_64_beq_false.
    pose proof (sail_freg_num_range r).
    change (ST.num_of_register_bitvector_64 ST.PC) with 18. lia.
  - change (ST.register_beq (ST.R_bitvector_64 (sail_freg r))
      (ST.R_bitvector_64 ST.nextPC) = false).
    apply register_bitvector_64_beq_false.
    pose proof (sail_freg_num_range r).
    change (ST.num_of_register_bitvector_64 ST.nextPC) with 19. lia.
  - intros x Hx.
    apply register_bitvector_64_beq_false.
    pose proof (sail_freg_num_range r).
    pose proof (sail_xreg_ordinal_range rd x Hx). lia.
  - change (ST.register_beq (ST.R_bitvector_64 (sail_freg r))
      (ST.R_bitvector_64 ST.mtime) = false).
    apply register_bitvector_64_beq_false.
    pose proof (sail_freg_num_range r).
    change (ST.num_of_register_bitvector_64 ST.mtime) with 91. lia.
  - change (ST.register_beq (ST.R_bitvector_64 (sail_freg r))
      (ST.R_bitvector_64 ST.mcycle) = false).
    apply register_bitvector_64_beq_false.
    pose proof (sail_freg_num_range r).
    change (ST.num_of_register_bitvector_64 ST.mcycle) with 57. lia.
  - change (ST.register_beq (ST.R_bitvector_64 (sail_freg r))
      (ST.R_bitvector_64 ST.minstret) = false).
    apply register_bitvector_64_beq_false.
    pose proof (sail_freg_num_range r).
    change (ST.num_of_register_bitvector_64 ST.minstret) with 58. lia.
  - change (ST.register_beq (ST.R_bitvector_64 (sail_freg r))
      (ST.R_bool ST.minstret_increment) = false).
    cbn [ST.register_beq]. reflexivity.
  - change (ST.register_beq (ST.R_bitvector_64 (sail_freg r))
      (ST.R_option_tuple__range_3_31_event_csr ST.written_event_index) = false).
    cbn [ST.register_beq]. reflexivity.
  - change (ST.register_beq (ST.R_bitvector_64 (sail_freg r))
      (ST.R_bitvector_64 ST.mip) = false).
    apply register_bitvector_64_beq_false.
    pose proof (sail_freg_num_range r).
    change (ST.num_of_register_bitvector_64 ST.mip) with 87. lia.
Qed.

(** ** Frame for the explicit endpoint *)

Lemma bare_alu_sail_final_frame q h s c rd
    (Hq : alu_frame rd q) :
  ST.register_lookup q (bare_alu_sail_final h s c rd) =
  ST.register_lookup q s.
Proof.
  apply bare_alu_sail_final_lookup_other.
  - exact (af_mtime _ _ Hq).
  - exact (af_mcycle _ _ Hq).
  - exact (af_event _ _ Hq).
  - exact (af_minstret _ _ Hq).
  - exact (af_pc _ _ Hq).
  - exact (af_nextpc _ _ Hq).
  - exact (af_latch _ _ Hq).
  - exact (af_mip _ _ Hq).
  - exact (af_xreg _ _ Hq).
Qed.

(** ** Handwritten retirement projections *)

Lemma retire_base_alu_priv h c rd tlb ic len :
  hart_priv (retire_base_alu h c rd tlb ic len) = hart_priv h.
Proof.
  unfold retire_base_alu, retire_to, set_csr, set_pc, set_icache, set_tlb,
    write_xreg.
  destruct (decidable.bool_decide (bv_unsigned rd = 0)); cbn; reflexivity.
Qed.

Lemma retire_base_alu_fregs h c rd tlb ic len :
  hart_fregs (retire_base_alu h c rd tlb ic len) = hart_fregs h.
Proof.
  unfold retire_base_alu, retire_to, set_csr, set_pc, set_icache, set_tlb,
    write_xreg.
  destruct (decidable.bool_decide (bv_unsigned rd = 0)); cbn; reflexivity.
Qed.

Lemma retire_base_alu_wait h c rd tlb ic len :
  hart_wait (retire_base_alu h c rd tlb ic len) = hart_wait h.
Proof.
  unfold retire_base_alu, retire_to, set_csr, set_pc, set_icache, set_tlb,
    write_xreg.
  destruct (decidable.bool_decide (bv_unsigned rd = 0)); cbn; reflexivity.
Qed.

Lemma retire_base_alu_sbuf h c rd tlb ic len :
  hart_sbuf (retire_base_alu h c rd tlb ic len) = hart_sbuf h.
Proof.
  unfold retire_base_alu, retire_to, set_csr, set_pc, set_icache, set_tlb,
    write_xreg.
  destruct (decidable.bool_decide (bv_unsigned rd = 0)); cbn; reflexivity.
Qed.

Lemma retire_base_alu_csr h c rd tlb ic len :
  hart_csr (retire_base_alu h c rd tlb ic len) =
  bump_counters true (hart_csr h).
Proof.
  unfold retire_base_alu, retire_to, set_csr, set_pc, set_icache, set_tlb,
    write_xreg.
  destruct (decidable.bool_decide (bv_unsigned rd = 0)); cbn; reflexivity.
Qed.

(** ** Full [R_hart] assembly for [bare_alu_sail_final] *)

Local Ltac undo_bump_projection :=
  lazymatch goal with
  | |- context[?project (bump_counters true ?cs)] =>
      change (project (bump_counters true cs)) with (project cs)
  end.

Theorem R_hart_bare_alu_sail_final h s h' c rd
    (Hh : R_hart h s)
    (Hhcsr : hart_csr h' = bump_counters true (hart_csr h))
    (Hhpriv : hart_priv h' = hart_priv h)
    (Hhfregs : hart_fregs h' = hart_fregs h)
    (Hhwait : hart_wait h' = hart_wait h)
    (Hhsbuf : hart_sbuf h' = hart_sbuf h)
    (Hpc : R_pc h' (bare_alu_sail_final h s c rd))
    (Hxregs : R_xregs h' (bare_alu_sail_final h s c rd))
    (Hcounters : R_counters (hart_csr h') (bare_alu_sail_final h s c rd)) :
  R_hart h' (bare_alu_sail_final h s c rd).
Proof.
  remember (bare_alu_sail_final h s c rd) as s' eqn:Hs'.
  constructor.
  - exact Hpc.
  - exact Hxregs.
  - pose proof (R_hart_privilege h s Hh) as Hp.
    unfold R_privilege in Hp |- *.
    rewrite Hhpriv.
    rewrite <- Hp.
    rewrite Hs'.
    apply (bare_alu_sail_final_frame sail_priv_reg h s c rd).
    apply alu_frame_other; intros b H; discriminate.
  - rewrite Hhcsr.
    destruct (R_hart_machine_csrs h s Hh) as
      [Hmisa Hmstatus Hmie Hmideleg Hmedeleg Hmtvec Hmepc Hmcause Hmtval].
    constructor; undo_bump_projection.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hmisa. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.misa)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hmstatus. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.mstatus)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hmie. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.mie)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hmideleg. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.mideleg)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hmedeleg. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.medeleg)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hmtvec. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.mtvec)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hmepc. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.mepc)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hmcause. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.mcause)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hmtval. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.mtval)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
  - rewrite Hhcsr.
    destruct (R_hart_supervisor_csrs h s Hh) as
      [Hstvec Hsscratch Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg Hstimecmp].
    constructor; undo_bump_projection.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hstvec. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.stvec)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hsscratch. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.sscratch)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hsepc. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.sepc)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hscause. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.scause)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hstval. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.stval)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hsatp. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.satp)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hscounteren. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_32 ST.scounteren)
        h s c rd).
      apply alu_frame_other; intros b H; discriminate.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hsenvcfg. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.senvcfg)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hstimecmp. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.stimecmp)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
  - rewrite Hhcsr.
    destruct (R_hart_machine_extra_csrs h s Hh) as
      [Hmscratch Hmcounteren Hmcountinhibit Hmenvcfg].
    constructor; undo_bump_projection.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hmscratch. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.mscratch)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hmcounteren. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_32 ST.mcounteren)
        h s c rd).
      apply alu_frame_other; intros b H; discriminate.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hmcountinhibit. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_32 ST.mcountinhibit)
        h s c rd).
      apply alu_frame_other; intros b H; discriminate.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite <- Hmenvcfg. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_64 ST.menvcfg)
        h s c rd).
      apply alu_frame_bv64. solve_abo rd.
  - exact Hcounters.
  - pose proof (R_hart_counter_inhibit h s Hh) as Hci.
    unfold R_counter_inhibit in Hci |- *.
    rewrite Hhcsr. undo_bump_projection.
    symmetry. rewrite Hci. rewrite Hs'.
    apply (bare_alu_sail_final_frame sail_mcountinhibit_reg h s c rd).
    apply alu_frame_other; intros b H; discriminate.
  - intro r. rewrite Hhfregs.
    pose proof (R_hart_fregs h s Hh r) as Hrf.
    rewrite Hrf. unfold sail_fread.
    symmetry. rewrite Hs'.
    apply (bare_alu_sail_final_frame (ST.R_bitvector_64 (sail_freg r))
      h s c rd).
    apply alu_frame_freg.
  - pose proof (R_hart_fcsr h s Hh) as Hfcsr.
    unfold R_fcsr in Hfcsr |- *.
    rewrite Hhcsr. undo_bump_projection.
    rewrite <- Hfcsr. rewrite Hs'.
    apply (bare_alu_sail_final_frame (ST.R_bitvector_32 ST.fcsr)
      h s c rd).
    apply alu_frame_other; intros b H; discriminate.
  - rewrite Hhcsr.
    pose proof (R_hart_pmp h s Hh) as Hpmp.
    destruct Hpmp as [Hcfg Haddr].
    constructor; intro i; undo_bump_projection.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite Hcfg. unfold sail_pmpcfg_at.
      assert (Hvec :
        ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s' =
        ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s).
      { rewrite Hs'.
        apply (bare_alu_sail_final_frame
          (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) h s c rd).
        apply alu_frame_other; intros b H; discriminate. }
      rewrite <- Hvec. reflexivity.
    + cbn [bump_counters bump_counters_with set_counters].
      rewrite Haddr. unfold sail_pmpaddr_at.
      assert (Hvec :
        ST.register_lookup (ST.R_vector_64_bitvector_64 ST.pmpaddr_n) s' =
        ST.register_lookup (ST.R_vector_64_bitvector_64 ST.pmpaddr_n) s).
      { rewrite Hs'.
        apply (bare_alu_sail_final_frame
          (ST.R_vector_64_bitvector_64 ST.pmpaddr_n) h s c rd).
        apply alu_frame_other; intros b H; discriminate. }
      rewrite <- Hvec. reflexivity.
  - unfold R_wait, sail_hart_state.
    assert (Hst :
      ST.register_lookup sail_hart_state_reg s' =
      ST.register_lookup sail_hart_state_reg s).
    { rewrite Hs'.
      apply (bare_alu_sail_final_frame sail_hart_state_reg h s c rd).
      apply alu_frame_other; intros b H; discriminate. }
    rewrite Hhwait, Hst.
    exact (R_hart_wait h s Hh).
  - destruct (R_hart_boundary_rel h s Hh) as [Hsb Htrig Hev Help].
    constructor.
    + rewrite Hhsbuf. exact Hsb.
    + rewrite <- Htrig. rewrite Hs'.
      apply (bare_alu_sail_final_frame sail_written_trigger_index_reg
        h s c rd).
      apply alu_frame_other; intros b H; discriminate.
    + rewrite Hs'.
      rewrite (bare_alu_sail_final_event h s c rd).
      reflexivity.
    + rewrite <- Help. rewrite Hs'.
      apply (bare_alu_sail_final_frame (ST.R_bitvector_1 ST.elp)
        h s c rd).
      apply alu_frame_other; intros b H; discriminate.
Qed.

(** A convenient form for the actual handwritten retirement: the caller no
    longer has to pass the five architectural [retire_base_alu] equations. *)

Corollary R_hart_bare_alu_retire h s c rd tlb ic len
    (Hh : R_hart h s)
    (Hpc : R_pc (retire_base_alu h c rd tlb ic len)
      (bare_alu_sail_final h s c rd))
    (Hxregs : R_xregs (retire_base_alu h c rd tlb ic len)
      (bare_alu_sail_final h s c rd))
    (Hcounters : R_counters
      (hart_csr (retire_base_alu h c rd tlb ic len))
      (bare_alu_sail_final h s c rd)) :
  R_hart (retire_base_alu h c rd tlb ic len)
    (bare_alu_sail_final h s c rd).
Proof.
  eapply R_hart_bare_alu_sail_final.
  - exact Hh.
  - apply retire_base_alu_csr.
  - apply retire_base_alu_priv.
  - apply retire_base_alu_fregs.
  - apply retire_base_alu_wait.
  - apply retire_base_alu_sbuf.
  - exact Hpc.
  - exact Hxregs.
  - exact Hcounters.
Qed.
