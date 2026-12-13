(** * Full architectural state relation between the handwritten hart and Sail

    [R_hart] collects the reusable component relations (PC, integer registers,
    privilege, machine CSRs, counters, counter-inhibit) together with the
    remaining architectural state: supervisor CSRs, the machine CSRs that are
    not part of [R_machine_csrs], floating-point registers and [fcsr], all 16
    PMP entries, the WFI wait state, and the clean architectural boundary
    invariants used by the active-hart proofs.

    The file deliberately only defines the relation and proves projections;
    it does not assume anything about how a particular instruction updates the
    state. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable numbers bitvector.definitions fin finite.
From SailStdpp Require Import Values Operators_mwords.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge XRegBridge
  ClockBridge MachineRegisterEquiv SailPostlude.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Import ListNotations.
Open Scope Z_scope.

(** ** Supervisor CSRs *)

Record R_supervisor_csrs (cs : CsrState) (s : ST.regstate) : Prop := {
  R_sc_stvec : ST.register_lookup (ST.R_bitvector_64 ST.stvec) s = csr_stvec cs;
  R_sc_sscratch : ST.register_lookup (ST.R_bitvector_64 ST.sscratch) s =
    csr_sscratch cs;
  R_sc_sepc : ST.register_lookup (ST.R_bitvector_64 ST.sepc) s = csr_sepc cs;
  R_sc_scause : ST.register_lookup (ST.R_bitvector_64 ST.scause) s = csr_scause cs;
  R_sc_stval : ST.register_lookup (ST.R_bitvector_64 ST.stval) s = csr_stval cs;
  R_sc_satp : ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs;
  R_sc_scounteren : ST.register_lookup (ST.R_bitvector_32 ST.scounteren) s =
    csr_scounteren cs;
  R_sc_senvcfg : ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s =
    csr_senvcfg cs;
  R_sc_stimecmp : ST.register_lookup (ST.R_bitvector_64 ST.stimecmp) s =
    csr_stimecmp cs;
}.

(** ** Machine CSRs outside [R_machine_csrs] *)

Record R_machine_extra_csrs (cs : CsrState) (s : ST.regstate) : Prop := {
  R_me_mscratch : ST.register_lookup (ST.R_bitvector_64 ST.mscratch) s =
    csr_mscratch cs;
  R_me_mcounteren : ST.register_lookup (ST.R_bitvector_32 ST.mcounteren) s =
    csr_mcounteren cs;
  R_me_mcountinhibit : ST.register_lookup (ST.R_bitvector_32 ST.mcountinhibit) s =
    csr_mcountinhibit cs;
  R_me_menvcfg : ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s =
    csr_menvcfg cs;
}.

(** ** Floating-point registers and [fcsr] *)

Definition sail_freg_names : list ST.register_bitvector_64 :=
  [ST.f0; ST.f1; ST.f2; ST.f3; ST.f4; ST.f5; ST.f6; ST.f7;
   ST.f8; ST.f9; ST.f10; ST.f11; ST.f12; ST.f13; ST.f14; ST.f15;
   ST.f16; ST.f17; ST.f18; ST.f19; ST.f20; ST.f21; ST.f22; ST.f23;
   ST.f24; ST.f25; ST.f26; ST.f27; ST.f28; ST.f29; ST.f30; ST.f31].

Definition sail_freg (r : freg_id) : ST.register_bitvector_64 :=
  nth (Z.to_nat (bv_unsigned r)) sail_freg_names ST.f0.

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

Definition sail_fread (s : ST.regstate) (r : freg_id) : word64 :=
  ST.register_lookup (ST.R_bitvector_64 (sail_freg r)) s.

Definition R_fregs (h : HartState) (s : ST.regstate) : Prop :=
  forall r, hart_fregs h r = sail_fread s r.

Definition R_fcsr (cs : CsrState) (s : ST.regstate) : Prop :=
  ST.register_lookup (ST.R_bitvector_32 ST.fcsr) s = csr_fcsr cs.

(** ** All 16 PMP entries *)

Definition sail_pmpcfg_at (s : ST.regstate) (i : Fin.t 16) : mword 8 :=
  Values.vec_access_dec
    (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s)
    (Z.of_nat (proj1_sig (Fin.to_nat i))).

Definition sail_pmpaddr_at (s : ST.regstate) (i : Fin.t 16) : mword 64 :=
  Values.vec_access_dec
    (ST.register_lookup (ST.R_vector_64_bitvector_64 ST.pmpaddr_n) s)
    (Z.of_nat (proj1_sig (Fin.to_nat i))).

Record R_pmp (cs : CsrState) (s : ST.regstate) : Prop := {
  R_pmp_cfg : forall i : Fin.t 16,
    pmp_cfg (csr_pmp cs) i = sail_pmpcfg_at s i;
  R_pmp_addr : forall i : Fin.t 16,
    pmp_addr (csr_pmp cs) i = sail_pmpaddr_at s i;
}.

(** ** WFI wait state *)

Definition sail_hart_state (s : ST.regstate) : ST.HartState :=
  ST.register_lookup SailPostlude.sail_hart_state_reg s.

Definition R_wait (h : HartState) (s : ST.regstate) : Prop :=
  (hart_wait h = true <->
     exists reason info, sail_hart_state s = ST.HART_WAITING (reason, info)) /\
  (hart_wait h = false <-> sail_hart_state s = ST.HART_ACTIVE tt).

(** ** Clean architectural boundary invariants *)

Record R_hart_boundary (h : HartState) (s : ST.regstate) : Prop := {
  R_hb_sbuf_nil : hart_sbuf h = nil;
  R_hb_no_trigger_index :
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None;
  R_hb_no_event_index :
    ST.register_lookup SailPostlude.sail_written_event_index_reg s = None;
  R_hb_no_landing_pad :
    ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0");
}.

(** ** The full relation *)

Record R_hart (h : HartState) (s : ST.regstate) : Prop := {
  rh_pc : R_pc h s;
  rh_xregs : R_xregs h s;
  rh_privilege : R_privilege h s;
  rh_machine_csrs : R_machine_csrs (hart_csr h) s;
  rh_supervisor_csrs : R_supervisor_csrs (hart_csr h) s;
  rh_machine_extra_csrs : R_machine_extra_csrs (hart_csr h) s;
  rh_counters : R_counters (hart_csr h) s;
  rh_counter_inhibit : R_counter_inhibit (hart_csr h) s;
  rh_fregs : R_fregs h s;
  rh_fcsr : R_fcsr (hart_csr h) s;
  rh_pmp : R_pmp (hart_csr h) s;
  rh_wait : R_wait h s;
  rh_boundary : R_hart_boundary h s;
}.

(** ** Projections to the reused component relations *)

Lemma R_hart_pc h s : R_hart h s -> R_pc h s.
Proof. intros H. exact (rh_pc h s H). Qed.

Lemma R_hart_xregs h s : R_hart h s -> R_xregs h s.
Proof. intros H. exact (rh_xregs h s H). Qed.

Lemma R_hart_privilege h s : R_hart h s -> R_privilege h s.
Proof. intros H. exact (rh_privilege h s H). Qed.

Lemma R_hart_machine_csrs h s :
  R_hart h s -> R_machine_csrs (hart_csr h) s.
Proof. intros H. exact (rh_machine_csrs h s H). Qed.

Lemma R_hart_supervisor_csrs h s :
  R_hart h s -> R_supervisor_csrs (hart_csr h) s.
Proof. intros H. exact (rh_supervisor_csrs h s H). Qed.

Lemma R_hart_machine_extra_csrs h s :
  R_hart h s -> R_machine_extra_csrs (hart_csr h) s.
Proof. intros H. exact (rh_machine_extra_csrs h s H). Qed.

Lemma R_hart_counters h s : R_hart h s -> R_counters (hart_csr h) s.
Proof. intros H. exact (rh_counters h s H). Qed.

Lemma R_hart_counter_inhibit h s :
  R_hart h s -> R_counter_inhibit (hart_csr h) s.
Proof. intros H. exact (rh_counter_inhibit h s H). Qed.

Lemma R_hart_fregs h s : R_hart h s -> R_fregs h s.
Proof. intros H. exact (rh_fregs h s H). Qed.

Lemma R_hart_fcsr h s : R_hart h s -> R_fcsr (hart_csr h) s.
Proof. intros H. exact (rh_fcsr h s H). Qed.

Lemma R_hart_pmp h s : R_hart h s -> R_pmp (hart_csr h) s.
Proof. intros H. exact (rh_pmp h s H). Qed.

Lemma R_hart_wait h s : R_hart h s -> R_wait h s.
Proof. intros H. exact (rh_wait h s H). Qed.

Lemma R_hart_boundary_rel h s : R_hart h s -> R_hart_boundary h s.
Proof. intros H. exact (rh_boundary h s H). Qed.

(** ** Projections to individual supervisor and machine-extra fields *)

Lemma R_hart_stvec h s :
  R_hart h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.stvec) s = csr_stvec (hart_csr h).
Proof.
  intros H. exact (R_sc_stvec _ _ (R_hart_supervisor_csrs h s H)).
Qed.

Lemma R_hart_sscratch h s :
  R_hart h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.sscratch) s = csr_sscratch (hart_csr h).
Proof.
  intros H. exact (R_sc_sscratch _ _ (R_hart_supervisor_csrs h s H)).
Qed.

Lemma R_hart_sepc h s :
  R_hart h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.sepc) s = csr_sepc (hart_csr h).
Proof.
  intros H. exact (R_sc_sepc _ _ (R_hart_supervisor_csrs h s H)).
Qed.

Lemma R_hart_scause h s :
  R_hart h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.scause) s = csr_scause (hart_csr h).
Proof.
  intros H. exact (R_sc_scause _ _ (R_hart_supervisor_csrs h s H)).
Qed.

Lemma R_hart_stval h s :
  R_hart h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.stval) s = csr_stval (hart_csr h).
Proof.
  intros H. exact (R_sc_stval _ _ (R_hart_supervisor_csrs h s H)).
Qed.

Lemma R_hart_satp h s :
  R_hart h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp (hart_csr h).
Proof.
  intros H. exact (R_sc_satp _ _ (R_hart_supervisor_csrs h s H)).
Qed.

Lemma R_hart_scounteren h s :
  R_hart h s ->
  ST.register_lookup (ST.R_bitvector_32 ST.scounteren) s =
    csr_scounteren (hart_csr h).
Proof.
  intros H. exact (R_sc_scounteren _ _ (R_hart_supervisor_csrs h s H)).
Qed.

Lemma R_hart_senvcfg h s :
  R_hart h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s = csr_senvcfg (hart_csr h).
Proof.
  intros H. exact (R_sc_senvcfg _ _ (R_hart_supervisor_csrs h s H)).
Qed.

Lemma R_hart_stimecmp h s :
  R_hart h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.stimecmp) s = csr_stimecmp (hart_csr h).
Proof.
  intros H. exact (R_sc_stimecmp _ _ (R_hart_supervisor_csrs h s H)).
Qed.

Lemma R_hart_mscratch h s :
  R_hart h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.mscratch) s = csr_mscratch (hart_csr h).
Proof.
  intros H. exact (R_me_mscratch _ _ (R_hart_machine_extra_csrs h s H)).
Qed.

Lemma R_hart_mcounteren h s :
  R_hart h s ->
  ST.register_lookup (ST.R_bitvector_32 ST.mcounteren) s =
    csr_mcounteren (hart_csr h).
Proof.
  intros H. exact (R_me_mcounteren _ _ (R_hart_machine_extra_csrs h s H)).
Qed.

Lemma R_hart_mcountinhibit h s :
  R_hart h s ->
  ST.register_lookup (ST.R_bitvector_32 ST.mcountinhibit) s =
    csr_mcountinhibit (hart_csr h).
Proof.
  intros H. exact (R_me_mcountinhibit _ _ (R_hart_machine_extra_csrs h s H)).
Qed.

Lemma R_hart_menvcfg h s :
  R_hart h s ->
  ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s = csr_menvcfg (hart_csr h).
Proof.
  intros H. exact (R_me_menvcfg _ _ (R_hart_machine_extra_csrs h s H)).
Qed.

(** ** Projections to counter, floating-point, PMP, wait and boundary pieces *)

Lemma R_hart_mcycle h s :
  R_hart h s -> csr_mcycle (hart_csr h) =
    ST.register_lookup ClockBridge.sail_mcycle_reg s.
Proof.
  intros H. exact (proj1 (R_hart_counters h s H)).
Qed.

Lemma R_hart_minstret h s :
  R_hart h s -> csr_minstret (hart_csr h) =
    ST.register_lookup ClockBridge.sail_minstret_reg s.
Proof.
  intros H. exact (proj2 (R_hart_counters h s H)).
Qed.

Lemma R_hart_freg h s r :
  R_hart h s -> hart_fregs h r = sail_fread s r.
Proof.
  intros H. exact (R_hart_fregs h s H r).
Qed.

Lemma R_hart_pmpcfg h s i :
  R_hart h s -> pmp_cfg (csr_pmp (hart_csr h)) i = sail_pmpcfg_at s i.
Proof.
  intros H. exact (R_pmp_cfg _ _ (R_hart_pmp h s H) i).
Qed.

Lemma R_hart_pmpaddr h s i :
  R_hart h s -> pmp_addr (csr_pmp (hart_csr h)) i = sail_pmpaddr_at s i.
Proof.
  intros H. exact (R_pmp_addr _ _ (R_hart_pmp h s H) i).
Qed.

Lemma R_hart_wait_true h s :
  R_hart h s -> hart_wait h = true ->
  exists reason info, sail_hart_state s = ST.HART_WAITING (reason, info).
Proof.
  intros H Hw. exact (proj1 (proj1 (R_hart_wait h s H)) Hw).
Qed.

Lemma R_hart_wait_false h s :
  R_hart h s -> hart_wait h = false ->
  sail_hart_state s = ST.HART_ACTIVE tt.
Proof.
  intros H Hw. exact (proj1 (proj2 (R_hart_wait h s H)) Hw).
Qed.

Lemma R_hart_active h s :
  R_hart h s -> hart_wait h = false ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt.
Proof.
  intros H Hw. exact (R_hart_wait_false h s H Hw).
Qed.

Lemma R_hart_sbuf_nil h s :
  R_hart h s -> hart_sbuf h = nil.
Proof.
  intros H. exact (R_hb_sbuf_nil _ _ (R_hart_boundary_rel h s H)).
Qed.

Lemma R_hart_no_trigger_index h s :
  R_hart h s ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None.
Proof.
  intros H. exact (R_hb_no_trigger_index _ _ (R_hart_boundary_rel h s H)).
Qed.

Lemma R_hart_no_event_index h s :
  R_hart h s ->
  ST.register_lookup SailPostlude.sail_written_event_index_reg s = None.
Proof.
  intros H. exact (R_hb_no_event_index _ _ (R_hart_boundary_rel h s H)).
Qed.

Lemma R_hart_no_landing_pad h s :
  R_hart h s ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0").
Proof.
  intros H. exact (R_hb_no_landing_pad _ _ (R_hart_boundary_rel h s H)).
Qed.
