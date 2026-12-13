(** * Relational state after a successful LOAD destination write *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Values.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge XRegBridge PCBridge
  HartStateEquiv SailPostlude ClockBridge MachineRegisterEquiv.

Module ST := sail_riscv_types.

(* Register writes to the integer-register bucket leave every other bucket
   untouched. These two forms cover scalar bitvector64 registers and the
   differently typed generated registers used by R_hart. *)
Local Lemma register_beq_false_of_neq (a b : ST.register) :
  a <> b -> ST.register_beq a b = false.
Proof.
  intros H. destruct a, b; cbn [ST.register_beq]; try reflexivity;
    apply Bool.not_true_is_false; intro E;
    autorewrite with register_beq_iffs in E; congruence.
Qed.

Local Lemma write_xreg_pc h rd value :
  hart_pc (write_xreg h rd value) = hart_pc h.
Proof. unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. Qed.
Local Lemma write_xreg_priv h rd value :
  hart_priv (write_xreg h rd value) = hart_priv h.
Proof. unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. Qed.
Local Lemma write_xreg_csr h rd value :
  hart_csr (write_xreg h rd value) = hart_csr h.
Proof. unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. Qed.
Local Lemma write_xreg_fregs h rd value r :
  hart_fregs (write_xreg h rd value) r = hart_fregs h r.
Proof. unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. Qed.
Local Lemma write_xreg_wait h rd value :
  hart_wait (write_xreg h rd value) = hart_wait h.
Proof. unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. Qed.
Local Lemma write_xreg_sbuf h rd value :
  hart_sbuf (write_xreg h rd value) = hart_sbuf h.
Proof. unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. Qed.

Lemma sail_xwrite_lookup_other_bucket s rd v q :
  (forall x, sail_xreg rd = Some x -> q <> ST.R_bitvector_64 x) ->
  ST.register_lookup q (sail_xwrite s rd v) = ST.register_lookup q s.
Proof.
  intro H. apply sail_xwrite_lookup_other. intros x Hx.
  apply register_beq_false_of_neq. now apply H.
Qed.

Lemma sail_xwrite_lookup_other_number s rd v (q : ST.register_bitvector_64) :
  (ST.num_of_register_bitvector_64 q < 20 \/
   50 < ST.num_of_register_bitvector_64 q)%Z ->
  ST.register_lookup (ST.R_bitvector_64 q) (sail_xwrite s rd v) =
    ST.register_lookup (ST.R_bitvector_64 q) s.
Proof.
  intro Hrange. apply sail_xwrite_lookup_other. intros x Hx.
  change (Z.eqb (ST.num_of_register_bitvector_64 q)
    (ST.num_of_register_bitvector_64 x) = false).
  apply Z.eqb_neq. pose proof (sail_xreg_ordinal_range rd x Hx). lia.
Qed.

Local Ltac preserve_xwrite_lookup :=
  first [ rewrite sail_xwrite_lookup_other_bucket
            by (intros; discriminate)
        | rewrite sail_xwrite_lookup_other_number
            by (cbn [ST.num_of_register_bitvector_64]; lia) ].

Theorem R_hart_write_xreg h s rd value :
  R_hart h s ->
  R_hart (write_xreg h rd value) (sail_xwrite s rd value).
Proof.
  intros Hrel.
  destruct Hrel as
    [Hpc Hx Hpriv Hmc Hsc Hmex Hcounter Hinh Hfregs Hfcsr Hpmp Hwait Hboundary].
  constructor.
  - unfold R_pc in *. rewrite write_xreg_pc, xwrite_preserves_sail_pc. exact Hpc.
  - now apply R_xregs_write.
  - unfold R_privilege in *. rewrite write_xreg_priv. preserve_xwrite_lookup. exact Hpriv.
  - destruct Hmc as [Hmisa Hmstatus Hmie Hmideleg Hmedeleg Hmtvec Hmepc Hmcause Hmtval].
    rewrite write_xreg_csr. constructor.
    all: unfold sail_misa_reg in *.
    all: try preserve_xwrite_lookup.
    all: assumption.
  - destruct Hsc as [Hstvec Hsscratch Hsepc Hscause Hstval Hsatp Hscounteren
      Hsenvcfg Hstimecmp].
    rewrite write_xreg_csr. constructor.
    all: try preserve_xwrite_lookup.
    all: assumption.
  - destruct Hmex as [Hmscratch Hmcounteren Hmcountinhibit Hmenvcfg].
    rewrite write_xreg_csr. constructor.
    all: try preserve_xwrite_lookup.
    all: assumption.
  - destruct Hcounter as [Hmcycle Hminstret].
    unfold R_counters. rewrite write_xreg_csr. split.
    + unfold sail_mcycle_reg. rewrite sail_xwrite_lookup_other_number by
        (cbn [ST.num_of_register_bitvector_64]; lia). exact Hmcycle.
    + unfold sail_minstret_reg. rewrite sail_xwrite_lookup_other_number by
        (cbn [ST.num_of_register_bitvector_64]; lia). exact Hminstret.
  - unfold R_counter_inhibit in *. rewrite write_xreg_csr. preserve_xwrite_lookup. exact Hinh.
  - unfold R_fregs in *. intros r. specialize (Hfregs r).
    rewrite write_xreg_fregs. unfold sail_fread in *. rewrite sail_xwrite_lookup_other_number by
      (pose proof (sail_freg_num_range r); lia). exact Hfregs.
  - unfold R_fcsr in *. rewrite write_xreg_csr. preserve_xwrite_lookup. exact Hfcsr.
  - destruct Hpmp as [Hcfg Haddr]. rewrite write_xreg_csr. constructor; intros i;
      unfold sail_pmpcfg_at, sail_pmpaddr_at in *;
      rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate);
      [exact (Hcfg i) | exact (Haddr i)].
  - unfold R_wait, sail_hart_state in *. destruct Hwait as [Hwaiting Hactive].
    rewrite write_xreg_wait. split.
    + rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate). exact Hwaiting.
    + rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate). exact Hactive.
  - destruct Hboundary as [Hsbuf Htrigger Hevent Hlanding]. constructor.
    + rewrite write_xreg_sbuf. exact Hsbuf.
    + rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate). exact Htrigger.
    + rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate). exact Hevent.
    + rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate). exact Hlanding.
Qed.
