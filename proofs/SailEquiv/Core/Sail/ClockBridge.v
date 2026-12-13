From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps XRegBridge PCBridge.

Open Scope Z_scope.
Local Set Printing Depth 8.

Definition sail_mcycle_reg : ST.register := ST.R_bitvector_64 ST.mcycle.
Definition sail_mtime_reg : ST.register := ST.R_bitvector_64 ST.mtime.
Definition sail_minstret_reg : ST.register := ST.R_bitvector_64 ST.minstret.
Definition sail_mcountinhibit_reg : ST.register := ST.R_bitvector_32 ST.mcountinhibit.
Definition sail_priv_reg : ST.register := ST.R_Privilege ST.cur_privilege.

Definition clock_gate (s : ST.regstate) (p : ST.Privilege) : bool :=
  @eq_vec 1 (Sail._get_Counterin_CY (ST.register_lookup sail_mcountinhibit_reg s)) ('b"0") &&
  @eq_vec 1 (Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s) p) ('b"0").

Definition retire_gate (s : ST.regstate) (p : ST.Privilege) : bool :=
  @eq_vec 1 (Sail._get_Counterin_IR (ST.register_lookup sail_mcountinhibit_reg s)) ('b"0") &&
  @eq_vec 1 (Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s) p) ('b"0").

Definition tick_clock_state (s : ST.regstate) :=
  let inc := clock_gate s (ST.register_lookup sail_priv_reg s) in
  let s1 := if inc then ST.register_set sail_mcycle_reg
    (bv_add_Z (ST.register_lookup sail_mcycle_reg s) 1) s else s in
  ST.register_set sail_mtime_reg (bv_add_Z (ST.register_lookup sail_mtime_reg s) 1) s1.

Local Lemma add_one x : @add_vec_int 64 x 1 = bv_add_Z x 1.
Proof.
  change (bv_add x (Z_to_bv 64 1) = bv_add_Z x 1).
  apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity.
Qed.

Local Ltac unfold_clock :=
  cbn [run_sail with_registers ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind ST.Defs.and_boolM
       ST.returnM ST.Defs.returnm ST.Defs.read_reg ST.Defs.write_reg].

(* Both gates sample the input state. A CSR instruction can use the
   retirement gate before its write and the cycle gate after its write. *)
Lemma sail_retire_gate_runs fallback s p :
  exists tr, sail_run (with_registers fallback) (Sail.should_inc_minstret p)
    s (retire_gate s p) s tr.
Proof.
  unfold retire_gate, sail_mcountinhibit_reg.
  destruct (@eq_vec 1 (Sail._get_Counterin_IR (ST.register_lookup (ST.R_bitvector_32 ST.mcountinhibit) s))
    ('b"0")) eqn:Hi;
    eexists; eapply run_sail_sound with (fuel := 8%nat);
    unfold Sail.should_inc_minstret; unfold_clock;
    rewrite ?Hi; unfold_clock; reflexivity.
Qed.

Theorem sail_tick_clock_exact fallback s :
  exists tr, sail_run (with_registers fallback) (Sail.tick_clock tt)
    s tt (tick_clock_state s) tr.
Proof.
  unfold tick_clock_state, clock_gate, sail_mcountinhibit_reg, sail_priv_reg.
  destruct (@eq_vec 1 (Sail._get_Counterin_CY (ST.register_lookup (ST.R_bitvector_32 ST.mcountinhibit) s))
    ('b"0")) eqn:HC;
  destruct (@eq_vec 1 (Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s))
    ('b"0")) eqn:HF;
    eexists; eapply run_sail_sound with (fuel := 16%nat);
    unfold Sail.tick_clock, Sail.clint_tick_clock, Sail.should_inc_mcycle;
    unfold_clock; rewrite ?HC; unfold_clock; rewrite ?HF; unfold_clock;
    rewrite ?add_one; try reflexivity.
  unfold sail_mcycle_reg, sail_mtime_reg in *.
  rewrite (register_lookup_set_other (ST.R_bitvector_64 ST.mcycle)
    (ST.R_bitvector_64 ST.mtime)) by reflexivity.
  reflexivity.
Qed.

Lemma tick_clock_lookup_other r s :
  ST.register_beq r sail_mtime_reg = false ->
  ST.register_beq r sail_mcycle_reg = false ->
  ST.register_lookup r (tick_clock_state s) = ST.register_lookup r s.
Proof.
  intros Htime Hcycle. unfold tick_clock_state.
  rewrite (register_lookup_set_other sail_mtime_reg r) by exact Htime.
  destruct (clock_gate s (ST.register_lookup sail_priv_reg s)); [|reflexivity].
  now apply (register_lookup_set_other sail_mcycle_reg r).
Qed.

Lemma tick_clock_preserves_minstret s :
  ST.register_lookup sail_minstret_reg (tick_clock_state s) =
  ST.register_lookup sail_minstret_reg s.
Proof. apply tick_clock_lookup_other; reflexivity. Qed.

Lemma tick_clock_mtime s :
  ST.register_lookup sail_mtime_reg (tick_clock_state s) =
  bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof. unfold tick_clock_state. apply register_lookup_set_same. Qed.

Definition sail_minstret_increment_reg : ST.register :=
  ST.R_bool ST.minstret_increment.

(* The counter-only prelude starts after update_mip. It is separate from
   interrupt delivery, fetch, and the instruction-specific CSR body. *)
Definition sail_sample_retirement : ST.M unit :=
  ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
    ST.Defs.bind (Sail.should_inc_minstret p)
      (ST.Defs.write_reg sail_minstret_increment_reg)).

Definition sample_retirement_state (s : ST.regstate) :=
  ST.register_set sail_minstret_increment_reg
    (retire_gate s (ST.register_lookup sail_priv_reg s)) s.

Lemma sail_sample_retirement_exact fallback s :
  exists tr, sail_run (with_registers fallback) sail_sample_retirement
    s tt (sample_retirement_state s) tr.
Proof.
  unfold sail_sample_retirement, sample_retirement_state.
  destruct (sail_retire_gate_runs fallback s (ST.register_lookup sail_priv_reg s))
    as [tr Hgate].
  eexists. econstructor; [reflexivity |].
  eapply sail_run_bind; [exact Hgate |].
  econstructor; [reflexivity | constructor].
Qed.

Lemma sample_retirement_latch s :
  ST.register_lookup sail_minstret_increment_reg (sample_retirement_state s) =
  retire_gate s (ST.register_lookup sail_priv_reg s).
Proof. unfold sample_retirement_state. apply register_lookup_set_same. Qed.

Lemma sample_retirement_lookup_other r s :
  ST.register_beq r sail_minstret_increment_reg = false ->
  ST.register_lookup r (sample_retirement_state s) = ST.register_lookup r s.
Proof. apply register_lookup_set_other. Qed.

Lemma sample_retirement_preserves_xread s r :
  sail_xread (sample_retirement_state s) r = sail_xread s r.
Proof.
  unfold sail_xread. destruct (sail_xreg r); [|reflexivity].
  apply (sample_retirement_lookup_other (ST.R_bitvector_64 r0)). reflexivity.
Qed.

(* This is the counter-only fragment of the active-hart try_step epilogue.
   The latch is read from the post-execution state: CSR writes can clear it. *)
Definition sail_retire_counter_enabled retired : ST.M bool :=
  ST.Defs.and_boolM (ST.returnM retired) (ST.Defs.read_reg sail_minstret_increment_reg).

Definition sail_retire_counter_write (inc : bool) : ST.M unit :=
  if inc then
    ST.Defs.bind (ST.Defs.read_reg sail_minstret_reg) (fun v =>
      ST.Defs.write_reg sail_minstret_reg (@add_vec_int 64 v 1))
  else ST.returnM tt.

Definition sail_retire_counter (retired : bool) : ST.M unit :=
  ST.Defs.bind (sail_retire_counter_enabled retired) sail_retire_counter_write.

Definition retire_counter_state retired (s : ST.regstate) :=
  if retired && ST.register_lookup sail_minstret_increment_reg s then
    ST.register_set sail_minstret_reg
      (bv_add_Z (ST.register_lookup sail_minstret_reg s) 1) s
  else s.

Lemma sail_retire_counter_enabled_exact fallback retired s :
  exists tr, sail_run (with_registers fallback) (sail_retire_counter_enabled retired)
    s (retired && ST.register_lookup sail_minstret_increment_reg s)%bool s tr.
Proof.
  destruct retired; eexists; eapply run_sail_sound with (fuel := 3%nat);
    unfold sail_retire_counter_enabled; unfold_clock; reflexivity.
Qed.

Lemma sail_retire_counter_write_exact fallback retired s :
  exists tr, sail_run (with_registers fallback)
    (sail_retire_counter_write (retired && ST.register_lookup sail_minstret_increment_reg s)%bool)
    s tt (retire_counter_state retired s) tr.
Proof.
  unfold retire_counter_state. destruct (_ && _)%bool;
    eexists; eapply run_sail_sound with (fuel := 4%nat);
    unfold sail_retire_counter_write; unfold_clock; rewrite ?add_one; reflexivity.
Qed.

Lemma sail_retire_counter_exact fallback retired s :
  exists tr, sail_run (with_registers fallback) (sail_retire_counter retired)
    s tt (retire_counter_state retired s) tr.
Proof.
  destruct (sail_retire_counter_enabled_exact fallback retired s) as [te He].
  destruct (sail_retire_counter_write_exact fallback retired s) as [tw Hw].
  exists (te ++ tw)%list. unfold sail_retire_counter. eapply sail_run_bind; eassumption.
Qed.

Definition R_counters (cs : CsrState) (s : ST.regstate) : Prop :=
  csr_mcycle cs = ST.register_lookup sail_mcycle_reg s /\
  csr_minstret cs = ST.register_lookup sail_minstret_reg s.

Lemma tick_clock_mcycle s :
  ST.register_lookup sail_mcycle_reg (tick_clock_state s) =
  if clock_gate s (ST.register_lookup sail_priv_reg s) then
    bv_add_Z (ST.register_lookup sail_mcycle_reg s) 1
  else ST.register_lookup sail_mcycle_reg s.
Proof.
  unfold tick_clock_state.
  rewrite (register_lookup_set_other sail_mtime_reg sail_mcycle_reg) by reflexivity.
  destruct (clock_gate s (ST.register_lookup sail_priv_reg s));
    [apply register_lookup_set_same | reflexivity].
Qed.

Lemma retire_counter_lookup_other r retired s :
  ST.register_beq r sail_minstret_reg = false ->
  ST.register_lookup r (retire_counter_state retired s) = ST.register_lookup r s.
Proof.
  intro H. unfold retire_counter_state. destruct (_ && _); [|reflexivity].
  now apply register_lookup_set_other.
Qed.

Lemma retire_counter_minstret retired s :
  ST.register_lookup sail_minstret_reg (retire_counter_state retired s) =
  if retired && ST.register_lookup sail_minstret_increment_reg s then
    bv_add_Z (ST.register_lookup sail_minstret_reg s) 1
  else ST.register_lookup sail_minstret_reg s.
Proof.
  unfold retire_counter_state. destruct (_ && _);
    [apply register_lookup_set_same | reflexivity].
Qed.

Lemma retire_counter_preserves_clock_gate retired s :
  clock_gate (retire_counter_state retired s)
    (ST.register_lookup sail_priv_reg (retire_counter_state retired s)) =
  clock_gate s (ST.register_lookup sail_priv_reg s).
Proof.
  unfold clock_gate. rewrite !retire_counter_lookup_other by reflexivity. reflexivity.
Qed.

(* Relate two post-body states before accounting. The latch premise covers
   both the ordinary pre-write IR sample and explicit minstret-write suppression.
   The clock gate uses post-write inhibit and privilege. *)
Theorem sail_counter_suffix_agrees fallback retired inc_cy inc_ir cs s :
  R_counters cs s ->
  clock_gate s (ST.register_lookup sail_priv_reg s) = inc_cy ->
  (retired && ST.register_lookup sail_minstret_increment_reg s)%bool = inc_ir ->
  exists s' tr,
    sail_run (with_registers fallback)
      (ST.Defs.bind (sail_retire_counter retired) (fun _ => Sail.tick_clock tt))
      s tt s' tr /\
    R_counters (bump_counters_with inc_cy inc_ir cs) s'.
Proof.
  intros [Hcy Hir] Hclock Hret.
  destruct (sail_retire_counter_exact fallback retired s) as [tr1 Hr].
  destruct (sail_tick_clock_exact fallback (retire_counter_state retired s)) as [tr2 Ht].
  eexists _, (tr1 ++ tr2)%list. split.
  - eapply sail_run_bind; eassumption.
  - unfold R_counters, bump_counters_with. split; cbn [set_counters].
    + rewrite tick_clock_mcycle, retire_counter_preserves_clock_gate,
        retire_counter_lookup_other, Hclock, Hcy by reflexivity. reflexivity.
    + rewrite tick_clock_preserves_minstret, retire_counter_minstret, Hret, Hir. reflexivity.
Qed.

Lemma sail_zero_test_bit n i (x : bv n) :
  @eq_vec 1 (bv_extract i 1 x) ('b"0") = negb (bv_bit x i).
Proof.
  assert (Hv : bv_unsigned (bv_extract i 1 x) = Z.b2z (bv_bit x i)).
  { rewrite bv_extract_unsigned, Z.shiftr_div_pow2 by lia.
    unfold bv_wrap, bv_modulus, bv_bit.
    rewrite Z.testbit_spec' by lia. reflexivity. }
  destruct (bv_bit x i); cbn in Hv |- *.
  - apply eq_vec_false_iff. intro H. apply (f_equal bv_unsigned) in H.
    change (bv_unsigned (bv_extract i 1 x) = 0) in H.
    rewrite Hv in H. discriminate H.
  - apply eq_vec_true_iff, bv_eq. exact Hv.
Qed.

Definition R_counter_inhibit (cs : CsrState) (s : ST.regstate) : Prop :=
  csr_mcountinhibit cs = ST.register_lookup sail_mcountinhibit_reg s.

Lemma clock_gate_agrees cs s p :
  R_counter_inhibit cs s ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s) p = ('b"0") ->
  clock_gate s p = negb (bv_bit (csr_mcountinhibit cs) 0).
Proof.
  intros Hinh Hfilter. unfold R_counter_inhibit in Hinh.
  unfold clock_gate, Sail._get_Counterin_CY.
  rewrite sail_counter_cy_slice, sail_zero_test_bit, <- Hinh, Hfilter.
  now rewrite (proj2 (eq_vec_true_iff _ _) eq_refl), andb_true_r.
Qed.

Lemma retire_gate_agrees cs s p :
  R_counter_inhibit cs s ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s) p = ('b"0") ->
  retire_gate s p = negb (bv_bit (csr_mcountinhibit cs) 2).
Proof.
  intros Hinh Hfilter. unfold R_counter_inhibit in Hinh.
  unfold retire_gate, Sail._get_Counterin_IR.
  rewrite sail_counter_ir_slice, sail_zero_test_bit, <- Hinh, Hfilter.
  now rewrite (proj2 (eq_vec_true_iff _ _) eq_refl), andb_true_r.
Qed.

(* No claim about how the instruction produces [s_post]. A proof of a CSR
   body must establish the post-write CSR values and the latch premise. *)
Corollary sail_csr_counter_suffix_agrees fallback old_cs csr do_write
    h next_pc s_pre p_pre s_post :
  R_counters (hart_csr h) s_post ->
  R_counter_inhibit old_cs s_pre ->
  R_counter_inhibit (hart_csr h) s_post ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_pre) p_pre = ('b"0") ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_post)
    (ST.register_lookup sail_priv_reg s_post) = ('b"0") ->
  ST.register_lookup sail_minstret_increment_reg s_post =
    (negb (do_write && bool_decide (bv_unsigned csr = 0xB02)) && retire_gate s_pre p_pre)%bool ->
  exists s' tr,
    sail_run (with_registers fallback)
      (ST.Defs.bind (sail_retire_counter true) (fun _ => Sail.tick_clock tt))
      s_post tt s' tr /\
    R_counters (hart_csr (retire_csr_to old_cs csr do_write h next_pc)) s'.
Proof.
  intros Hc Hpre Hpost Hif Hcf Hlatch.
  unfold retire_csr_to. cbn [set_csr].
  eapply sail_counter_suffix_agrees; [exact Hc | now apply clock_gate_agrees |].
  cbn. rewrite Hlatch, (retire_gate_agrees old_cs s_pre p_pre Hpre Hif). reflexivity.
Qed.

Definition counter_suffix_state retired s :=
  tick_clock_state (retire_counter_state retired s).

Lemma counter_suffix_preserves_pc retired s :
  sail_pc (counter_suffix_state retired s) = sail_pc s.
Proof.
  unfold counter_suffix_state, sail_pc.
  rewrite tick_clock_lookup_other, retire_counter_lookup_other by reflexivity.
  reflexivity.
Qed.

Lemma counter_suffix_preserves_xread retired s r :
  sail_xread (counter_suffix_state retired s) r = sail_xread s r.
Proof.
  unfold counter_suffix_state, sail_xread.
  destruct (sail_xreg r) as [x|] eqn:Hx; [|reflexivity].
  pose proof (sail_xreg_ordinal_range r x Hx) as Hxrange.
  rewrite tick_clock_lookup_other, retire_counter_lookup_other; [reflexivity | ..].
  all: cbn [sail_mtime_reg sail_mcycle_reg sail_minstret_reg ST.register_beq];
    apply Z.eqb_neq;
    lazymatch goal with
    | |- ?ord <> ?dst =>
      let n := eval vm_compute in dst in change (ord <> n); lia
    end.
Qed.
