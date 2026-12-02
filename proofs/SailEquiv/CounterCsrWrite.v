From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailWordOps Bitfield ClockBridge.

Open Scope Z_scope.

Local Lemma bv0_unsigned (v : bv 0) : bv_unsigned v = 0.
Proof.
  pose proof (bv_unsigned_in_range 0 v) as Hb.
  change (0 <= bv_unsigned v < 1) in Hb. lia.
Qed.

Local Lemma update_full_counter (old value : word64) :
  @update_subrange_vec_dec 64 old 63 0 value = value.
Proof.
  unfold update_subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
  unfold MachineWord.update_slice.
  change (bv_concat 64
    (MachineWord.slice 0 old 64)
    (bv_concat 64 value (MachineWord.slice 0 old 0)) = value).
  apply bv_eq. rewrite (concat_unsigned_add 0 64), (concat_unsigned_add 64 0).
  rewrite !bv0_unsigned.
  change (0 * 2 ^ 64 + (bv_unsigned value * 1 + 0) = bv_unsigned value).
  ring.
Qed.

Definition write_minstret_state (s : ST.regstate) (v : word64) :=
  ST.register_set sail_minstret_increment_reg false
    (ST.register_set sail_minstret_reg v s).

(* A proof about Sail's actual RV64 CSR write dispatch, once the caller has
   passed privilege/access checks. The CSRRW/CSRRS/CSRRC bodies are separate. *)
Theorem sail_write_minstret_exact fallback s (v : word64) :
  exists tr, sail_run (with_registers fallback) (Sail.write_CSR (Z_to_bv 12 0xb02) v)
    s (@Values.Ok word64 unit v) (write_minstret_state s v) tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_minstret_reg) (fun old =>
      ST.Defs.bind (ST.Defs.write_reg sail_minstret_reg
        (@update_subrange_vec_dec 64 old 63 0 v)) (fun _ =>
        ST.Defs.bind (ST.Defs.write_reg sail_minstret_increment_reg false)
          (fun _ => ST.returnM (@Values.Ok word64 unit v)))))
    s (@Values.Ok word64 unit v) (write_minstret_state s v) tr).
  eexists. econstructor; [reflexivity |].
  cbn beta. rewrite update_full_counter.
  do 2 (econstructor; [reflexivity |]). constructor.
Qed.

Corollary sail_minstret_write_suppresses_retirement s v :
  retire_counter_state true (write_minstret_state s v) = write_minstret_state s v.
Proof.
  unfold retire_counter_state, write_minstret_state.
  now rewrite register_lookup_set_same.
Qed.

Definition countinhibit_write_value (v : word64) : word32 :=
  bv_and (bv_extract 0 32 v) (Z_to_bv 32 0xFFFFFFFD).

Lemma sail_legalize_mcountinhibit_agrees old v :
  Sail.legalize_mcountinhibit old v = countinhibit_write_value v.
Proof.
  unfold Sail.legalize_mcountinhibit, Sail.Mk_Counterin, countinhibit_write_value.
  rewrite sail_low32. reflexivity.
Qed.

Definition write_mcountinhibit_state s v :=
  ST.register_set sail_mcountinhibit_reg (countinhibit_write_value v) s.

Theorem sail_write_mcountinhibit_exact fallback s (v : word64) :
  exists tr, sail_run (with_registers fallback) (Sail.write_CSR (Z_to_bv 12 0x320) v)
    s (@Values.Ok word64 unit (@Sail.zero_extend' 32 64 (countinhibit_write_value v)))
    (write_mcountinhibit_state s v) tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_mcountinhibit_reg) (fun old =>
      ST.Defs.bind (ST.Defs.write_reg sail_mcountinhibit_reg
        (Sail.legalize_mcountinhibit old v)) (fun _ =>
        ST.Defs.bind (ST.Defs.read_reg sail_mcountinhibit_reg)
          (fun w => ST.returnM (@Values.Ok word64 unit (@Sail.zero_extend' 32 64 w))))))
    s (@Values.Ok word64 unit (@Sail.zero_extend' 32 64 (countinhibit_write_value v)))
    (write_mcountinhibit_state s v) tr).
  unfold write_mcountinhibit_state.
  eexists. econstructor; [reflexivity |].
  cbn beta. rewrite sail_legalize_mcountinhibit_agrees.
  econstructor; [reflexivity |].
  apply SailRunNext with (v := countinhibit_write_value v)
    (s1 := ST.register_set sail_mcountinhibit_reg (countinhibit_write_value v) s).
  - change (Some (ST.register_lookup sail_mcountinhibit_reg
      (ST.register_set sail_mcountinhibit_reg (countinhibit_write_value v) s),
      ST.register_set sail_mcountinhibit_reg (countinhibit_write_value v) s) =
      Some (countinhibit_write_value v,
        ST.register_set sail_mcountinhibit_reg (countinhibit_write_value v) s)).
    now rewrite register_lookup_set_same.
  - constructor.
Qed.

Lemma sail_mcountinhibit_write_preserves_latch s v :
  ST.register_lookup sail_minstret_increment_reg (write_mcountinhibit_state s v) =
  ST.register_lookup sail_minstret_increment_reg s.
Proof.
  apply (register_lookup_set_other sail_mcountinhibit_reg sail_minstret_increment_reg).
  reflexivity.
Qed.

Inductive CounterCsrWrite := WriteMcountinhibit | WriteMinstret.

Definition counter_csr_address which : csr_addr :=
  Z_to_bv 12 (match which with WriteMcountinhibit => 0x320 | WriteMinstret => 0xB02 end).

Definition counter_csr_sail_state which s v :=
  match which with
  | WriteMcountinhibit => write_mcountinhibit_state s v
  | WriteMinstret => write_minstret_state s v
  end.

Definition counter_csr_inc_ir which (old : CsrState) : bool :=
  match which with
  | WriteMcountinhibit => negb (bv_bit (csr_mcountinhibit old) 2)
  | WriteMinstret => false
  end.

Definition sail_counter_csr_write_and_account which v : ST.M unit :=
  ST.Defs.bind sail_sample_retirement (fun _ =>
    ST.Defs.bind (Sail.write_CSR (counter_csr_address which) v) (fun _ =>
      ST.Defs.bind (sail_retire_counter true) (fun _ => Sail.tick_clock tt))).

Local Lemma counter_csr_sail_lookup_other q which s v :
  ST.register_beq q sail_mcountinhibit_reg = false ->
  ST.register_beq q sail_minstret_reg = false ->
  ST.register_beq q sail_minstret_increment_reg = false ->
  ST.register_lookup q (counter_csr_sail_state which s v) = ST.register_lookup q s.
Proof.
  intros Hin Hret Hlatch. destruct which; cbn [counter_csr_sail_state].
  - unfold write_mcountinhibit_state. now rewrite register_lookup_set_other.
  - unfold write_minstret_state. now rewrite !register_lookup_set_other.
Qed.

Local Lemma counter_csr_write_relates which cs cs' s v :
  R_counters cs s ->
  R_counter_inhibit cs s ->
  csr_write cs PrivM (counter_csr_address which) v = Some cs' ->
  R_counters cs' (counter_csr_sail_state which s v) /\
  R_counter_inhibit cs' (counter_csr_sail_state which s v).
Proof.
  intros [Hcy Hir] Hinh Hwrite. unfold R_counter_inhibit in Hinh.
  destruct which; inversion Hwrite; subst cs'; clear Hwrite.
  all: split; [unfold R_counters; split | unfold R_counter_inhibit].
  all: cbn [counter_csr_sail_state];
    unfold write_mcountinhibit_state, write_minstret_state;
    rewrite ?register_lookup_set_other by reflexivity;
    rewrite ?register_lookup_set_same; assumption || reflexivity.
Qed.

(* Full update and accounting for two selected successful machine-mode CSR
   writes, not the instruction-level access check or rd/PC updates. *)
Theorem sail_counter_csr_write_and_account_agrees fallback which cs cs' s v :
  R_counters cs s ->
  R_counter_inhibit cs s ->
  csr_write cs PrivM (counter_csr_address which) v = Some cs' ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    (ST.register_lookup sail_priv_reg s) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s)
    (ST.register_lookup sail_priv_reg s) = ('b"0") ->
  exists s' tr,
    sail_run (with_registers fallback) (sail_counter_csr_write_and_account which v)
      s tt s' tr /\
    R_counters (bump_counters_with (negb (bv_bit (csr_mcountinhibit cs') 0))
      (counter_csr_inc_ir which cs) cs') s'.
Proof.
  intros Hc Hinh Hwrite Hcy Hir.
  set (s0 := sample_retirement_state s).
  set (s1 := counter_csr_sail_state which s0 v).
  assert (Hc0 : R_counters cs s0).
  { unfold R_counters, s0. rewrite !sample_retirement_lookup_other by reflexivity. exact Hc. }
  assert (Hinh0 : R_counter_inhibit cs s0).
  { unfold R_counter_inhibit, s0. rewrite sample_retirement_lookup_other by reflexivity. exact Hinh. }
  destruct (counter_csr_write_relates which cs cs' s0 v Hc0 Hinh0 Hwrite) as [Hc1 Hinh1].
  assert (Hcy1 : clock_gate s1 (ST.register_lookup sail_priv_reg s1) =
    negb (bv_bit (csr_mcountinhibit cs') 0)).
  { apply clock_gate_agrees; [exact Hinh1 |].
    unfold s1, s0.
    now rewrite !counter_csr_sail_lookup_other, !sample_retirement_lookup_other by reflexivity. }
  assert (Hir1 : (true && ST.register_lookup sail_minstret_increment_reg s1)%bool =
    counter_csr_inc_ir which cs).
  { unfold s1, s0. destruct which; cbn [counter_csr_sail_state andb counter_csr_inc_ir].
    - rewrite sail_mcountinhibit_write_preserves_latch, sample_retirement_latch.
      now apply retire_gate_agrees.
    - unfold write_minstret_state. apply (register_lookup_set_same sail_minstret_increment_reg). }
  destruct (sail_counter_suffix_agrees fallback true _ _ cs' s1 Hc1 Hcy1 Hir1)
    as (s' & ta & Ha & HR).
  destruct (sail_sample_retirement_exact fallback s) as [tp Hp].
  assert (Hcsr : exists out tw, sail_run (with_registers fallback)
    (Sail.write_CSR (counter_csr_address which) v) s0 out s1 tw).
  { destruct which; [destruct (sail_write_mcountinhibit_exact fallback s0 v) as [tw Hw] |
                    destruct (sail_write_minstret_exact fallback s0 v) as [tw Hw]];
      eexists _, tw; exact Hw. }
  destruct Hcsr as (out & tw & Hw).
  exists s', (tp ++ (tw ++ ta))%list. split; [|exact HR].
  unfold sail_counter_csr_write_and_account.
  eapply sail_run_bind; [exact Hp |]. eapply sail_run_bind; eassumption.
Qed.

Corollary sail_counter_csr_retire_to_agrees fallback which cs h next_pc s v :
  R_counters cs s ->
  R_counter_inhibit cs s ->
  csr_write cs PrivM (counter_csr_address which) v = Some (hart_csr h) ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    (ST.register_lookup sail_priv_reg s) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s)
    (ST.register_lookup sail_priv_reg s) = ('b"0") ->
  exists s' tr,
    sail_run (with_registers fallback) (sail_counter_csr_write_and_account which v)
      s tt s' tr /\
    R_counters (hart_csr (retire_csr_to cs (counter_csr_address which) true h next_pc)) s'.
Proof.
  intros Hc Hinh Hw Hcy Hir.
  pose proof (sail_counter_csr_write_and_account_agrees fallback which cs
    (hart_csr h) s v Hc Hinh Hw Hcy Hir) as H.
  destruct which; exact H.
Qed.
