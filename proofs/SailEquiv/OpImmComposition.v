From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps PMP Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge PCBridge
  DecodedBaseALU DecodeEquiv_OpImm SeqMacro ClockBridge BareFetch RamReadAdapter.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVM.Base Require Import BitOps.

Open Scope Z_scope.

Local Lemma opimm_bind_return {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

(* A common instruction word is enough for this fragment: the Sail suffix
   explicitly calls ext_decode rather than taking an instruction AST as input.
   The caller still supplies the fetch and prepares Sail's fall-through PC. *)
Theorem opimm_word_hart_and_sail `{FloatOps} cfg irqs mtime fallback h s
    (op : ST.iop) (imm : bv 12) (rs rd : reg_id) txns len tlb ic base size ram :
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let word := encode_opimm op imm rs rd in
  fetch_instr cfg h txns (FetchOk len word (decode32 word) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  let h' := retire_base_alu h (BaseImm op imm rs) rd tlb ic len in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.ext_decode word) (fun ins =>
        ST.Defs.bind (Sail.execute ins) (fun _ => Sail.tick_pc tt)))
      s tt s' tr /\
    R_pc h' s' /\ R_xregs h' s'.
Proof.
  intros HR Hnext Hempty Hw Hi word Hfetch Hbus h'.
  unfold word in *. rewrite vm_decode_opimm in Hfetch.
  rewrite sail_decode_opimm.
  exact (decoded_base_alu_hart_and_sail cfg irqs mtime fallback h s
    (BaseImm op imm rs) rd txns len (encode_opimm op imm rs rd) tlb ic
    base size ram HR Hnext Hempty Hw Hi Hfetch Hbus).
Qed.

Definition sail_opimm_dispatch_suffix (word : word32) : ST.M unit :=
  ST.Defs.bind (Sail.ext_decode word) (fun ins =>
    ST.Defs.bind (ST.Defs.bind (Sail.execute ins) (fun _ => Sail.tick_pc tt))
      (fun _ => SailPostlude.sail_account_with_dispatch true)).

(* This variant includes the real disabled-trigger dispatch/clear postlude.
   The pending-trigger bookkeeping invariant is explicit at PC commit. *)
Theorem opimm_word_dispatch_suffix_agrees `{FloatOps} cfg irqs mtime fallback h s
    (op : ST.iop) (imm : bv 12) (rs rd : reg_id) txns len tlb ic base size ram :
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let word := encode_opimm op imm rs rd in
  fetch_instr cfg h txns (FetchOk len word (decode32 word) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  let s_body := base_alu_pc_state h s (BaseImm op imm rs) rd in
  R_counters (hart_csr h) s_body ->
  clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0) ->
  ST.register_lookup sail_minstret_increment_reg s_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2) ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  let h' := retire_base_alu h (BaseImm op imm rs) rd tlb ic len in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_run (with_registers fallback) (sail_opimm_dispatch_suffix word) s tt s' tr /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s'.
Proof.
  intros HR Hnext Hempty Hw Hi word Hfetch Hbus s_body Hc Hcy Hir Hnone h'.
  unfold word in *. rewrite vm_decode_opimm in Hfetch.
  destruct (decoded_base_alu_hart_and_sail_exact cfg irqs mtime fallback h s
    (BaseImm op imm rs) rd txns len (encode_opimm op imm rs rd) tlb ic
    base size ram HR Hnext Hempty Hw Hi Hfetch Hbus) as (tb & Hmacro & Hrun & Hpc & Hx).
  fold s_body in Hrun, Hpc, Hx. fold h' in Hmacro, Hpc, Hx.
  destruct (SailPostlude.sail_counter_dispatch_suffix_agrees fallback true _ _
    (hart_csr h) s_body Hc Hcy Hir Hnone) as (ta & Ha & HC).
  exists (SailPostlude.account_dispatch_state true s_body), (tb ++ ta)%list.
  split; [exact Hmacro |]. split.
  - unfold sail_opimm_dispatch_suffix. rewrite sail_decode_opimm, opimm_bind_return.
    change (sail_run (with_registers fallback)
      (ST.Defs.bind
        (ST.Defs.bind (Sail.execute (sail_base_alu (BaseImm op imm rs) rd)) (fun _ => Sail.tick_pc tt))
        (fun _ => SailPostlude.sail_account_with_dispatch true))
      s tt (SailPostlude.account_dispatch_state true s_body) (tb ++ ta)%list).
    eapply sail_run_bind; eassumption.
  - split; [unfold R_pc; now rewrite SailPostlude.account_dispatch_preserves_pc |].
    split; [intro r; now rewrite SailPostlude.account_dispatch_preserves_xread |].
    assert (Hcsr : hart_csr h' = bump_counters true (hart_csr h)).
    { unfold h', retire_base_alu, retire_to, write_xreg.
      destruct (decidable.bool_decide _); reflexivity. }
    rewrite Hcsr. exact HC.
Qed.

Lemma ram_opimm_not_compressed ram pc op imm rs rd :
  ram_word32 ram pc = encode_opimm op imm rs rd ->
  is_compressed (ram_half ram pc) = false.
Proof.
  intro H. apply ram_word32_not_compressed. rewrite H. apply encode_opimm_low_two.
Qed.

Lemma fetch_opimm_bare_ram cfg h ram base size op imm rs rd :
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_opimm op imm rs rd in
  ram_word32 ram pc = word ->
  bv_bit pc 0 = false ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  exists ic,
    fetch_instr cfg h (fetch32_txns ram pc) (FetchOk 4 word (decode32 word) (hart_tlb h) ic) /\
    bus_txns_step (ram_bus_step base size) (fetch32_txns ram pc) ram ram.
Proof.
  intros pc hi word Hword Halign Hbare Hplo Hphi Hrlo Hrhi.
  pose proof (ram_opimm_not_compressed ram pc op imm rs rd Hword) as Hnon.
  destruct (fetch32_bare_ram cfg h ram base size Halign Hnon Hbare Hplo Hphi Hrlo Hrhi)
    as [ic [Hf Hb]].
  fold pc in Hf. rewrite Hword in Hf.
  exists ic. now split.
Qed.

(* This composition includes counter accounting, but is still a factored
   suffix: the prelude must establish the prepared PC and retirement latch. *)
Definition sail_opimm_execute_accounted (ins : ST.instruction) : ST.M unit :=
  ST.Defs.bind
    (ST.Defs.bind (Sail.execute ins) (fun _ => Sail.tick_pc tt))
    (fun _ => ST.Defs.bind (sail_retire_counter true) (fun _ => Sail.tick_clock tt)).

Definition sail_opimm_counter_suffix (word : word32) : ST.M unit :=
  ST.Defs.bind (Sail.ext_decode word) sail_opimm_execute_accounted.

Theorem opimm_word_counter_suffix `{FloatOps} cfg irqs mtime fallback h s
    (op : ST.iop) (imm : bv 12) (rs rd : reg_id) txns len tlb ic base size ram :
  R_xregs h s ->
  sail_nextpc s = bv_add_Z (hart_pc h) len ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let word := encode_opimm op imm rs rd in
  fetch_instr cfg h txns (FetchOk len word (decode32 word) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  let s_body := base_alu_pc_state h s (BaseImm op imm rs) rd in
  R_counters (hart_csr h) s_body ->
  clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0) ->
  ST.register_lookup sail_minstret_increment_reg s_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2) ->
  let h' := retire_base_alu h (BaseImm op imm rs) rd tlb ic len in
  exists tr,
    let s' := counter_suffix_state true s_body in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_run (with_registers fallback) (sail_opimm_counter_suffix word) s tt s' tr /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s'.
Proof.
  intros HR Hnext Hempty Hw Hi word Hfetch Hbus s_body Hc Hcy Hir h'.
  unfold word in *. rewrite vm_decode_opimm in Hfetch.
  destruct (decoded_base_alu_hart_and_sail_exact cfg irqs mtime fallback h s
    (BaseImm op imm rs) rd txns len (encode_opimm op imm rs rd) tlb ic
    base size ram HR Hnext Hempty Hw Hi Hfetch Hbus) as (tb & Hmacro & Hrun & Hpc & Hx).
  fold s_body in Hrun, Hpc, Hx. fold h' in Hmacro, Hpc, Hx.
  destruct (sail_retire_counter_exact fallback true s_body) as [ti Hri].
  destruct (sail_tick_clock_exact fallback (retire_counter_state true s_body)) as [tc Htick].
  exists (tb ++ (ti ++ tc))%list. cbv zeta.
  split; [exact Hmacro |]. split.
  - unfold sail_opimm_counter_suffix, sail_opimm_execute_accounted.
    rewrite sail_decode_opimm, opimm_bind_return. eapply sail_run_bind; [exact Hrun |].
    eapply sail_run_bind; eassumption.
  - split; [unfold R_pc; now rewrite counter_suffix_preserves_pc |].
    split; [intro r; now rewrite counter_suffix_preserves_xread |].
    assert (Hcsr : hart_csr h' = bump_counters true (hart_csr h)).
    { unfold h', retire_base_alu, retire_to, write_xreg.
      destruct (decidable.bool_decide _); reflexivity. }
    rewrite Hcsr. destruct Hc as [Hcycle Hinst].
    unfold counter_suffix_state, R_counters, bump_counters, bump_counters_with.
    split; cbn [set_counters].
    + rewrite tick_clock_mcycle, retire_counter_preserves_clock_gate,
        retire_counter_lookup_other, Hcy, Hcycle by reflexivity. reflexivity.
    + rewrite tick_clock_preserves_minstret, retire_counter_minstret, Hir, Hinst. reflexivity.
Qed.

Definition opimm_initial_state s :=
  put_sail_nextpc (sample_retirement_state s) (bv_add_Z (sail_pc s) 4).

Definition sail_opimm_from_word (word : word32) : ST.M unit :=
  ST.Defs.bind (Sail.ext_decode word) (fun ins =>
    ST.Defs.bind sail_prepare_fallthrough32 (fun _ => sail_opimm_execute_accounted ins)).

Definition sail_opimm_after_fetch (word : word32) : ST.M unit :=
  ST.Defs.bind sail_sample_retirement (fun _ => sail_opimm_from_word word).

Local Lemma opimm_initial_pc s :
  sail_pc (sample_retirement_state s) = sail_pc s.
Proof. apply (sample_retirement_lookup_other sail_pc_reg). reflexivity. Qed.

Local Lemma opimm_after_body_lookup q h s c rd :
  ST.register_beq q sail_pc_reg = false ->
  ST.register_beq q sail_nextpc_reg = false ->
  (forall x, sail_xreg rd = Some x ->
    ST.register_beq q (ST.R_bitvector_64 x) = false) ->
  ST.register_lookup q (base_alu_pc_state h (opimm_initial_state s) c rd) =
  ST.register_lookup q (sample_retirement_state s).
Proof.
  intros Hp Hn Hx. unfold base_alu_pc_state, opimm_initial_state,
    put_sail_pc, put_sail_nextpc.
  rewrite register_lookup_set_other, sail_xwrite_lookup_other by assumption.
  now apply register_lookup_set_other.
Qed.

(* Resolve the concrete register buckets first, then use the symbolic
   ordinal interval for x1--x31. No enumeration of instruction operands. *)
Local Ltac solve_opimm_frame :=
  first [reflexivity |
    let x := fresh "x" in let Hord := fresh "Hord" in
    intros x Hord; apply sail_xreg_ordinal_range in Hord;
    cbn [sail_mcycle_reg sail_minstret_reg sail_minstret_increment_reg
         sail_mcountinhibit_reg sail_priv_reg ST.register_beq];
    first [reflexivity |
      apply Z.eqb_neq;
      lazymatch goal with
      | |- ?dst <> ?ord =>
        let n := eval vm_compute in dst in change (n <> ord); lia
      end]].

(* A common word lets the Sail suffix prepare its own nextPC. Start from the
   exact sampled state so that a separate fetch proof can be interposed. *)
Theorem opimm_from_sampled_agrees `{FloatOps} cfg irqs mtime fallback h s
    (op : ST.iop) (imm : bv 12) (rs rd : reg_id) txns tlb ic base size ram :
  R_pc h s ->
  R_xregs h s ->
  R_counters (hart_csr h) s ->
  R_counter_inhibit (hart_csr h) s ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    (ST.register_lookup sail_priv_reg s) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s)
    (ST.register_lookup sail_priv_reg s) = ('b"0") ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let word := encode_opimm op imm rs rd in
  fetch_instr cfg h txns (FetchOk 4 word (decode32 word) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  let h' := retire_base_alu h (BaseImm op imm rs) rd tlb ic 4 in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_run (with_registers fallback) (sail_opimm_from_word word)
      (sample_retirement_state s) tt s' tr /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s'.
Proof.
  intros Hpc Hx Hc Hinh Hcy Hir Hempty Hw Hi word Hf Hb h'.
  set (s0 := opimm_initial_state s).
  set (s1 := base_alu_pc_state h s0 (BaseImm op imm rs) rd).
  assert (Hx0 : R_xregs h s0).
  { intro r. unfold s0, opimm_initial_state.
    rewrite nextpc_write_preserves_xread, sample_retirement_preserves_xread. apply Hx. }
  assert (Hnext : sail_nextpc s0 = bv_add_Z (hart_pc h) 4).
  { unfold s0, opimm_initial_state. rewrite sail_nextpc_put_nextpc. now rewrite Hpc. }
  assert (Hc1 : R_counters (hart_csr h) s1).
  { unfold s1, s0, R_counters in *. destruct Hc as [Hcycle Hinst].
    split; rewrite opimm_after_body_lookup, sample_retirement_lookup_other by solve_opimm_frame;
      assumption. }
  assert (Hcy1 : clock_gate s1 (ST.register_lookup sail_priv_reg s1) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  { unfold s1, s0, clock_gate.
    rewrite !opimm_after_body_lookup, !sample_retirement_lookup_other by solve_opimm_frame.
    exact (clock_gate_agrees (hart_csr h) s (ST.register_lookup sail_priv_reg s) Hinh Hcy). }
  assert (Hir1 : ST.register_lookup sail_minstret_increment_reg s1 =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)).
  { unfold s1, s0. rewrite opimm_after_body_lookup by solve_opimm_frame.
    rewrite sample_retirement_latch. now apply retire_gate_agrees. }
  destruct (opimm_word_counter_suffix cfg irqs mtime fallback h s0 op imm rs rd txns
    4 tlb ic base size ram Hx0 Hnext Hempty Hw Hi Hf Hb Hc1 Hcy1 Hir1)
    as (tb & Hmacro & Hrun & Hpc' & Hx' & Hc').
  destruct (sail_prepare_fallthrough32_exact fallback (sample_retirement_state s)) as [tr2 Hft].
  rewrite opimm_initial_pc in Hft.
  eexists _, (tr2 ++ tb)%list. split; [exact Hmacro |].
  split; [|exact (conj Hpc' (conj Hx' Hc'))].
  unfold sail_opimm_from_word, sail_opimm_counter_suffix in *.
  unfold word in *.
  rewrite sail_decode_opimm, opimm_bind_return in Hrun |- *.
  eapply sail_run_bind; [exact Hft | exact Hrun].
Qed.

Theorem opimm_after_fetch_agrees `{FloatOps} cfg irqs mtime fallback h s
    (op : ST.iop) (imm : bv 12) (rs rd : reg_id) txns tlb ic base size ram :
  R_pc h s ->
  R_xregs h s ->
  R_counters (hart_csr h) s ->
  R_counter_inhibit (hart_csr h) s ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    (ST.register_lookup sail_priv_reg s) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s)
    (ST.register_lookup sail_priv_reg s) = ('b"0") ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let word := encode_opimm op imm rs rd in
  fetch_instr cfg h txns (FetchOk 4 word (decode32 word) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  let h' := retire_base_alu h (BaseImm op imm rs) rd tlb ic 4 in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_run (with_registers fallback) (sail_opimm_after_fetch word) s tt s' tr /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s'.
Proof.
  intros Hpc Hx Hc Hinh Hcy Hir Hempty Hw Hint word Hf Hb h'.
  destruct (opimm_from_sampled_agrees cfg irqs mtime fallback h s op imm rs rd txns
    tlb ic base size ram Hpc Hx Hc Hinh Hcy Hir Hempty Hw Hint Hf Hb)
    as (s' & tb & Hmacro & Hafter & HR).
  destruct (sail_sample_retirement_exact fallback s) as [tr1 Hr].
  exists s', (tr1 ++ tb)%list. split; [exact Hmacro |].
  split; [|exact HR].
  unfold sail_opimm_after_fetch. eapply sail_run_bind; eassumption.
Qed.

Corollary opimm_bare_ram_after_fetch_agrees `{FloatOps} cfg irqs mtime fallback h s
    (op : ST.iop) (imm : bv 12) (rs rd : reg_id) base size ram :
  R_pc h s ->
  R_xregs h s ->
  R_counters (hart_csr h) s ->
  R_counter_inhibit (hart_csr h) s ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    (ST.register_lookup sail_priv_reg s) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s)
    (ST.register_lookup sail_priv_reg s) = ('b"0") ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_opimm op imm rs rd in
  ram_word32 ram pc = word ->
  bv_bit pc 0 = false ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  exists ic s' tr,
    let h' := retire_base_alu h (BaseImm op imm rs) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram (fetch32_txns ram pc) h' ram /\
    sail_run (with_registers fallback) (sail_opimm_after_fetch word) s tt s' tr /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s'.
Proof.
  intros Hpc Hx Hc Hinh Hcy Hir Hempty Hw Hint pc hi word Hword
    Halign Hbare Hplo Hphi Hrlo Hrhi.
  destruct (fetch_opimm_bare_ram cfg h ram base size op imm rs rd Hword
    Halign Hbare Hplo Hphi Hrlo Hrhi)
    as [ic [Hf Hb]].
  exists ic.
  exact (opimm_after_fetch_agrees cfg irqs mtime fallback h s op imm rs rd
    (fetch32_txns ram pc) (hart_tlb h) ic base size ram Hpc Hx Hc Hinh Hcy Hir
    Hempty Hw Hint Hf Hb).
Qed.

(* A fetch-only run can now be inserted at its actual position relative to
   retirement sampling and decode. Its effect on registers is explicitly
   framed; this does not assert that every Sail fetch has that frame. *)
(* [None] denotes a path outside this fragment, not a modeled trap or the
   waiting boolean returned by try_step. *)
Definition sail_opimm_with_fetch (fetch : ST.M ST.FetchResult) : ST.M (option unit) :=
  ST.Defs.bind sail_sample_retirement (fun _ =>
    ST.Defs.bind fetch (fun result =>
      match Sail.ext_fetch_hook result with
      | ST.F_Base word => ST.Defs.bind (sail_opimm_from_word word) (fun _ => ST.returnM (Some tt))
      | _ => ST.returnM None
      end)).

Theorem opimm_with_framed_fetch_agrees `{FloatOps} cfg irqs mtime h s
    (op : ST.iop) (imm : bv 12) (rs rd : reg_id) txns tlb ic base size ram
    (fetch : ST.M ST.FetchResult) :
  R_pc h s ->
  R_xregs h s ->
  R_counters (hart_csr h) s ->
  R_counter_inhibit (hart_csr h) s ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
    (ST.register_lookup sail_priv_reg s) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s)
    (ST.register_lookup sail_priv_reg s) = ('b"0") ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let word := encode_opimm op imm rs rd in
  fetch_instr cfg h txns (FetchOk 4 word (decode32 word) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  (exists trf, sail_run (registers_and_ram_reads base size) fetch
    (sample_retirement_state s, ram) (ST.F_Base word) (sample_retirement_state s, ram) trf) ->
  let h' := retire_base_alu h (BaseImm op imm rs) rd tlb ic 4 in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_run (registers_and_ram_reads base size) (sail_opimm_with_fetch fetch)
      (s, ram) (Some tt) (s', ram) tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s'.
Proof.
  intros Hpc Hx Hc Hinh Hcy Hir Hempty Hw Hint word Hf Hb [tf Hfetch] h'.
  destruct (opimm_from_sampled_agrees cfg irqs mtime reject_effects h s op imm rs rd
    txns tlb ic base size ram Hpc Hx Hc Hinh Hcy Hir Hempty Hw Hint Hf Hb)
    as (s' & tb & Hmacro & Hafter & HR).
  destruct (sail_sample_retirement_exact reject_effects s) as [tr1 Hr].
  set (tr := (tr1 ++ (tf ++ tb))%list).
  assert (Hrun : sail_run (registers_and_ram_reads base size) (sail_opimm_with_fetch fetch)
      (s, ram) (Some tt) (s', ram) tr).
  { unfold sail_opimm_with_fetch, tr. eapply sail_run_bind.
    - exact (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hr).
    - eapply sail_run_bind; [exact Hfetch |].
      replace tb with (tb ++ nil)%list by apply app_nil_r.
      eapply sail_run_bind.
      + exact (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hafter).
      + constructor. }
  exists s', tr. split; [exact Hmacro |].
  split; [exact Hrun |]. split; [|exact HR].
  exact (proj1 (registers_and_ram_reads_sound _ _ _ _ _ _ _ _ Hrun)).
Qed.
