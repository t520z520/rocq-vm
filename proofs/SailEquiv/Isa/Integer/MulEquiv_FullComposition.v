From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode PMP Sv39 IntArith.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailWordOps Bitfield BareFetch FetchWordAgreement
  RamReadAdapter ClockBridge XRegBridge PCBridge SeqMacro SailMacro
  TryStepSuccess ActiveOpImm StepEquiv HartStateEquiv
  MulEquiv_Op MulEquiv_Macro MulEquiv_Decode MulEquiv_DecodeFull MulEquiv_Active.
From RocqVMProofs.SailEquiv Require SailPostlude SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

(* ------------------------------------------------------------------ *)
(* Encoding low bits and the non-compressed fetch shape.               *)
(* ------------------------------------------------------------------ *)

Local Ltac low_concat n m := rewrite (extract_concat_low n m) by lia.

Lemma encode_mul_low_two m rs1 rs2 rd :
  bv_extract 0 2 (encode_mul m rs1 rs2 rd) = Z_to_bv 2 3.
Proof.
  unfold encode_mul.
  low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N.
  low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply bv_eq. reflexivity.
Qed.

Lemma encode_mulw_low_two rs1 rs2 rd :
  bv_extract 0 2 (encode_mulw rs1 rs2 rd) = Z_to_bv 2 3.
Proof.
  unfold encode_mulw.
  low_concat 7%N 25%N. low_concat 5%N 20%N. low_concat 5%N 15%N.
  low_concat 3%N 12%N. low_concat 5%N 7%N.
  apply bv_eq. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Frames for the quiescent interrupt setup.                           *)
(* ------------------------------------------------------------------ *)

Local Lemma quiescent_irq_xread s r :
  sail_xread (quiescent_irq_state s) r = sail_xread s r.
Proof.
  unfold sail_xread. destruct (sail_xreg r) as [x|] eqn:Hx; [|reflexivity].
  apply sail_xreg_ordinal_range in Hx.
  unfold quiescent_irq_state.
  rewrite SailIrqUpdate.update_mip_state_lookup_other; [reflexivity |].
  cbn [SailIrqUpdate.r_mip ST.register_beq]. apply Z.eqb_neq.
  lazymatch goal with
  | |- ?ord <> ?dst =>
    let n := eval vm_compute in dst in change (ord <> n); lia
  end.
Qed.

Local Lemma quiescent_irq_preserves_opimm_state h s :
  R_opimm_initial h s -> R_opimm_initial h (quiescent_irq_state s).
Proof.
  intros [Hp Hx Hc Hinh Hcy Hir Ha Ht Hl].
  constructor.
  - unfold R_pc, sail_pc, quiescent_irq_state in *.
    now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - intro r. rewrite quiescent_irq_xread. apply Hx.
  - unfold R_counters, quiescent_irq_state in *.
    now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold R_counter_inhibit, quiescent_irq_state in *.
    now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state;
      now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state;
      now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state;
      now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state;
      now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state;
      now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
Qed.

Local Lemma sail_bare_fetch_profile_setup s pc r :
  sail_bare_fetch_profile s pc r ->
  sail_bare_fetch_profile (sample_retirement_state (quiescent_irq_state s)) pc r.
Proof.
  intros [Hpriv Hclint Hsig Hhtif Hmatch Hexec Hpmp].
  constructor;
    unfold quiescent_irq_state;
    rewrite ?sample_retirement_lookup_other,
      ?SailIrqUpdate.update_mip_state_lookup_other by reflexivity;
    assumption.
Qed.

Local Lemma aligned4_bit0 (pc : word64) :
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_bit pc 0 = false.
Proof.
  intro Hrem.
  assert (Hmod : bv_unsigned pc mod 4 = 0).
  { rewrite Z.rem_mod_nonneg in Hrem
      by (pose proof (bv_unsigned_in_range 64 pc); lia). exact Hrem. }
  unfold bv_bit. cbn [Z.of_N].
  rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 2 0) by lia.
  change (2 ^ 2) with 4. rewrite Hmod. reflexivity.
Qed.

Local Lemma not_compressed_low2 ram pc :
  is_compressed (ram_half ram pc) = false ->
  bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3.
Proof.
  intro Hnc. unfold is_compressed in Hnc.
  rewrite Bool.negb_false_iff, bool_decide_eq_true in Hnc.
  unfold ram_word32. rewrite (extract_concat_low 16 16) by lia.
  apply bv_eq. exact Hnc.
Qed.

Local Lemma misa_M_bit (v : mword 64) :
  Sail._get_Misa_M v = bv_extract 12 1 v.
Proof.
  unfold Sail._get_Misa_M, subrange_vec_dec.
  rewrite autocast_refl. unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl. reflexivity.
Qed.

Local Lemma misa_M_true_of_extract (v : mword 64) :
  bv_extract 12 1 v = Z_to_bv 1 1 ->
  @eq_vec 1 (Sail._get_Misa_M v) ('b"1") = true.
Proof.
  intro H. rewrite misa_M_bit, H. vm_compute. reflexivity.
Qed.

(* The current decoder API exposes register-only runs, parameterised by the
   [misa.M] read.  Embed them into the RAM-read handler used by the macro. *)
Local Lemma mul_decode_run_ram base size m op rs1 rs2 rd s ram
    (Hm : vm_mulop m = Some op)
    (Hmisa : bv_extract 12 1
      (ST.register_lookup (ST.R_bitvector_64 ST.misa) s) = Z_to_bv 1 1) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.ext_decode (encode_mul m rs1 rs2 rd))
      (s, ram) (ST.MUL (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, m))
      (s, ram) tr.
Proof.
  destruct (sail_decode_mul_run m op rs1 rs2 rd s Hm
    (misa_M_true_of_extract _ Hmisa)) as (tr & Hrun & _).
  exists tr. now apply (register_run_embeds_into_ram_reads base size ram).
Qed.

Local Lemma mulw_decode_run_ram base size rs1 rs2 rd s ram
    (Hmisa : bv_extract 12 1
      (ST.register_lookup (ST.R_bitvector_64 ST.misa) s) = Z_to_bv 1 1) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.ext_decode (encode_mulw rs1 rs2 rd))
      (s, ram) (ST.MULW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd))
      (s, ram) tr.
Proof.
  destruct (sail_decode_mulw_run rs1 rs2 rd s
    (misa_M_true_of_extract _ Hmisa)) as (tr & Hrun & _).
  exists tr. now apply (register_run_embeds_into_ram_reads base size ram).
Qed.

(* ------------------------------------------------------------------ *)
(* A generic fully discharged symbolic MUL/MULW macro.                 *)
(* ------------------------------------------------------------------ *)

Theorem decoded_mul_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (c : DecodedMul) (rd : reg_id)
    (r : ST.PMA_Region) (wordv : word32) :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  is_compressed (ram_half ram pc) = false ->
  ram_word32 ram pc = wordv ->
  decode32 wordv = Some (vm_mul_instr c rd) ->
  mul_decoded_ok c ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  sail_bare_fetch_profile s pc r ->
  (exists td, let s0 := sample_retirement_state (quiescent_irq_state s) in
    sail_run (registers_and_ram_reads base size) (Sail.ext_decode wordv)
      (s0, ram) (sail_mul c rd) (s0, ram) td) ->
  exists ic s' tr,
    let h' := retire_mul h c rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hwait Hint pc hi Hnc Hword Hvm Hok Hrem Hbare
    Hp0 Hp1 Hr4 Hr2 Hhi Hprof Hdecode.
  subst wordv.
  pose proof (sail_bare_fetch_profile_setup s pc r Hprof)
    as Hprof0.
  destruct Hprof0 as [Hpriv Hclint Hsig Hhtif Hmatch Hexec Hpmp].
  set (s_irq := quiescent_irq_state s).
  set (s0 := sample_retirement_state s_irq).
  assert (Hpc0 : sail_pc s0 = pc).
  { destruct Hinit as [Hpc _]. unfold R_pc in Hpc.
    unfold s0, s_irq, quiescent_irq_state, sail_pc.
    rewrite sample_retirement_lookup_other,
      SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
    symmetry. exact Hpc. }
  assert (Hfetch : exists tf, sail_run (registers_and_ram_reads base size)
    (Sail.fetch tt) (s0, ram) (ST.F_Base (ram_word32 ram pc)) (s0, ram) tf).
  { assert (Hlow : bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3)
      by (apply not_compressed_low2; exact Hnc).
    pose proof (sail_fetch_base_bare_machine base size s0 ram r) as Hfb.
    rewrite Hpc0 in Hfb.
    destruct (Hfb Hpriv Hr4 Hrem Hclint Hsig Hhtif Hmatch Hexec Hpmp Hlow)
      as [tf Htf].
    exists tf. exact Htf. }
  destruct Hfetch as [tf Hfetch].
  destruct Hdecode as [td Hdecode].
  pose proof Hinit as Hinit_saved.
  destruct Hinit as [Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help].
  destruct Hirq as [Hmip Hmie Hmsip Hsig0 Htm Hstce].
  destruct (SailIrqUpdate.update_mip_no_irq reject_effects s
    Hmip Hmsip Hsig0 Htm Hstce) as [tu Hu].
  pose proof (register_run_embeds_into_ram_reads base size ram
    _ _ _ _ _ _ Hu) as Hu'.
  set (p := ST.register_lookup sail_priv_reg s0).
  assert (Hmie0 : ST.register_lookup SailIrqUpdate.r_mie s0 =
    SailIrqUpdate.sail_zero64).
  { unfold s0, s_irq, quiescent_irq_state.
    now rewrite sample_retirement_lookup_other,
      SailIrqUpdate.update_mip_state_lookup_other by reflexivity. }
  destruct (SailIrqUpdate.dispatchInterrupt_quiescent_machine_runs base size
    s0 ram p Hmie0) as [ti Hi].
  destruct (SailIrqUpdate.prevent_reentrance_breakpoint_runs_ram base size
    s0 ram p) as [te He].
  destruct (fetch32_bare_ram cfg h ram base size
    (aligned4_bit0 pc Hrem) Hnc Hbare Hp0 Hp1 Hr2 Hhi) as (ic & Hf & Hb).
  unfold pc in Hvm.
  rewrite Hvm in Hf.
  destruct (quiescent_irq_preserves_opimm_state h s Hinit_saved)
    as [Hpc_i Hx_i Hc_i Hinh_i Hcy_i Hir_i Hactive_i Hnone_i Help_i].
  destruct (mul_macro_from_matching_fetch cfg irqs mtime h s s_irq
    base size ram step_no exit_wait (ram_word32 ram pc) c rd (fetch32_txns ram pc)
    (hart_tlb h) ic false tu ti te tf td
    Hpc_i Hx_i Hc_i Hinh_i Hcy_i Hir_i Hactive_i Hnone_i Help_i Hempty Hwait
    Hint Hf Hb Hok Hu' Hdecode Hi He Hfetch)
    as (s' & tr & Hhm & Hsm & Hram & Hp' & Hx' & Hc' & Htm').
  unfold s_irq, quiescent_irq_state in Htm'.
  rewrite SailIrqUpdate.update_mip_state_lookup_other in Htm' by reflexivity.
  exists ic, s', tr. cbv zeta.
  exact (conj Hhm (conj Hsm (conj Hram (conj Hp' (conj Hx' (conj Hc' Htm')))))).
Qed.

(* ------------------------------------------------------------------ *)
(* Symbolic MUL (MUL / MULH / MULHSU / MULHU).                         *)
(* ------------------------------------------------------------------ *)

Theorem mul_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (m : ST.mul_op) (op : MulDivOp)
    (rs1 rs2 rd : reg_id) r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_mul m rs1 rs2 rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  vm_mulop m = Some op ->
  bv_extract 12 1 (ST.register_lookup (ST.R_bitvector_64 ST.misa) s) =
    Z_to_bv 1 1 ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_mul h (DMul op m rs1 rs2) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hwait Hint pc hi word Hword Hrem Hbare Hp0 Hp1
    Hr4 Hr2 Hhi Hm Hmisa Hprof.
  set (c := DMul op m rs1 rs2).
  assert (Hnc : is_compressed (ram_half ram pc) = false).
  { apply ram_word32_not_compressed. rewrite Hword. apply encode_mul_low_two. }
  assert (Hvm : decode32 word = Some (vm_mul_instr c rd)).
  { subst c word. cbn [vm_mul_instr].
    now apply (vm_decode_mul m op rs1 rs2 rd Hm). }
  assert (Hok : mul_decoded_ok c).
  { subst c. cbn [mul_decoded_ok]. exact Hm. }
  assert (Hdec : exists td,
    let s0 := sample_retirement_state (quiescent_irq_state s) in
    sail_run (registers_and_ram_reads base size) (Sail.ext_decode word)
      (s0, ram) (sail_mul c rd) (s0, ram) td).
  { subst c word.
    assert (Hmisa0 : bv_extract 12 1
      (ST.register_lookup (ST.R_bitvector_64 ST.misa)
        (sample_retirement_state (quiescent_irq_state s))) = Z_to_bv 1 1).
    { unfold quiescent_irq_state.
      rewrite sample_retirement_lookup_other,
        SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
      exact Hmisa. }
    destruct (mul_decode_run_ram base size m op rs1 rs2 rd
      (sample_retirement_state (quiescent_irq_state s)) ram Hm Hmisa0)
      as [td Htd].
    exists td. exact Htd. }
  eapply (decoded_mul_bare_quiescent_macro_full cfg irqs mtime h s
    base size ram step_no exit_wait c rd r word
    Hinit Hirq Hempty Hwait Hint Hnc Hword Hvm Hok Hrem Hbare Hp0 Hp1
    Hr4 Hr2 Hhi Hprof Hdec).
Qed.

(* ------------------------------------------------------------------ *)
(* Symbolic MULW.                                                     *)
(* ------------------------------------------------------------------ *)

Theorem mulw_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (rs1 rs2 rd : reg_id) r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_mulw rs1 rs2 rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  bv_extract 12 1 (ST.register_lookup (ST.R_bitvector_64 ST.misa) s) =
    Z_to_bv 1 1 ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_mul h (DMulW rs1 rs2) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hwait Hint pc hi word Hword Hrem Hbare Hp0 Hp1
    Hr4 Hr2 Hhi Hmisa Hprof.
  set (c := DMulW rs1 rs2).
  assert (Hnc : is_compressed (ram_half ram pc) = false).
  { apply ram_word32_not_compressed. rewrite Hword. apply encode_mulw_low_two. }
  assert (Hvm : decode32 word = Some (vm_mul_instr c rd)).
  { subst c word. cbn [vm_mul_instr].
    now apply vm_decode_mulw. }
  assert (Hok : mul_decoded_ok c).
  { subst c. cbn [mul_decoded_ok]. reflexivity. }
  assert (Hdec : exists td,
    let s0 := sample_retirement_state (quiescent_irq_state s) in
    sail_run (registers_and_ram_reads base size) (Sail.ext_decode word)
      (s0, ram) (sail_mul c rd) (s0, ram) td).
  { subst c word.
    assert (Hmisa0 : bv_extract 12 1
      (ST.register_lookup (ST.R_bitvector_64 ST.misa)
        (sample_retirement_state (quiescent_irq_state s))) = Z_to_bv 1 1).
    { unfold quiescent_irq_state.
      rewrite sample_retirement_lookup_other,
        SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
      exact Hmisa. }
    destruct (mulw_decode_run_ram base size rs1 rs2 rd
      (sample_retirement_state (quiescent_irq_state s)) ram Hmisa0)
      as [td Htd].
    exists td. exact Htd. }
  eapply (decoded_mul_bare_quiescent_macro_full cfg irqs mtime h s
    base size ram step_no exit_wait c rd r word
    Hinit Hirq Hempty Hwait Hint Hnc Hword Hvm Hok Hrem Hbare Hp0 Hp1
    Hr4 Hr2 Hhi Hprof Hdec).
Qed.

(* ------------------------------------------------------------------ *)
(* Step-level corollaries from [R_bare_boundary].                      *)
(* ------------------------------------------------------------------ *)

Corollary mul_bare_step `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (m : ST.mul_op) (op : MulDivOp)
    (rs1 rs2 rd : reg_id) r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_mul m rs1 rs2 rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  vm_mulop m = Some op ->
  bv_extract 12 1 (ST.register_lookup (ST.R_bitvector_64 ST.misa) s) =
    Z_to_bv 1 1 ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_mul h (DMul op m rs1 rs2) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hbare Hsel pc hi word Hword Hrem Hbaref Hp0 Hp1 Hr4 Hr2 Hhi Hm
    Hmisa Hprof.
  pose proof (R_bare_boundary_opimm_initial h s Hbare) as Hinit.
  pose proof (R_bare_boundary_irqs_quiescent h s Hbare) as Hirq.
  pose proof (R_hart_sbuf_nil h s (R_bare_boundary_hart h s Hbare)) as Hempty.
  pose proof (R_bare_boundary_wait h s Hbare) as Hwait.
  apply (mul_bare_quiescent_macro_full cfg irqs mtime h s base size ram
    step_no exit_wait m op rs1 rs2 rd r Hinit Hirq Hempty Hwait Hsel);
    assumption.
Qed.

Corollary mulw_bare_step `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (rs1 rs2 rd : reg_id) r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_mulw rs1 rs2 rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  bv_extract 12 1 (ST.register_lookup (ST.R_bitvector_64 ST.misa) s) =
    Z_to_bv 1 1 ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_mul h (DMulW rs1 rs2) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hbare Hsel pc hi word Hword Hrem Hbaref Hp0 Hp1 Hr4 Hr2 Hhi
    Hmisa Hprof.
  pose proof (R_bare_boundary_opimm_initial h s Hbare) as Hinit.
  pose proof (R_bare_boundary_irqs_quiescent h s Hbare) as Hirq.
  pose proof (R_hart_sbuf_nil h s (R_bare_boundary_hart h s Hbare)) as Hempty.
  pose proof (R_bare_boundary_wait h s Hbare) as Hwait.
  apply (mulw_bare_quiescent_macro_full cfg irqs mtime h s base size ram
    step_no exit_wait rs1 rs2 rd r Hinit Hirq Hempty Hwait Hsel);
    assumption.
Qed.
