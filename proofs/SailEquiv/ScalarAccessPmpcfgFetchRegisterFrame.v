(** * Registers preserved between the clocked round entry and CSR execution *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge IrqEquivTimerProfile
  JumpAlignment HartStateEquiv ScalarAccessUpdateMipRegisterFrame ScalarAccessFetchSlot16Trace
  ScalarAccessSplitFetchSlot16Trace ScalarAccessPmpSlot16Trace.

Open Scope Z_scope.

Lemma sail_scalar_sample_after_update_mip_preserves_privilege board s mem updated trace :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt)
    (s, mem) tt (updated, mem) trace ->
  ST.register_lookup sail_priv_reg (sample_retirement_state updated) =
    ST.register_lookup sail_priv_reg s.
Proof.
  intros HS Hrun.
  exact (sail_scalar_sample_after_update_mip_register_frame board s mem updated trace
    sail_priv_reg HS eq_refl eq_refl Hrun).
Qed.

Lemma sail_csr_nextpc_preserves_privilege s nextpc :
  ST.register_lookup sail_priv_reg (put_sail_nextpc s nextpc) =
    ST.register_lookup sail_priv_reg s.
Proof.
  unfold put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity.
Qed.

Lemma sail_scalar_aligned_base_fetch_frame board mem s word bytes_trace result final trace :
  let effects := sail_scalar_physical_effects board in
  let pc := sail_pc s in
  Z.rem (bv_unsigned pc) 4 = 0 ->
  Sail.isRVC (@subrange_vec_dec 32 word 15 0) = ST.returnM false ->
  sail_run effects (Sail.fetch_bytes pc pc 4) (s, mem)
    (ST.FetchBytes_Success (width := 4) word) (s, mem) bytes_trace ->
  Forall scalar_pmp_slot16_event_safe bytes_trace ->
  sail_run effects (Sail.fetch tt) (s, mem) result final trace ->
  final = (s, mem) /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros effects pc Halign Hbase Hread Hsafe Hrun.
  destruct (sail_scalar_fetch_aligned_base_from_safe_bytes board mem s s word bytes_trace
    Halign Hbase Hread Hsafe) as (expected & Hexpected & Hsafe_expected).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexpected) as (_ & Hstate & ->).
  exact (conj Hstate Hsafe_expected).
Qed.

Lemma sail_scalar_split_base_fetch_frame board mem s lo hi low_trace high_trace result final trace :
  let effects := sail_scalar_physical_effects board in
  let pc := sail_pc s in
  Z.rem (bv_unsigned pc) 4 = 2 ->
  sail_misa_c_enabled s ->
  bv_extract 0 2 lo = Z_to_bv 2 3 ->
  sail_run effects (Sail.fetch_bytes pc pc 2)
    (s, mem) (ST.FetchBytes_Success (width := 2) lo) (s, mem) low_trace ->
  sail_run effects (Sail.fetch_bytes pc (@add_vec_int 64 pc 2) 2)
    (s, mem) (ST.FetchBytes_Success (width := 2) hi) (s, mem) high_trace ->
  Forall scalar_pmp_slot16_event_safe low_trace ->
  Forall scalar_pmp_slot16_event_safe high_trace ->
  sail_run effects (Sail.fetch tt) (s, mem) result final trace ->
  final = (s, mem) /\ Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros effects pc Halign Hc Hbase Hlo Hhi Hsafe_lo Hsafe_hi Hrun.
  destruct (sail_scalar_fetch_halfword_base_from_safe_halves board mem s s s lo
    (ST.FetchBytes_Success (width := 2) hi) low_trace high_trace
    Halign Hc Hbase eq_refl Hlo Hhi Hsafe_lo Hsafe_hi)
    as (expected & Hexpected & Hsafe_expected).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexpected) as (_ & Hstate & ->).
  exact (conj Hstate Hsafe_expected).
Qed.

Lemma sail_scalar_sample_after_update_mip_preserves_pmp_relation board cs s mem updated trace :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt)
    (s, mem) tt (updated, mem) trace ->
  R_pmp cs s ->
  R_pmp cs (sample_retirement_state updated).
Proof.
  intros HS Hrun [Hcfg Haddr].
  constructor; intro i.
  - unfold sail_pmpcfg_at. rewrite (sail_scalar_sample_after_update_mip_register_frame
      board s mem updated trace (ST.R_vector_64_bitvector_8 ST.pmpcfg_n)
      HS eq_refl eq_refl Hrun).
    exact (Hcfg i).
  - unfold sail_pmpaddr_at. rewrite (sail_scalar_sample_after_update_mip_register_frame
      board s mem updated trace (ST.R_vector_64_bitvector_64 ST.pmpaddr_n)
      HS eq_refl eq_refl Hrun).
    exact (Haddr i).
Qed.
