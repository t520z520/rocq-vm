(** * Register frame through the scalar interrupt update and retirement sample *)
From Stdlib Require Import List.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailIrqUpdate IrqEquivTimerProfile IrqEquivUpdateFull ClockBridge
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition ScalarAccessUpdateMipSlot16Trace.
From SailStdpp Require Import Values Operators_mwords.

Theorem sail_scalar_sample_after_update_mip_register_frame board s mem updated trace r :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_beq r r_mip = false ->
  ST.register_beq r sail_minstret_increment_reg = false ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt)
    (s, mem) tt (updated, mem) trace ->
  ST.register_lookup r (sample_retirement_state updated) = ST.register_lookup r s.
Proof.
  intros HS Hr_mip Hr_sample Hrun.
  destruct (sail_update_mip_slot16_safe_run reject_effects s HS)
    as (expected & Hexpected & _).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexpected) as Hphysical.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hphysical) as (_ & Hstate & _).
  injection Hstate as ->.
  unfold sample_retirement_state, sail_mip_before_callback.
  now rewrite (register_lookup_set_other sail_minstret_increment_reg r),
              (register_lookup_set_other r_mip r).
Qed.

Corollary sail_scalar_sample_after_update_mip_preserves_misa board s mem updated trace :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt)
    (s, mem) tt (updated, mem) trace ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa (sample_retirement_state updated))) ('b"1") = true.
Proof.
  intros HS Hrun.
  rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem updated trace sail_r_misa
    HS eq_refl eq_refl Hrun).
  exact HS.
Qed.
