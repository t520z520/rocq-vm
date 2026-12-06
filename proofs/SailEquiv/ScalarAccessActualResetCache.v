(** * Cache and clock observations of the checked generated reset fixture *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  ActualResetRHart HartStateEquiv ScalarAccessDirectTranslationCache
  Sv39EquivTlbInvariant Sv39EquivTlbHit.

Open Scope Z_scope.

Local Lemma scalar_actual_reset_tlb_value :
  ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) ActualResetRHart.actual_reset_final =
    vector_init 64 None.
Proof.
  apply ActualResetRHart.reset_vec_eq. vm_compute. reflexivity.
Qed.

Local Lemma scalar_actual_reset_tlb_slot slot :
  vec_access_dec
    (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) ActualResetRHart.actual_reset_final)
    slot = None.
Proof.
  transitivity (vec_access_dec
    (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb)
      (sail_sv39_tlb_reset_regs ActualResetRHart.actual_reset_final)) slot).
  - rewrite scalar_actual_reset_tlb_value. unfold sail_sv39_tlb_reset_regs.
    now rewrite ST.register_lookup_set.
  - apply sail_sv39_tlb_reset_slots.
Qed.

Theorem scalar_actual_reset_establishes_direct_cache :
  let h := init_hart_state ActualResetRHart.reset_pc ActualResetRHart.reset_dtb 0 in
  let s := ActualResetRHart.actual_reset_final in
  R_hart h s /\ R_scalar_direct_translation_cache (hart_tlb h) s.
Proof.
  intros h s. split; [exact actual_reset_establishes_full_R_hart|].
  change (R_scalar_direct_translation_cache (∅ : TlbState) ActualResetRHart.actual_reset_final).
  constructor.
  - split; intros slot sent Hvalid Hread Hstage;
      rewrite scalar_actual_reset_tlb_slot in Hread; discriminate.
  - intros slot sent Hvalid Hread Hstage.
    rewrite scalar_actual_reset_tlb_slot in Hread. discriminate.
  - intros e Hin. apply elem_of_empty in Hin. contradiction.
  - intros e e' Hin. apply elem_of_empty in Hin. contradiction.
  - intros slot sent Hvalid Hread. rewrite scalar_actual_reset_tlb_slot in Hread. discriminate.
Qed.

Theorem scalar_actual_reset_clock_filters_clear :
  let s := ActualResetRHart.actual_reset_final in
  ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s = Z_to_bv 64 0 /\
  ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s = Z_to_bv 64 0.
Proof. split; apply bv_eq; vm_compute; reflexivity. Qed.
