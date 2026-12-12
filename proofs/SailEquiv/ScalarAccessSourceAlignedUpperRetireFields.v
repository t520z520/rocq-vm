(** Pure source-state frame for an aligned width-4 upper-immediate/register
    retirement.  Applies at any source boundary; it contains no reset premise. *)
From Stdlib Require Import ZArith List Bool.
From stdpp Require Import gmap base numbers.
From stdpp Require Import bitvector.definitions decidable.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart CSR.
From RocqVM.Machine Require Import Virt.

Open Scope Z_scope.

Lemma scalar_source_aligned_upper_retire_fields
    (h : HartState) (ic : ICacheState) (rd : reg_id) (value : word64) :
  let h' := set_sbuf
    (retire_to
      (write_xreg (set_icache (set_tlb h (hart_tlb h)) ic) rd value)
      (bv_add_Z (hart_pc h) 4)) [] in
  hart_pc h' = bv_add_Z (hart_pc h) 4 /\
  hart_wait h' = hart_wait h /\
  hart_priv h' = hart_priv h /\
  csr_pmp (hart_csr h') = csr_pmp (hart_csr h) /\
  csr_mie (hart_csr h') = csr_mie (hart_csr h).
Proof.
  cbv zeta.
  unfold write_xreg.
  destruct (bool_decide (bv_unsigned rd = 0)); repeat split; reflexivity.
Qed.
