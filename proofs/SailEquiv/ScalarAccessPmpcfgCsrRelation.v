(** * Pointwise source relation for PMP configuration CSR writes *)
From Stdlib Require Import Fin ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import PMP CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge HartStateEquiv
  ScalarAccessPmpcfgRegisterWrite ScalarAccessPmpcfgCsrWrite.

Open Scope Z_scope.

Definition scalar_pmpcfg_source_base (second : bool) : nat :=
  if second then 8%nat else 0%nat.

Local Lemma scalar_pmpcfg_register_write_entries_other s base i v count r :
  ST.register_beq r scalar_sail_pmpcfg_reg = false ->
  ST.register_lookup r (scalar_pmpcfg_register_write_entries s base i v count) =
    ST.register_lookup r s.
Proof.
  intro Hr. revert s i.
  induction count as [|count IH]; intros s i; [reflexivity|].
  cbn [scalar_pmpcfg_register_write_entries]. rewrite IH.
  unfold scalar_pmpcfg_register_write_entry. now rewrite register_lookup_set_other.
Qed.

Lemma scalar_pmpcfg_register_write_state_other second s v r :
  ST.register_beq r scalar_sail_pmpcfg_reg = false ->
  ST.register_lookup r (scalar_pmpcfg_register_write_state second s v) =
    ST.register_lookup r s.
Proof. unfold scalar_pmpcfg_register_write_state. apply scalar_pmpcfg_register_write_entries_other. Qed.

Theorem scalar_pmpcfg_csr_write_preserves_pmp_relation second cs cs' s v :
  R_pmp cs s ->
  csr_write cs PrivM (scalar_pmpcfg_csr_addr second) v = Some cs' ->
  R_pmp cs' (scalar_pmpcfg_register_write_state second s v).
Proof.
  intros [Hcfg Haddr] Hsource.
  assert (Hcsr : csr_pmp cs' = write_pmpcfg_8 (csr_pmp cs) (scalar_pmpcfg_source_base second) v).
  { destruct second; inversion Hsource; reflexivity. }
  constructor.
  - intro i.
    specialize (Hcfg i).
    set (n := proj1_sig (Fin.to_nat i)) in *.
    assert (Hn : (n < 16)%nat) by exact (proj2_sig (Fin.to_nat i)).
    set (base := scalar_pmpcfg_source_base second).
    assert (Hbase : scalar_pmpcfg_register_base second = Z.of_nat base)
      by (destruct second; reflexivity).
    change (pmp_cfg (csr_pmp cs') i =
      scalar_pmpcfg_register_at (scalar_pmpcfg_register_write_state second s v) (Z.of_nat n)).
    change (pmp_cfg (csr_pmp cs) i = scalar_pmpcfg_register_at s (Z.of_nat n)) in Hcfg.
    rewrite scalar_pmpcfg_register_write_state_at, <- Hcfg, Hbase, Hcsr by lia.
    change ((if (Nat.leb base n && Nat.ltb n (base + 8))%bool then
      legalize_pmpcfg_byte (pmp_cfg (csr_pmp cs) i)
        (bv_extract (N.of_nat (((n - base) * 8)%nat)) 8 v)
      else pmp_cfg (csr_pmp cs) i) =
      if decide (Z.of_nat base <= Z.of_nat n < Z.of_nat base + 8) then
        legalize_pmpcfg_byte (pmp_cfg (csr_pmp cs) i)
          (bv_extract (Z.to_N (8 * (Z.of_nat n - Z.of_nat base))) 8 v)
      else pmp_cfg (csr_pmp cs) i).
    destruct (decide (Z.of_nat base <= Z.of_nat n < Z.of_nat base + 8)) as [Hin|Hout].
    + assert (Htests : (Nat.leb base n && Nat.ltb n (base + 8))%bool = true).
      { apply andb_true_iff. split; [apply Nat.leb_le|apply Nat.ltb_lt]; lia. }
      assert (Hindex : N.of_nat (((n - base) * 8)%nat) = Z.to_N (8 * (Z.of_nat n - Z.of_nat base))).
      { apply N2Z.inj. rewrite Z2N.id by lia.
        rewrite nat_N_Z, Nat2Z.inj_mul, Nat2Z.inj_sub by lia. cbn. lia. }
      rewrite Htests, Hindex. try rewrite decide_True by lia. reflexivity.
    + assert (Htests : (Nat.leb base n && Nat.ltb n (base + 8))%bool = false).
      { apply Bool.not_true_is_false. intro Htests.
        apply andb_true_iff in Htests as [Hlo Hhi].
        apply Nat.leb_le in Hlo. apply Nat.ltb_lt in Hhi. lia. }
      rewrite Htests. try rewrite decide_False by lia. reflexivity.
  - intro i.
    rewrite Hcsr. change (pmp_addr (csr_pmp cs) i =
      sail_pmpaddr_at (scalar_pmpcfg_register_write_state second s v) i).
    unfold sail_pmpaddr_at.
    rewrite scalar_pmpcfg_register_write_state_other by reflexivity. apply Haddr.
Qed.
