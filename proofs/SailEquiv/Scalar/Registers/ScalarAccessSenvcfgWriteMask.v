(** * Machine senvcfg write legalization in the configured FIOM profile *)
From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge ClockBridge
  PrivEquiv_MretSret IrqEquivMtiComposition IrqEquivSelect CsrEquiv_SupervisorVecSatp.

Open Scope Z_scope.

Definition senvcfg_fiom_only (value : word64) : Prop :=
  value = Z_to_bv 64 0 \/ value = Z_to_bv 64 1.

Local Lemma senvcfg_mask_bit j :
  bv_bit senvcfg_writable_mask j = N.eqb j 0.
Proof. destruct j as [|j]; [reflexivity|]. destruct j; reflexivity. Qed.

Theorem senvcfg_source_mask_fiom value :
  bv_and value senvcfg_writable_mask =
    if bv_bit value 0 then Z_to_bv 64 1 else Z_to_bv 64 0.
Proof.
  apply bv64_eq_by_testbit. intros j Hj.
  rewrite bv_bit_and_64 by exact Hj.
  rewrite senvcfg_mask_bit.
  destruct (N.eqb_spec j 0) as [-> | Hnonzero].
  - destruct (bv_bit value 0); reflexivity.
  - rewrite andb_false_r.
    destruct (bv_bit value 0).
    + change (false = bv_bit senvcfg_writable_mask j).
      rewrite senvcfg_mask_bit. symmetry. now apply N.eqb_neq.
    + change (false = Z.testbit 0 (Z.of_N j)). symmetry. apply Z.bits_0.
Qed.

Local Lemma senvcfg_sail_fiom value :
  Sail._get_SEnvcfg_FIOM value = Z_to_bv 1 (Z.b2z (bv_bit value 0)).
Proof.
  unfold Sail._get_SEnvcfg_FIOM, subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx.
  rewrite !MachineWord.cast_idx_refl.
  change (bv_extract 0 1 value = Z_to_bv 1 (Z.b2z (bv_bit value 0))).
  apply bv1_eq_of_bit. rewrite bv_bit_extract_gen by lia.
  change (bv_bit value 0 = bv_bit (Z_to_bv 1 (Z.b2z (bv_bit value 0))) 0).
  destruct (bv_bit value 0); reflexivity.
Qed.

Theorem sail_legalize_senvcfg_fiom_agrees old value :
  senvcfg_fiom_only old ->
  Sail.legalize_senvcfg old value = ST.returnM (bv_and value senvcfg_writable_mask).
Proof.
  intro Hold.
  assert (HLPE : Sail.hartSupports ST.Ext_Zicfilp = ST.returnM false)
    by (vm_compute; reflexivity).
  assert (HSSE : Sail.hartSupports ST.Ext_Zicfiss = ST.returnM false)
    by (vm_compute; reflexivity).
  assert (HCBZE : Sail.currentlyEnabled ST.Ext_Zicboz = ST.returnM false)
    by (vm_compute; reflexivity).
  assert (HCBC : Sail.currentlyEnabled ST.Ext_Zicbom = ST.returnM false)
    by (vm_compute; reflexivity).
  assert (HPMM : Sail.currentlyEnabled ST.Ext_Ssnpm = ST.returnM false)
    by (vm_compute; reflexivity).
  assert (HUKTE : Sail.currentlyEnabled ST.Ext_Svukte = ST.returnM false)
    by (vm_compute; reflexivity).
  unfold Sail.legalize_senvcfg, Sail.Mk_SEnvcfg.
  rewrite HLPE, HSSE, HCBZE, HCBC, HPMM, HUKTE.
  unfold ST.Defs.and_boolM.
  repeat (rewrite bind_returnM_m; cbn beta iota zeta).
  change Sail.sys_enable_writable_fiom with true.
  cbn iota.
  rewrite senvcfg_sail_fiom, senvcfg_source_mask_fiom.
  assert (Hfinish : forall fiom : bool,
    ST.returnM
      (Sail._update_SEnvcfg_UKTE
        (Sail._update_SEnvcfg_PMM
          (Sail._update_SEnvcfg_CBIE
            (Sail._update_SEnvcfg_CBCFE
              (Sail._update_SEnvcfg_CBZE
                (Sail._update_SEnvcfg_SSE
                  (Sail._update_SEnvcfg_LPE
                    (Sail._update_SEnvcfg_FIOM old (Z_to_bv 1 (Z.b2z fiom)))
                    (Z_to_bv 1 0))
                  (Z_to_bv 1 0))
                (Z_to_bv 1 0))
              (Z_to_bv 1 0))
            (Z_to_bv 2 0))
          (Sail._get_SEnvcfg_PMM old))
        (Z_to_bv 1 0)) =
    ST.returnM (if fiom then Z_to_bv 64 1 else Z_to_bv 64 0)).
  { intro fiom. destruct Hold as [-> | ->]; destruct fiom; vm_compute; reflexivity. }
  exact (Hfinish (bv_bit value 0)).
Qed.

Theorem source_csr_write_senvcfg_fiom cs value :
  exists cs',
    csr_write cs PrivM sup_senvcfg_addr value = Some cs' /\
    csr_senvcfg cs' = bv_and value senvcfg_writable_mask /\
    senvcfg_fiom_only (csr_senvcfg cs').
Proof.
  assert (Hwrite : exists cs',
    csr_write cs PrivM sup_senvcfg_addr value = Some cs' /\
    csr_senvcfg cs' = bv_and value senvcfg_writable_mask).
  { eexists. split; reflexivity. }
  destruct Hwrite as (cs' & Hwrite & Hresult).
  exists cs'. split; [exact Hwrite |]. split; [exact Hresult |].
  rewrite Hresult, senvcfg_source_mask_fiom.
  destruct (bv_bit value 0); [right | left]; reflexivity.
Qed.
