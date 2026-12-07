(** * Machine interrupt-enable writes under the six implemented interrupt bits. *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate IrqEquivTimer
  CsrEquiv_PlainRw CsrEquiv_TrapCsrs PrivEquiv_MretSret IrqEquivMtiComposition IrqEquivSelect.

Import ListNotations.
Open Scope Z_scope.

Definition mie_write_old_supported (old : word64) : Prop :=
  forall j, bv_bit mie_mask j = false -> bv_bit old j = false.

Local Lemma mie_mask_bits (j : N) :
  bv_bit mie_mask j = ((j =? 1)%N || (j =? 3)%N || (j =? 5)%N ||
    (j =? 7)%N || (j =? 9)%N || (j =? 11)%N)%bool.
Proof.
  destruct (N.ltb_spec j 12) as [Hlo|Hhi].
  - assert (Hcases : j = 0%N \/ j = 1%N \/ j = 2%N \/ j = 3%N \/ j = 4%N \/
      j = 5%N \/ j = 6%N \/ j = 7%N \/ j = 8%N \/ j = 9%N \/ j = 10%N \/ j = 11%N) by lia.
    decompose [or] Hcases; subst j; reflexivity.
  - change (bv_bit mie_mask j) with (Z.testbit 2730 (Z.of_N j)).
    rewrite (proj1 (Z.bounded_iff_bits_nonneg 12 2730 ltac:(lia) ltac:(lia))
      ltac:(lia) (Z.of_N j) ltac:(lia)).
    rewrite (proj2 (N.eqb_neq j 1) ltac:(lia)).
    rewrite (proj2 (N.eqb_neq j 3) ltac:(lia)).
    rewrite (proj2 (N.eqb_neq j 5) ltac:(lia)).
    rewrite (proj2 (N.eqb_neq j 7) ltac:(lia)).
    rewrite (proj2 (N.eqb_neq j 9) ltac:(lia)).
    rewrite (proj2 (N.eqb_neq j 11) ltac:(lia)).
    reflexivity.
Qed.

Local Lemma mie_update_bit (word : word64) (bit : N) (field : bv 1) j :
  (bit < 64)%N -> (j < 64)%N ->
  bv_bit (bv_set_field word bit field) j =
    if (j =? bit)%N then bv_bit field 0 else bv_bit word j.
Proof.
  intros Hbit Hj. rewrite bv_bit_bv_set_field by lia.
  destruct (N.eqb_spec j bit) as [-> | Hne].
  - rewrite N.leb_refl, (proj2 (N.ltb_lt bit (bit + 1)%N) ltac:(lia)), N.sub_diag. reflexivity.
  - destruct (N.leb_spec bit j); destruct (N.ltb_spec j (bit + 1)%N);
      try reflexivity; lia.
Qed.

Local Definition mie_update_enabled (old value : word64) : word64 :=
  Sail._update_Minterrupts_VSSI
    (Sail._update_Minterrupts_VSTI
      (Sail._update_Minterrupts_VSEI
        (Sail._update_Minterrupts_SGEI
          (Sail._update_Minterrupts_SSI
            (Sail._update_Minterrupts_STI
              (Sail._update_Minterrupts_SEI
                (Sail._update_Minterrupts_MSI
                  (Sail._update_Minterrupts_MTI
                    (Sail._update_Minterrupts_MEI
                      (Sail._update_Minterrupts_LCOFI old ('b"0"))
                      (Sail._get_Minterrupts_MEI value))
                    (Sail._get_Minterrupts_MTI value))
                  (Sail._get_Minterrupts_MSI value))
                (Sail._get_Minterrupts_SEI value))
              (Sail._get_Minterrupts_STI value))
            (Sail._get_Minterrupts_SSI value))
          ('b"0"))
        ('b"0"))
      ('b"0"))
    ('b"0").

Local Ltac solve_mie_enabled_bit :=
    match goal with
    | |- bv_bit sail_platform_mask ?index && _ = _ =>
      replace (bv_bit sail_platform_mask index) with true by reflexivity
    end;
    cbn [N.eqb Pos.eqb orb];
    rewrite bv_bit_extract_gen by lia;
    now rewrite ?N.add_0_r, ?Bool.andb_true_l, ?Bool.andb_true_r.

Local Lemma mie_update_agrees old value :
  mie_write_old_supported old ->
  sail_supported_mask (mie_update_enabled old value) = bv_and value mie_mask.
Proof.
  intros Hsupported.
  apply bv64_eq_by_testbit. intros j Hj.
  unfold sail_supported_mask. rewrite bv_bit_and_vec, bv_bit_and_64 by lia.
  unfold mie_update_enabled, Sail._update_Minterrupts_VSSI, Sail._update_Minterrupts_VSTI,
    Sail._update_Minterrupts_VSEI, Sail._update_Minterrupts_SGEI, Sail._update_Minterrupts_SSI,
    Sail._update_Minterrupts_STI, Sail._update_Minterrupts_SEI, Sail._update_Minterrupts_MSI,
    Sail._update_Minterrupts_MTI, Sail._update_Minterrupts_MEI, Sail._update_Minterrupts_LCOFI,
    Sail._get_Minterrupts_SSI, Sail._get_Minterrupts_STI, Sail._get_Minterrupts_SEI,
    Sail._get_Minterrupts_MSI, Sail._get_Minterrupts_MTI, Sail._get_Minterrupts_MEI,
    update_subrange_vec_dec, subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx.
  rewrite !MachineWord.cast_idx_refl.
  change ((bv_bit sail_platform_mask j &&
    bv_bit
      (MachineWord.update_slice
        (MachineWord.update_slice
          (MachineWord.update_slice
            (MachineWord.update_slice
              (MachineWord.update_slice
                (MachineWord.update_slice
                  (MachineWord.update_slice
                    (MachineWord.update_slice
                      (MachineWord.update_slice
                        (MachineWord.update_slice
                          (MachineWord.update_slice old 13%N (Z_to_bv 1 0))
                          11%N (bv_extract 11%N 1%N value))
                        7%N (bv_extract 7%N 1%N value))
                      3%N (bv_extract 3%N 1%N value))
                    9%N (bv_extract 9%N 1%N value))
                  5%N (bv_extract 5%N 1%N value))
                1%N (bv_extract 1%N 1%N value))
              12%N (Z_to_bv 1 0))
            10%N (Z_to_bv 1 0))
          6%N (Z_to_bv 1 0))
        2%N (Z_to_bv 1 0)) j)%bool =
    (bv_bit value j && bv_bit mie_mask j)%bool).
  rewrite !update_slice_eq_bv_set_field by lia.
  rewrite !mie_update_bit by lia.
  rewrite mie_mask_bits.
  destruct (N.eqb_spec j 1) as [->|H1]; [solve_mie_enabled_bit|].
  destruct (N.eqb_spec j 3) as [->|H3]; [solve_mie_enabled_bit|].
  destruct (N.eqb_spec j 5) as [->|H5]; [solve_mie_enabled_bit|].
  destruct (N.eqb_spec j 7) as [->|H7]; [solve_mie_enabled_bit|].
  destruct (N.eqb_spec j 9) as [->|H9]; [solve_mie_enabled_bit|].
  destruct (N.eqb_spec j 11) as [->|H11]; [solve_mie_enabled_bit|].
  assert (Hold : bv_bit old j = false).
  { apply Hsupported. rewrite mie_mask_bits.
    rewrite (proj2 (N.eqb_neq j 1) H1),
      (proj2 (N.eqb_neq j 3) H3),
      (proj2 (N.eqb_neq j 5) H5),
      (proj2 (N.eqb_neq j 7) H7),
      (proj2 (N.eqb_neq j 9) H9),
      (proj2 (N.eqb_neq j 11) H11).
    reflexivity. }
  cbn [orb]. rewrite Hold.
  change (bv_bit ('b"0" : mword 1) 0) with false.
  repeat match goal with
  | |- context [N.eqb j ?index] => destruct (N.eqb j index)
  end; now rewrite !Bool.andb_false_r.
Qed.

Theorem sail_legalize_mie_agrees fallback s old value :
  mie_write_old_supported old ->
  (exists trace, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s trace) ->
  exists trace, sail_run (with_registers fallback)
    (Sail.legalize_mie old value) s (bv_and value mie_mask) s trace.
Proof.
  intros Hsupported (s_trace & HS).
  assert (Hcof : Sail.currentlyEnabled ST.Ext_Sscofpmf = ST.returnM false)
    by (vm_compute; reflexivity).
  assert (Hhypervisor : Sail.currentlyEnabled ST.Ext_H = ST.returnM false)
    by (vm_compute; reflexivity).
  unfold Sail.legalize_mie.
  rewrite Hcof, !Hhypervisor.
  rewrite bind_returnM_m. cbn beta iota zeta.
  destruct (supported_mask_any_runs fallback s (mie_update_enabled old value))
    as (mask_trace & Hmask).
  exists (s_trace ++ s_trace ++ s_trace ++ mask_trace)%list.
  do 3 (eapply sail_run_bind; [exact HS |]; cbn beta iota zeta).
  repeat rewrite bind_returnM_m. cbn beta iota zeta.
  change (sail_run (with_registers fallback)
    (Sail.supported_interrupts_mask (mie_update_enabled old value)) s
    (bv_and value mie_mask) s mask_trace).
  exact (eq_ind (sail_supported_mask (mie_update_enabled old value))
    (fun result => sail_run (with_registers fallback)
      (Sail.supported_interrupts_mask (mie_update_enabled old value)) s result s mask_trace)
    Hmask (bv_and value mie_mask) (mie_update_agrees old value Hsupported)).
Qed.


Lemma mie_write_masked_supported value :
  mie_write_old_supported (bv_and value mie_mask).
Proof.
  intros j Hj.
  destruct (N.ltb_spec j 64) as [Hin|Hout].
  - rewrite bv_bit_and_64 by exact Hin. now rewrite Hj, Bool.andb_false_r.
  - unfold bv_bit.
    pose proof (bv_unsigned_in_range 64 (bv_and value mie_mask)) as Hvalue.
    rewrite (proj1 (Z.bounded_iff_bits_nonneg 64 _ ltac:(lia) (proj1 Hvalue))
      (proj2 Hvalue) (Z.of_N j) ltac:(lia)).
    reflexivity.
Qed.

Theorem source_and_sail_mie_write_agree fallback cs s value :
  mie_write_old_supported (ST.register_lookup trap_mie_reg s) ->
  (exists trace, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s trace) ->
  exists cs' trace,
    csr_write cs PrivM trap_mie_addr value = Some cs' /\
    sail_run (with_registers fallback) (Sail.write_CSR trap_mie_addr value) s
      (@Values.Ok word64 unit (csr_mie cs'))
      (ST.register_set trap_mie_reg (csr_mie cs') s) trace.
Proof.
  intros Hold HS.
  assert (Hsource : exists cs',
    csr_write cs PrivM trap_mie_addr value = Some cs' /\
    csr_mie cs' = bv_and value mie_mask).
  { eexists. split; reflexivity. }
  destruct Hsource as (cs' & Hwrite & Hresult).
  destruct (sail_write_mie_exact fallback s value (bv_and value mie_mask)) as (tr & Hrun).
  { now apply sail_legalize_mie_agrees. }
  exists cs', tr. split; [exact Hwrite | now rewrite Hresult].
Qed.
