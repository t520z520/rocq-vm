From Stdlib Require Import List ZArith Lia Bool NArith.
From stdpp Require Import decidable bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailIrqUpdate IrqEquivSelect IrqEquivTimer
  IrqEquivTimerDispatch IrqEquivTimerProfile IrqEquivUpdateFull.

Open Scope Z_scope.
Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Definition sail_mip_raw (s : ST.regstate) : word64 :=
  ST.register_lookup r_mip s.

Local Lemma bv_bit_set_bit64 (w : word64) (i k : N) (v : bool) :
  (i < 64)%N -> (k < 64)%N ->
  bv_bit (bv_set_bit w i v) k =
  if N.eqb i k then v else bv_bit w k.
Proof.
  intros Hi Hk. destruct (N.eqb i k) eqn:Hik.
  - apply N.eqb_eq in Hik. subst. now apply bv_set_bit_same64.
  - apply N.eqb_neq in Hik. now apply bv_set_bit_other64.
Qed.

Lemma mip_sw_mask_bit (k : N) :
  (k = 1%N \/ k = 5%N \/ k = 9%N) ->
  bv_bit mip_sw_mask k = true.
Proof. intros [H | [H | H]]; subst k; vm_compute; reflexivity. Qed.

Lemma bv_bit_mip_sw_mask cs k (Hk : k = 1%N \/ k = 5%N \/ k = 9%N) :
  bv_bit (bv_and (csr_mip_sw cs) mip_sw_mask) k =
  bv_bit (csr_mip_sw cs) k.
Proof.
  rewrite bv_bit_and_64, (mip_sw_mask_bit k Hk). now rewrite andb_true_r.
Qed.

Lemma get_mip_bit1_exact cs irqs mtime :
  bv_bit (get_mip cs irqs mtime) 1 =
  orb (bv_bit (csr_mip_sw cs) 1) (irq_ssip irqs).
Proof.
  unfold get_mip.
  set (m0 := bv_and (csr_mip_sw cs) mip_sw_mask).
  destruct (sstc_enabled cs), (irq_ssip irqs); cbn beta iota zeta.
  all: repeat rewrite bv_bit_set_bit64 by lia; cbn [N.eqb Pos.eqb].
  all: unfold m0; rewrite ?bv_bit_mip_sw_mask by (left; reflexivity); cbn [orb];
    rewrite ?orb_true_r, ?orb_false_r; reflexivity.
Qed.

Lemma get_mip_bit5_exact cs irqs mtime :
  bv_bit (get_mip cs irqs mtime) 5 =
  if sstc_enabled cs
  then bool_decide (bv_unsigned (csr_stimecmp cs) <= bv_unsigned mtime)
  else bv_bit (csr_mip_sw cs) 5.
Proof.
  unfold get_mip.
  set (m0 := bv_and (csr_mip_sw cs) mip_sw_mask).
  destruct (sstc_enabled cs), (irq_ssip irqs); cbn beta iota zeta.
  all: repeat rewrite bv_bit_set_bit64 by lia; cbn [N.eqb Pos.eqb].
  - reflexivity.
  - reflexivity.
  - unfold m0. rewrite bv_bit_mip_sw_mask by (right; left; reflexivity).
    reflexivity.
  - unfold m0. rewrite bv_bit_mip_sw_mask by (right; left; reflexivity).
    reflexivity.
Qed.

Lemma get_mip_bit9_exact cs irqs mtime :
  bv_bit (get_mip cs irqs mtime) 9 =
  orb (bv_bit (csr_mip_sw cs) 9) (irq_seip irqs).
Proof.
  unfold get_mip.
  set (m0 := bv_and (csr_mip_sw cs) mip_sw_mask).
  destruct (sstc_enabled cs), (irq_ssip irqs); cbn beta iota zeta.
  all: repeat rewrite bv_bit_set_bit64 by lia; cbn [N.eqb Pos.eqb].
  all: unfold m0; rewrite ?bv_bit_mip_sw_mask by (right; right; reflexivity); cbn [orb];
    try reflexivity.
Qed.

(** The generated platform word contributes only the SIG MEIP/SEIP/SSIP
    fields at the interrupt positions used by this bridge. All one-bit input
    combinations are reduced symbolically after the finite bitvector bound. *)
Lemma sail_platform_input_bits (meip seip ssip : mword 1) :
  bv_bit (sail_platform_input meip seip ssip) 11 = bv_bit meip 0 /\
  bv_bit (sail_platform_input meip seip ssip) 9 = bv_bit seip 0 /\
  bv_bit (sail_platform_input meip seip ssip) 1 = bv_bit ssip 0 /\
  bv_bit (sail_platform_input meip seip ssip) 3 = false /\
  bv_bit (sail_platform_input meip seip ssip) 5 = false /\
  bv_bit (sail_platform_input meip seip ssip) 7 = false.
Proof.
  pose proof (bv_unsigned_in_range 1 meip) as Hm.
  pose proof (bv_unsigned_in_range 1 seip) as Hs.
  pose proof (bv_unsigned_in_range 1 ssip) as Hss.
  change (0 <= bv_unsigned meip < 2) in Hm.
  change (0 <= bv_unsigned seip < 2) in Hs.
  change (0 <= bv_unsigned ssip < 2) in Hss.
  destruct meip as [u Hu]; destruct seip as [v Hv]; destruct ssip as [w Hw];
    simpl in *.
  change (0 <= u < 2) in Hm. change (0 <= v < 2) in Hs.
  change (0 <= w < 2) in Hss.
  assert (Hu' : u = 0 \/ u = 1) by lia.
  assert (Hv' : v = 0 \/ v = 1) by lia.
  assert (Hw' : w = 0 \/ w = 1) by lia.
  destruct Hu' as [-> | ->]; destruct Hv' as [-> | ->]; destruct Hw' as [-> | ->];
    vm_compute; repeat split; reflexivity.
Qed.

Lemma sail_supported_mask_bit_preserved (i : mword 64) (k : N)
    (Hplat : bv_bit sail_platform_mask k = true) :
  bv_bit (sail_supported_mask i) k = bv_bit i k.
Proof.
  unfold sail_supported_mask. rewrite bv_bit_and_vec, Hplat.
  now rewrite andb_true_l.
Qed.

Lemma sail_platform_mask_supported_bits :
  bv_bit sail_platform_mask 1 = true /\
  bv_bit sail_platform_mask 3 = true /\
  bv_bit sail_platform_mask 5 = true /\
  bv_bit sail_platform_mask 7 = true /\
  bv_bit sail_platform_mask 9 = true /\
  bv_bit sail_platform_mask 11 = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma sail_mip_with_signals_bit1 s :
  bv_bit (sail_mip_with_signals s) 1 =
  orb (bv_bit (sail_mip_raw s) 1)
    (bv_bit (ST.register_lookup r_sig_ssip s) 0).
Proof.
  unfold sail_mip_with_signals, sail_mip_raw.
  rewrite bv_bit_or_vec.
  destruct sail_platform_mask_supported_bits as [H1 [H3 [H5 [H7 [H9 H11]]]]].
  rewrite (sail_supported_mask_bit_preserved _ _ H1).
  destruct (sail_platform_input_bits
    (ST.register_lookup r_sig_meip s)
    (ST.register_lookup r_sig_seip s)
    (ST.register_lookup r_sig_ssip s)) as [H11' [H9' [H1' [H3' [H5' H7']]]]].
  now rewrite H1'.
Qed.

Lemma sail_mip_with_signals_bit3 s :
  bv_bit (sail_mip_with_signals s) 3 = bv_bit (sail_mip_raw s) 3.
Proof.
  unfold sail_mip_with_signals, sail_mip_raw.
  rewrite bv_bit_or_vec.
  destruct sail_platform_mask_supported_bits as [H1 [H3 _]].
  rewrite (sail_supported_mask_bit_preserved _ _ H3).
  destruct (sail_platform_input_bits
    (ST.register_lookup r_sig_meip s)
    (ST.register_lookup r_sig_seip s)
    (ST.register_lookup r_sig_ssip s)) as [H11' [H9' [H1' [H3' [H5' H7']]]]].
  now rewrite H3', orb_false_r.
Qed.

Lemma sail_mip_with_signals_bit5 s :
  bv_bit (sail_mip_with_signals s) 5 = bv_bit (sail_mip_raw s) 5.
Proof.
  unfold sail_mip_with_signals, sail_mip_raw.
  rewrite bv_bit_or_vec.
  destruct sail_platform_mask_supported_bits as [H1 [H3 [H5 _]]].
  rewrite (sail_supported_mask_bit_preserved _ _ H5).
  destruct (sail_platform_input_bits
    (ST.register_lookup r_sig_meip s)
    (ST.register_lookup r_sig_seip s)
    (ST.register_lookup r_sig_ssip s)) as [H11' [H9' [H1' [H3' [H5' H7']]]]].
  now rewrite H5', orb_false_r.
Qed.

Lemma sail_mip_with_signals_bit7 s :
  bv_bit (sail_mip_with_signals s) 7 = bv_bit (sail_mip_raw s) 7.
Proof.
  unfold sail_mip_with_signals, sail_mip_raw.
  rewrite bv_bit_or_vec.
  destruct sail_platform_mask_supported_bits as [H1 [H3 [H5 [H7 _]]]].
  rewrite (sail_supported_mask_bit_preserved _ _ H7).
  destruct (sail_platform_input_bits
    (ST.register_lookup r_sig_meip s)
    (ST.register_lookup r_sig_seip s)
    (ST.register_lookup r_sig_ssip s)) as [H11' [H9' [H1' [H3' [H5' H7']]]]].
  now rewrite H7', orb_false_r.
Qed.

Lemma sail_mip_with_signals_bit9 s :
  bv_bit (sail_mip_with_signals s) 9 =
  orb (bv_bit (sail_mip_raw s) 9)
    (bv_bit (ST.register_lookup r_sig_seip s) 0).
Proof.
  unfold sail_mip_with_signals, sail_mip_raw.
  rewrite bv_bit_or_vec.
  destruct sail_platform_mask_supported_bits as [H1 [H3 [H5 [H7 [H9 _]]]]].
  rewrite (sail_supported_mask_bit_preserved _ _ H9).
  destruct (sail_platform_input_bits
    (ST.register_lookup r_sig_meip s)
    (ST.register_lookup r_sig_seip s)
    (ST.register_lookup r_sig_ssip s)) as [H11' [H9' [H1' [H3' [H5' H7']]]]].
  now rewrite H9'.
Qed.

Lemma sail_mip_with_signals_bit11 s :
  bv_bit (sail_mip_with_signals s) 11 =
  orb (bv_bit (sail_mip_raw s) 11)
    (bv_bit (ST.register_lookup r_sig_meip s) 0).
Proof.
  unfold sail_mip_with_signals, sail_mip_raw.
  rewrite bv_bit_or_vec.
  destruct sail_platform_mask_supported_bits as [H1 [H3 [H5 [H7 [H9 H11]]]]].
  rewrite (sail_supported_mask_bit_preserved _ _ H11).
  destruct (sail_platform_input_bits
    (ST.register_lookup r_sig_meip s)
    (ST.register_lookup r_sig_seip s)
    (ST.register_lookup r_sig_ssip s)) as [H11' [H9' [H1' [H3' [H5' H7']]]]].
  now rewrite H11'.
Qed.

(** Boundary correspondence at the six configured interrupt bits. The raw
    stored mip must retain software bits 1 and 9; STIP bit 5 is retained from
    software when STCE=0 and overwritten by the same timer comparison when
    STCE=1. Bits 3/7 are the generated MSIP/MTIP fills. Raw bit 11 must be
    clear because MEIP is supplied dynamically by SIG. *)
Record source_sail_mip_boundary
    (cs : CsrState) (irqs : IrqLines) (mtime : word64)
    (s : ST.regstate) : Prop := {
  ssmb_stce :
    sail_mip_stce s = sstc_enabled cs;
  ssmb_mtime : mtime = ST.register_lookup r_mtime s;
  ssmb_stimecmp :
    csr_stimecmp cs = ST.register_lookup r_stimecmp s;
  ssmb_stimecmp_compare :
    Sail.zopz0zIzJ_u (ST.register_lookup r_stimecmp s)
      (ST.register_lookup r_mtime s) =
    bool_decide (bv_unsigned (csr_stimecmp cs) <= bv_unsigned mtime);
  ssmb_msip_clint_sig :
    irq_msip irqs =
      orb (bv_bit (access_vec_dec (ST.register_lookup r_msip s) 0) 0)
        (bv_bit (ST.register_lookup r_sig_msip s) 0);
  ssmb_mtip_clint :
    irq_mtip irqs =
      Sail.zopz0zIzJ_u (ST.register_lookup r_mtimecmp s)
        (ST.register_lookup r_mtime s);
  ssmb_raw_ssip :
    bv_bit (sail_mip_raw s) 1 = bv_bit (csr_mip_sw cs) 1;
  ssmb_raw_seip :
    bv_bit (sail_mip_raw s) 9 = bv_bit (csr_mip_sw cs) 9;
  ssmb_raw_stip :
    bv_bit (sail_mip_raw s) 5 =
      if sstc_enabled cs
      then Sail.zopz0zIzJ_u (ST.register_lookup r_stimecmp s)
        (ST.register_lookup r_mtime s)
      else bv_bit (csr_mip_sw cs) 5;
  ssmb_raw_msip : bv_bit (sail_mip_raw s) 3 = irq_msip irqs;
  ssmb_raw_mtip : bv_bit (sail_mip_raw s) 7 = irq_mtip irqs;
  ssmb_raw_meip : bv_bit (sail_mip_raw s) 11 = false;
  ssmb_sig_meip :
    bv_bit (ST.register_lookup r_sig_meip s) 0 = irq_meip irqs;
  ssmb_sig_seip :
    bv_bit (ST.register_lookup r_sig_seip s) 0 = irq_seip irqs;
  ssmb_sig_ssip :
    bv_bit (ST.register_lookup r_sig_ssip s) 0 = irq_ssip irqs
}.

Theorem sail_mip_with_signals_matches_source_irq_bits fallback cs irqs mtime s :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  source_sail_mip_boundary cs irqs mtime s ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.read_mip ST.IncludePlatformInterrupts) s
      (sail_mip_with_signals s) s tr /\
    bv_bit (sail_mip_with_signals s) 1 = bv_bit (get_mip cs irqs mtime) 1 /\
    bv_bit (sail_mip_with_signals s) 3 = bv_bit (get_mip cs irqs mtime) 3 /\
    bv_bit (sail_mip_with_signals s) 5 = bv_bit (get_mip cs irqs mtime) 5 /\
    bv_bit (sail_mip_with_signals s) 7 = bv_bit (get_mip cs irqs mtime) 7 /\
    bv_bit (sail_mip_with_signals s) 9 = bv_bit (get_mip cs irqs mtime) 9 /\
    bv_bit (sail_mip_with_signals s) 11 = bv_bit (get_mip cs irqs mtime) 11.
Proof.
  intros HS Hrel.
  destruct (sail_read_mip_with_signals fallback s HS) as [tr Hrun].
  exists tr. split; [exact Hrun|].
  destruct Hrel as [Hstce Hmtime Hstimecmp Hcmp Hmsip Hmtip
    Hraw1 Hraw9 Hraw5 Hraw3 Hraw7 Hraw11 Hsig11 Hsig9 Hsig1].
  rewrite sail_mip_with_signals_bit1, Hraw1, Hsig1, get_mip_bit1_exact.
  rewrite sail_mip_with_signals_bit3, Hraw3, get_mip_bit3.
  rewrite sail_mip_with_signals_bit5, Hraw5, Hcmp, get_mip_bit5_exact.
  rewrite sail_mip_with_signals_bit7, Hraw7, get_mip_bit7.
  rewrite sail_mip_with_signals_bit9, Hraw9, Hsig9, get_mip_bit9_exact.
  rewrite sail_mip_with_signals_bit11, Hraw11, Hsig11, get_mip_bit11.
  repeat split; reflexivity.
Qed.
