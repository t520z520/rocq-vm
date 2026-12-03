(** * Instruction-body equivalence for [MRET] and [SRET]

    Proves execution-body equivalence between Sail ([Sail.execute (ST.MRET tt)]
    and [Sail.execute (ST.SRET tt)] under [with_registers reject_effects]) and
    RocqVM ([exec_mret] / [exec_sret] in [src/ISA/CSR.v]) under [R_hart].
    The final relation installs Sail's [nextPC] as the architectural PC.
    Fetch, interrupt selection, retirement accounting, and the clock are
    outside this body-level result.

    {b Real source-level differences & exact profile hypotheses:}

    1. {b [mepc]/[sepc] alignment ([align_pc] vs raw [csr_mepc]/[csr_sepc]):}
       Sail's [prepare_xret_target] calls [get_xepc] -> [align_pc], which
       clears bit 0 when [currentlyEnabled Ext_Zca] ([misa.C = 1]) or bits
       [1:0] when [misa.C = 0].  RocqVM [exec_mret]/[exec_sret] return
       [csr_mepc cs]/[csr_sepc cs] directly without masking low bits.
       Hypothesis: [epc_aligned (csr_misa cs) (csr_mepc cs)] (resp. [csr_sepc cs]).

    2. {b [mstatus.MPP] reserved encoding and [mstatus.MPV] (MRET):}
       Sail decodes [(mstatus.MPP, if MPP = 0b11 then 0 else mstatus.MPV)] via
       [privLevel_bits_forwards], raising [internal_error] on [MPP = 0b10] and
       entering virtual modes when [MPV = 1] and [MPP <> 0b11]; Sail also
       clears [mstatus.MPV] (bit 39).  RocqVM [exec_mret] maps [MPP = 0b10] to
       [PrivU] and does not model [MPV].
       Hypotheses: [bv_extract 11 2 (csr_mstatus cs) <> Z_to_bv 2 2] and
       [bv_bit (csr_mstatus cs) 39 = false].

    3. {b [misa.U] for [MRET] and [misa.S] for [SRET]:}
       Sail sets [mstatus.MPP] to [User] if [currentlyEnabled Ext_U] ([misa.U = 1])
       and [Machine] otherwise; RocqVM [exec_mret] always sets [MPP] to [PrivU].
       Sail checks [currentlyEnabled Ext_S] ([misa.S = 1]) on [SRET]; RocqVM
       [Step_SRET] does not check [misa.S].
       Hypotheses: [bv_bit (csr_misa cs) 20 = true] for [MRET], and
       [bv_bit (csr_misa cs) 18 = true] for [SRET].

    4. {b [mstatus.SD] recomputation ([mstatus_sync_sd]):}
       RocqVM [exec_mret]/[exec_sret] apply [mstatus_sync_sd] (syncing bit 63
       from [FS == 3]).  Sail's [execute_MRET]/[execute_SRET] do not touch
       [mstatus.SD] or [mstatus.FS].
       Hypothesis: [mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs].
*)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable numbers bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailPostlude PCBridge XRegBridge MachineRegisterEquiv
  HartStateEquiv JumpAlignment Sv39Equiv TrapEquivProjection ClockBridge.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Import ListNotations.
Open Scope Z_scope.
Local Notation "m >>= k" := (ST.Defs.bind m k) (at level 50, left associativity).

(* ------------------------------------------------------------------ *)
(* Bitfield, update_slice, and privilege bridges                       *)
(* ------------------------------------------------------------------ *)

Lemma bv_unsigned_Z_to_bv_eq n z :
  bv_unsigned (Z_to_bv n z) = bv_wrap n z.
Proof. reflexivity. Qed.

Lemma bv64_eq_by_testbit (a b : bv 64) :
  (forall j : N, (j < 64)%N -> bv_bit a j = bv_bit b j) ->
  a = b.
Proof.
  intro Hab.
  apply bv_eq, Z.bits_inj_iff'; intros i Hi.
  destruct (Z.ltb_spec i 64) as [Hi64|Hi64].
  - specialize (Hab (Z.to_N i) ltac:(lia)).
    unfold bv_bit in Hab.
    rewrite Z2N.id in Hab by lia.
    exact Hab.
  - pose proof (bv_unsigned_in_range 64 a) as Ha.
    pose proof (bv_unsigned_in_range 64 b) as Hb.
    rewrite !(proj1 (Z.bounded_iff_bits_nonneg 64 _ (ltac:(lia)) (proj1 Ha)) (proj2 Ha) i ltac:(lia)).
    rewrite !(proj1 (Z.bounded_iff_bits_nonneg 64 _ (ltac:(lia)) (proj1 Hb)) (proj2 Hb) i ltac:(lia)).
    reflexivity.
Qed.

Lemma bv_bit_bv_set_field (w : bv 64) (lo k : N) (v : bv k) (j : N)
    (Hk : (lo + k <= 64)%N) (Hj : (j < 64)%N) :
  bv_bit (bv_set_field w lo v) j =
  if (lo <=? j)%N && (j <? lo + k)%N then bv_bit v (j - lo)%N else bv_bit w j.
Proof.
  unfold bv_bit, bv_set_field.
  rewrite bv_unsigned_Z_to_bv_eq.
  unfold bv_wrap, bv_modulus.
  change (Z.of_N 64) with 64.
  rewrite Z.testbit_mod_pow2 by lia.
  rewrite (proj2 (Z.ltb_lt (Z.of_N j) 64) ltac:(lia)).
  cbn [andb].
  rewrite Z.lor_spec, Z.land_spec, Z.lnot_spec by lia.
  rewrite !Z.shiftl_spec by lia.
  destruct (N.leb_spec lo j) as [Hlo|Hlo]; destruct (N.ltb_spec j (lo + k)) as [Hhi|Hhi]; cbn.
  - assert (Hones : Z.testbit (Z.ones (Z.of_N k)) (Z.of_N j - Z.of_N lo) = true).
    { apply Z.ones_spec_low. lia. }
    rewrite Hones. cbn [negb].
    rewrite Bool.andb_false_r, Bool.orb_false_l.
    rewrite N2Z.inj_sub by lia. reflexivity.
  - assert (Hones : Z.testbit (Z.ones (Z.of_N k)) (Z.of_N j - Z.of_N lo) = false).
    { apply Z.ones_spec_high. lia. }
    pose proof (bv_unsigned_in_range k v) as Hv.
    assert (Hvbit : Z.testbit (bv_unsigned v) (Z.of_N j - Z.of_N lo) = false).
    { eapply (proj1 (Z.bounded_iff_bits_nonneg (Z.of_N k) (bv_unsigned v) ltac:(lia) (proj1 Hv)));
        [exact (proj2 Hv) | lia]. }
    rewrite Hones, Hvbit. cbn [negb].
    rewrite Bool.andb_true_r, Bool.orb_false_r. reflexivity.
  - assert (Hneg : Z.of_N j - Z.of_N lo < 0) by lia.
    rewrite !(Z.testbit_neg_r _ _ Hneg).
    cbn [negb]. rewrite Bool.andb_true_r, Bool.orb_false_r. reflexivity.
  - exfalso. lia.
Qed.

Lemma bv_bit_via_extract {W} (w : bv W) (j : N) :
  bv_bit w j = Z.testbit (bv_unsigned (bv_extract j 1 w)) 0.
Proof.
  unfold bv_bit.
  rewrite bv_extract_unsigned.
  unfold bv_wrap, bv_modulus.
  change (Z.of_N 1) with 1.
  rewrite Z.testbit_mod_pow2 by lia.
  change (0 <? 1) with true. cbn [andb].
  rewrite Z.shiftr_spec by lia.
  rewrite Z.add_0_l. reflexivity.
Qed.

Lemma bv_extract_1_in_range {W} (w : bv W) (lo k j : N)
    (Hlo : (lo <= j)%N) (Hhi : (j < lo + k)%N) :
  bv_extract j 1 w = bv_extract (j - lo) 1 (bv_extract lo k w).
Proof.
  apply bv_eq, Z.bits_inj_iff'; intros i Hi.
  rewrite !bv_extract_unsigned.
  unfold bv_wrap, bv_modulus.
  change (Z.of_N 1) with 1.
  rewrite !Z.testbit_mod_pow2 by lia.
  destruct (Z.ltb_spec i 1) as [Hi1|Hi1]; [|reflexivity].
  rewrite !Z.shiftr_spec by lia.
  rewrite Z.testbit_mod_pow2 by lia.
  replace (i + Z.of_N (j - lo) <? Z.of_N k) with true
    by (symmetry; apply Z.ltb_lt; rewrite N2Z.inj_sub by lia; lia).
  rewrite Z.shiftr_spec by lia.
  replace (i + Z.of_N (j - lo) + Z.of_N lo) with (i + Z.of_N j)
    by (rewrite N2Z.inj_sub by lia; lia).
  reflexivity.
Qed.

Lemma update_slice_eq_bv_set_field (w : bv 64) (lo k : N) (v : bv k)
    (Hk : (lo + k <= 64)%N) :
  MachineWord.update_slice w lo v = bv_set_field w lo v.
Proof.
  apply bv64_eq_by_testbit; intros j Hj.
  rewrite bv_bit_bv_set_field by assumption.
  destruct (N.leb_spec lo j) as [Hlo|Hlo]; destruct (N.ltb_spec j (lo + k)) as [Hhi|Hhi]; cbn.
  - rewrite bv_bit_via_extract, (bv_extract_1_in_range _ lo k j) by lia.
    rewrite extract_update_slice_same by lia.
    rewrite <- bv_bit_via_extract. reflexivity.
  - rewrite bv_bit_via_extract, extract_update_slice_other by lia.
    rewrite <- bv_bit_via_extract. reflexivity.
  - rewrite bv_bit_via_extract, extract_update_slice_other by lia.
    rewrite <- bv_bit_via_extract. reflexivity.
  - rewrite bv_bit_via_extract, extract_update_slice_other by lia.
    rewrite <- bv_bit_via_extract. reflexivity.
Qed.

Lemma testbit_1_gt k : k >= 1 -> Z.testbit 1 k = false.
Proof. intro Hk. destruct k; try lia. destruct p; reflexivity. Qed.

Lemma bv_set_bit_eq_bv_set_field (w : bv 64) (i : N) (b : bool) (Hi : (i < 64)%N) :
  bv_set_bit w i b = bv_set_field w i (if b then Z_to_bv 1 1 else Z_to_bv 1 0).
Proof.
  apply bv64_eq_by_testbit; intros j Hj.
  rewrite bv_bit_bv_set_field by lia.
  unfold bv_bit, bv_set_bit.
  destruct b; rewrite bv_unsigned_Z_to_bv_eq;
    unfold bv_wrap, bv_modulus;
    change (Z.of_N 64) with 64;
    rewrite Z.testbit_mod_pow2 by lia;
    rewrite (proj2 (Z.ltb_lt (Z.of_N j) 64) ltac:(lia)); cbn [andb].
  - rewrite Z.lor_spec, Z.shiftl_spec by lia.
    destruct (N.leb_spec i j) as [Hlo|Hlo]; destruct (N.ltb_spec j (i + 1)) as [Hhi|Hhi]; cbn.
    + assert (Hji : j = i) by lia. subst j.
      rewrite Z.sub_diag, N.sub_diag.
      change (Z.of_N 0) with 0.
      replace (Z.testbit (bv_unsigned (Z_to_bv 1 1)) 0) with true by reflexivity.
      now rewrite Bool.orb_true_r.
    + assert (Hgt : Z.of_N j - Z.of_N i >= 1) by lia.
      rewrite (testbit_1_gt _ Hgt).
      now rewrite Bool.orb_false_r.
    + assert (Hlt : Z.of_N j - Z.of_N i < 0) by lia.
      rewrite (Z.testbit_neg_r _ _ Hlt). now rewrite Bool.orb_false_r.
    + exfalso. lia.
  - rewrite Z.land_spec, Z.lnot_spec, Z.shiftl_spec by lia.
    destruct (N.leb_spec i j) as [Hlo|Hlo]; destruct (N.ltb_spec j (i + 1)) as [Hhi|Hhi]; cbn.
    + assert (Hji : j = i) by lia. subst j.
      rewrite Z.sub_diag, N.sub_diag.
      change (Z.of_N 0) with 0.
      replace (Z.testbit (bv_unsigned (Z_to_bv 1 0)) 0) with false by reflexivity.
      change (Z.testbit 1 0) with true.
      cbn [negb]. now rewrite Bool.andb_false_r.
    + assert (Hgt : Z.of_N j - Z.of_N i >= 1) by lia.
      rewrite (testbit_1_gt _ Hgt).
      cbn [negb]. now rewrite Bool.andb_true_r.
    + assert (Hlt : Z.of_N j - Z.of_N i < 0) by lia.
      rewrite (Z.testbit_neg_r _ _ Hlt). cbn [negb]. now rewrite Bool.andb_true_r.
    + exfalso. lia.
Qed.

Lemma update_slice_1_eq_bv_set_bit (w : bv 64) (i : N) (v : mword 1)
    (Hi : (i < 64)%N) :
  MachineWord.update_slice w i v = bv_set_bit w i (eq_vec v ('b"1")).
Proof.
  transitivity (bv_set_field w i v); [apply (update_slice_eq_bv_set_field w i 1%N v); lia |].
  rewrite bv_set_bit_eq_bv_set_field by lia.
  f_equal.
  destruct (eq_vec v ('b"1")) eqn:Hv.
  - apply eq_vec_true_iff in Hv. exact Hv.
  - apply eq_vec_false_iff in Hv.
    apply bv_eq.
    pose proof (bv_unsigned_in_range 1 v) as Hr.
    change (0 <= bv_unsigned v < 2) in Hr.
    destruct (Z.eq_dec (bv_unsigned v) 1) as [H1|H0].
    + exfalso. apply Hv. apply bv_eq. exact H1.
    + change (bv_unsigned (Z_to_bv 1 0)) with 0. lia.
Qed.

Lemma bv_set_bit_noop (w : bv 64) (i : N) (b : bool) (Hi : (i < 64)%N) :
  bv_bit w i = b -> bv_set_bit w i b = w.
Proof.
  intro Hbi.
  apply bv64_eq_by_testbit; intros j Hj.
  rewrite bv_set_bit_eq_bv_set_field, bv_bit_bv_set_field by lia.
  destruct (N.leb_spec i j) as [Hlo|Hlo]; destruct (N.ltb_spec j (i + 1)) as [Hhi|Hhi]; cbn.
  - assert (Hji : j = i) by lia. subst j.
    rewrite N.sub_diag, Hbi. destruct b; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma bv_set_field_noop_zero2 (w : bv 64) :
  bv_bit w 0 = false ->
  bv_bit w 1 = false ->
  bv_set_field w 0 (Z_to_bv 2 0) = w.
Proof.
  intros H0 H1.
  apply bv64_eq_by_testbit; intros j Hj.
  rewrite bv_bit_bv_set_field by lia.
  destruct (N.leb_spec 0 j) as [Hlo|Hlo]; destruct (N.ltb_spec j (0 + 2)) as [Hhi|Hhi]; cbn.
  - assert (Hj01 : j = 0%N \/ j = 1%N) by lia.
    destruct Hj01 as [-> | ->]; [rewrite H0 | rewrite H1]; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma bv_bit_bv_set_bit (w : bv 64) (i j : N) (b : bool)
    (Hi : (i < 64)%N) (Hj : (j < 64)%N) :
  bv_bit (bv_set_bit w i b) j =
  if N.eqb i j then b else bv_bit w j.
Proof.
  rewrite bv_set_bit_eq_bv_set_field, bv_bit_bv_set_field by lia.
  destruct (N.eqb_spec i j) as [<- | Hne].
  - rewrite N.leb_refl, (proj2 (N.ltb_lt i (i + 1)) ltac:(lia)). cbn.
    rewrite N.sub_diag. destruct b; reflexivity.
  - destruct (N.leb_spec i j) as [Hlo|Hlo]; destruct (N.ltb_spec j (i + 1)) as [Hhi|Hhi];
      cbn; [exfalso; lia | reflexivity | reflexivity | reflexivity].
Qed.

Lemma bv_extract_11_2_set_bit (w : bv 64) (i : N) (b : bool)
    (Hi : (i < 64)%N) (Hdis : (i < 11)%N \/ (13 <= i)%N) :
  bv_extract 11 2 (bv_set_bit w i b) = bv_extract 11 2 w.
Proof.
  rewrite bv_set_bit_eq_bv_set_field by lia.
  rewrite <- (update_slice_eq_bv_set_field w i 1%N) by lia.
  apply extract_update_slice_other; lia.
Qed.

Lemma bv_extract_13_2_set_bit (w : bv 64) (i : N) (b : bool)
    (Hi : (i < 64)%N) (Hdis : (i < 13)%N \/ (15 <= i)%N) :
  bv_extract 13 2 (bv_set_bit w i b) = bv_extract 13 2 w.
Proof.
  rewrite bv_set_bit_eq_bv_set_field, <- update_slice_eq_bv_set_field by lia.
  apply extract_update_slice_other; lia.
Qed.

Lemma bv_extract_13_2_set_field (w : bv 64) (lo k : N) (v : bv k)
    (Hk : (lo + k <= 64)%N) (Hdis : (lo + k <= 13)%N \/ (15 <= lo)%N) :
  bv_extract 13 2 (bv_set_field w lo v) = bv_extract 13 2 w.
Proof.
  rewrite <- update_slice_eq_bv_set_field by lia.
  apply extract_update_slice_other; lia.
Qed.

Lemma mstatus_sync_sd_preserves (ms ms' : word64) :
  mstatus_sync_sd ms = ms ->
  bv_extract 13 2 ms' = bv_extract 13 2 ms ->
  bv_bit ms' mstatus_SD_bit = bv_bit ms mstatus_SD_bit ->
  mstatus_sync_sd ms' = ms'.
Proof.
  intros Hid Hfs Hsd.
  change word64 with (bv 64) in *.
  unfold mstatus_sync_sd in *. cbn zeta in Hid.
  apply bv_set_bit_noop; [unfold mstatus_SD_bit; lia |].
  rewrite Hsd, Hfs.
  pose proof (f_equal (fun x => bv_bit x mstatus_SD_bit) Hid) as Hbit.
  cbn beta in Hbit.
  rewrite bv_bit_bv_set_bit in Hbit by (unfold mstatus_SD_bit; lia).
  rewrite N.eqb_refl in Hbit.
  symmetry; exact Hbit.
Qed.

(* ------------------------------------------------------------------ *)
(* Registers and Sail reduction helpers                                *)
(* ------------------------------------------------------------------ *)

Definition mstatus_reg : ST.register := ST.R_bitvector_64 ST.mstatus.
Definition hstatus_reg : ST.register := ST.R_bitvector_64 ST.hstatus.
Definition mepc_reg : ST.register := ST.R_bitvector_64 ST.mepc.
Definition sepc_reg : ST.register := ST.R_bitvector_64 ST.sepc.
Definition sail_priv_reg : ST.register := SailPostlude.sail_priv_reg.

Local Lemma xret_register_beq_other q written :
  written <> q -> ST.register_beq q written = false.
Proof.
  intro H. destruct q, written; cbn [ST.register_beq]; try reflexivity;
    apply Bool.not_true_is_false; intro E;
    autorewrite with register_beq_iffs in E; congruence.
Qed.

Ltac mword1_bit_eq_vec i :=
  unfold subrange_vec_dec;
  rewrite autocast_refl; unfold to_word_idx; rewrite MachineWord.cast_idx_refl;
  exact (Sv39Equiv.sail_one_test_bit 64 i _).

Lemma sail_misa_u_enabled_run fallback s :
  bv_bit (ST.register_lookup sail_misa_reg s) 20 = true ->
  exists tr, sail_run (with_registers fallback) (Sail.currentlyEnabled ST.Ext_U)
    s true s tr.
Proof.
  intro Hu. eexists. unfold Sail.currentlyEnabled.
  econstructor; [reflexivity |]. cbn beta iota zeta.
  change (eq_vec (Sail._get_Misa_U ?w) ('b"1"))
    with (eq_vec (subrange_vec_dec w 20 20) ('b"1")).
  assert (Hbit : forall w : mword 64, eq_vec (subrange_vec_dec w 20 20) ('b"1") = bv_bit w 20%N)
    by (intro w; mword1_bit_eq_vec 20%N).
  rewrite Hbit. unfold sail_misa_reg in Hu. rewrite Hu. constructor.
Qed.

Lemma sail_misa_s_enabled_run fallback s :
  bv_bit (ST.register_lookup sail_misa_reg s) 18 = true ->
  exists tr, sail_run (with_registers fallback) (Sail.currentlyEnabled ST.Ext_S)
    s true s tr.
Proof.
  intro Hs. eexists. unfold Sail.currentlyEnabled.
  econstructor; [reflexivity |]. cbn beta iota zeta.
  change (eq_vec (Sail._get_Misa_S ?w) ('b"1"))
    with (eq_vec (subrange_vec_dec w 18 18) ('b"1")).
  assert (Hbit : forall w : mword 64, eq_vec (subrange_vec_dec w 18 18) ('b"1") = bv_bit w 18%N)
    by (intro w; mword1_bit_eq_vec 18%N).
  rewrite Hbit. unfold sail_misa_reg in Hs. rewrite Hs. constructor.
Qed.

Lemma sail_zca_disabled_run fallback s :
  bv_bit (ST.register_lookup sail_misa_reg s) 2 = false ->
  exists tr, sail_run (with_registers fallback) (Sail.currentlyEnabled ST.Ext_Zca)
    s false s tr.
Proof.
  intro Hc. eexists. unfold Sail.currentlyEnabled.
  econstructor; [reflexivity |]. cbn beta iota zeta.
  change (eq_vec (Sail._get_Misa_C ?w) ('b"1"))
    with (eq_vec (subrange_vec_dec w 2 2) ('b"1")).
  assert (Hbit : forall w : mword 64, eq_vec (subrange_vec_dec w 2 2) ('b"1") = bv_bit w 2%N)
    by (intro w; mword1_bit_eq_vec 2%N).
  rewrite Hbit. unfold sail_misa_reg in Hc. rewrite Hc. constructor.
Qed.

Lemma xret_clear_dbltrp_runs fallback s prev new :
  exists tr, sail_run (with_registers fallback)
    (Sail.xret_clear_dbltrp prev new) s tt s tr.
Proof.
  unfold Sail.xret_clear_dbltrp.
  assert (Hsmd : Sail.currentlyEnabled ST.Ext_Smdbltrp = ST.returnM false) by (vm_compute; reflexivity).
  assert (Hssd : Sail.currentlyEnabled ST.Ext_Ssdbltrp = ST.returnM false) by (vm_compute; reflexivity).
  assert (Hh : Sail.currentlyEnabled ST.Ext_H = ST.returnM false) by (vm_compute; reflexivity).
  rewrite Hsmd, Hssd, Hh.
  cbn. eexists. constructor.
Qed.

Lemma xret_modifies_vsstatus_runs fallback s prev new :
  exists tr, sail_run (with_registers fallback)
    (Sail.xret_modifies_vsstatus prev new) s false s tr.
Proof.
  unfold Sail.xret_modifies_vsstatus.
  assert (Hh : Sail.currentlyEnabled ST.Ext_H = ST.returnM false) by (vm_compute; reflexivity).
  rewrite Hh. cbn. eexists. constructor.
Qed.

Lemma read_mstatus_runs fallback s :
  exists tr v, sail_run (with_registers fallback)
    (Sail.read_mstatus tt) s v s tr.
Proof.
  unfold Sail.read_mstatus.
  assert (Hssd : Sail.currentlyEnabled ST.Ext_Ssdbltrp = ST.returnM false) by (vm_compute; reflexivity).
  rewrite Hssd.
  eexists. eexists.
  econstructor; [reflexivity |].
  cbn beta iota zeta.
  constructor.
Qed.

Definition epc_aligned (misa epc : word64) : Prop :=
  bv_bit epc 0 = false /\ (bv_bit misa 2 = false -> bv_bit epc 1 = false).

Lemma align_pc_noop_runs fallback s (epc : mword 64) :
  epc_aligned (ST.register_lookup sail_misa_reg s) epc ->
  exists tr, sail_run (with_registers fallback)
    (Sail.align_pc epc) s epc s tr.
Proof.
  intros [H0 H1].
  unfold Sail.align_pc.
  destruct (bv_bit (ST.register_lookup sail_misa_reg s) 2) eqn:Hc.
  - assert (Hmc : sail_misa_c_enabled s).
    { unfold sail_misa_c_enabled.
      change (Sail._get_Misa_C ?w) with (subrange_vec_dec w 2 2).
      assert (Hbit : forall w : mword 64, eq_vec (subrange_vec_dec w 2 2) ('b"1") = bv_bit w 2%N)
        by (intro w; mword1_bit_eq_vec 2%N).
      apply eq_vec_true_iff. rewrite Hbit. exact Hc. }
    destruct (sail_zca_check_runs fallback s Hmc) as [tr Htr].
    eexists. eapply sail_run_bind; [exact Htr |].
    cbn beta iota zeta.
    replace (update_vec_dec epc 0 ('b"0")) with epc.
    + constructor.
    + unfold update_vec_dec, update_mword_dec.
      symmetry.
      transitivity (bv_set_field epc 0%N (Z_to_bv 1 0)).
      * apply (update_slice_eq_bv_set_field epc 0%N 1%N ('b"0")). lia.
      * transitivity (bv_set_bit epc 0%N false).
        -- symmetry. apply (bv_set_bit_eq_bv_set_field epc 0%N false). lia.
        -- apply bv_set_bit_noop; [lia | exact H0].
  - assert (H1' : bv_bit epc 1 = false).
    { apply H1. exact Hc. }
    destruct (sail_zca_disabled_run fallback s Hc) as [tr Htr].
    eexists. eapply sail_run_bind; [exact Htr |].
    cbn beta iota zeta.
    replace (zeros' (1 - (0 - 1))) with (Z_to_bv 2 0)
      by (apply bv_eq; reflexivity).
    replace (update_subrange_vec_dec epc 1 0 (Z_to_bv 2 0)) with epc.
    + constructor.
    + unfold update_subrange_vec_dec.
      rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      symmetry. transitivity (bv_set_field epc 0%N (Z_to_bv 2 0)).
      * apply (update_slice_eq_bv_set_field epc 0%N 2%N (Z_to_bv 2 0)). lia.
      * apply bv_set_field_noop_zero2; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* MRET Sail run                                                       *)
(* ------------------------------------------------------------------ *)

Definition mret_post_mstatus (ms : word64) : word64 :=
  let mpp :=
    match priv_of_bv (bv_extract 11 2 ms) with
    | Some p => p
    | None => PrivU
    end
  in
  let mpie := bv_bit ms mstatus_MPIE_bit in
  let ms1 := bv_set_bit ms mstatus_MIE_bit mpie in
  let ms2 := bv_set_bit ms1 mstatus_MPIE_bit true in
  let ms3 := bv_set_field ms2 mstatus_MPP_lo (priv_to_bv PrivU) in
  if negb (bool_decide (mpp = PrivM))
  then bv_set_bit ms3 mstatus_MPRV_bit false
  else ms3.

Lemma sail_execute_MRET_illegal s :
  ST.register_lookup sail_priv_reg s <> ST.Machine ->
  exists tr,
    sail_run (with_registers reject_effects) (Sail.execute (ST.MRET tt))
      s (ST.Illegal_Instruction tt) s tr.
Proof.
  intro Hpriv.
  change (Sail.execute (ST.MRET tt)) with (Sail.execute_MRET tt).
  unfold Sail.execute_MRET.
  eexists. econstructor; [reflexivity |].
  unfold sail_priv_reg, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in Hpriv.
  destruct (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s) eqn:Hp;
    try contradiction; cbn; constructor.
Qed.

Lemma sail_execute_MRET_runs s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  bv_extract 11 2 (ST.register_lookup mstatus_reg s) <> Z_to_bv 2 2 ->
  bv_bit (ST.register_lookup mstatus_reg s) 39 = false ->
  bv_bit (ST.register_lookup sail_misa_reg s) 20 = true ->
  epc_aligned (ST.register_lookup sail_misa_reg s) (ST.register_lookup mepc_reg s) ->
  let ms := ST.register_lookup mstatus_reg s in
  let mpp :=
    match priv_of_bv (bv_extract 11 2 ms) with
    | Some p => p | None => PrivU end in
  exists tr s',
    sail_run (with_registers reject_effects) (Sail.execute (ST.MRET tt))
      s Sail.RETIRE_SUCCESS s' tr /\
    ST.register_lookup mstatus_reg s' = mret_post_mstatus ms /\
    ST.register_lookup sail_priv_reg s' = sail_privilege_of mpp /\
    sail_nextpc s' = ST.register_lookup mepc_reg s /\
    (forall (r : ST.register),
      ST.R_bitvector_64 ST.mstatus <> r ->
      ST.R_Privilege ST.cur_privilege <> r ->
      ST.R_bitvector_64 ST.nextPC <> r ->
      ST.register_lookup r s' = ST.register_lookup r s).
Proof.
  intros Hpriv Hmpp Hmpv Hu Hal ms mpp.
  change (Sail.execute (ST.MRET tt)) with (Sail.execute_MRET tt).
  unfold Sail.execute_MRET.
  set (ms1 := bv_set_bit ms mstatus_MIE_bit (bv_bit ms mstatus_MPIE_bit)).
  set (ms2 := bv_set_bit ms1 mstatus_MPIE_bit true).
  set (ms3 := bv_set_field ms2 mstatus_MPP_lo (priv_to_bv PrivU)).
  set (s1 := ST.register_set mstatus_reg ms1 s).
  set (s2 := ST.register_set mstatus_reg ms2 s1).
  assert (Hmpp_eq : Sail._get_Mstatus_MPP ms2 = bv_extract 11 2 ms).
  { unfold Sail._get_Mstatus_MPP, subrange_vec_dec.
    rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
    transitivity (bv_extract 11 2 ms2); [reflexivity |].
    unfold ms2, ms1.
    rewrite !bv_extract_11_2_set_bit by (unfold mstatus_MPIE_bit, mstatus_MIE_bit; lia).
    reflexivity. }
  assert (Hmpv_eq : bv_bit ms2 39 = false).
  { unfold ms2, ms1.
    rewrite !bv_bit_bv_set_bit by (unfold mstatus_MPIE_bit, mstatus_MIE_bit; lia).
    cbn [N.eqb]. exact Hmpv. }
   assert (Hmpv_0 : Sail._get_Mstatus_MPV ms2 = ('b"0")).
   { assert (Hbit : eq_vec (Sail._get_Mstatus_MPV ms2) ('b"1") = false).
     { change (Sail._get_Mstatus_MPV ms2) with (subrange_vec_dec ms2 39 39).
       transitivity (bv_bit ms2 39%N); [mword1_bit_eq_vec 39%N | exact Hmpv_eq]. }
     apply eq_vec_false_iff in Hbit.
     apply bv_eq.
     pose proof (bv_unsigned_in_range 1 (Sail._get_Mstatus_MPV ms2)) as Hr.
     change (0 <= bv_unsigned (Sail._get_Mstatus_MPV ms2) < 2) in Hr.
     destruct (Z.eq_dec (bv_unsigned (Sail._get_Mstatus_MPV ms2)) 1) as [Hone|Hzero].
     - exfalso. apply Hbit. apply bv_eq. exact Hone.
     - change (bv_unsigned ('b"0")) with 0. lia. }
   assert (Hmpv_read : exists trp,
     sail_run (with_registers reject_effects)
       (if eq_vec (Sail._get_Mstatus_MPP ms2) ('b"11")
         then ST.returnM ('b"0")
         else ST.Defs.read_reg mstatus_reg >>= fun w6 =>
              ST.returnM (Sail._get_Mstatus_MPV w6))
       s2 ('b"0") s2 trp).
   { destruct (@eq_vec 2 (Sail._get_Mstatus_MPP ms2) ('b"11")).
     - eexists. constructor.
     - eexists. econstructor; [reflexivity |].
       unfold s2. rewrite register_lookup_set_same, Hmpv_0. constructor. }
   assert (Hpriv_pure : Sail.privLevel_bits_forwards (Sail._get_Mstatus_MPP ms2, ('b"0")) =
     ST.returnM (sail_privilege_of mpp)).
   { rewrite Hmpp_eq.
       pose proof (bv_unsigned_in_range 2 (bv_extract 11 2 ms)) as Hr.
      change (0 <= bv_unsigned (bv_extract 11 2 ms) < 4) in Hr.
      assert (Hval : bv_extract 11 2 ms = Z_to_bv 2 0 \/
                     bv_extract 11 2 ms = Z_to_bv 2 1 \/
                     bv_extract 11 2 ms = Z_to_bv 2 2 \/
                     bv_extract 11 2 ms = Z_to_bv 2 3).
      { destruct (Z.eq_dec (bv_unsigned (bv_extract 11 2 ms)) 0);
        [left; apply bv_eq; exact e|].
        destruct (Z.eq_dec (bv_unsigned (bv_extract 11 2 ms)) 1);
        [right; left; apply bv_eq; exact e|].
        destruct (Z.eq_dec (bv_unsigned (bv_extract 11 2 ms)) 2);
        [right; right; left; apply bv_eq; exact e|].
        right; right; right; apply bv_eq; change (bv_unsigned (Z_to_bv 2 3)) with 3; lia. }
       destruct Hval as [Hv | [Hv | [Hv | Hv]]];
         unfold mpp; rewrite Hv in *; try contradiction; reflexivity. }
   destruct Hmpv_read as [trp Htrp].
  set (s3 := ST.register_set sail_priv_reg (sail_privilege_of mpp) s2).
  set (s4 := ST.register_set mstatus_reg ms3 s3).
  set (s5 := ST.register_set mstatus_reg ms3 s4).
  assert (Hu_s3 : bv_bit (ST.register_lookup sail_misa_reg s3) 20 = true).
  { unfold s3, s2, s1.
    rewrite !register_lookup_set_other by reflexivity. exact Hu. }
  destruct (sail_misa_u_enabled_run reject_effects s3 Hu_s3) as [tru Htru].
  set (s6 := if negb (bool_decide (mpp = PrivM))
             then ST.register_set mstatus_reg (bv_set_bit ms3 mstatus_MPRV_bit false) s5
             else s5).
   assert (Hmprv_sub : exists trm,
     sail_run (with_registers reject_effects)
       (if negb (bool_decide (mpp = PrivM)) then
          ST.Defs.read_reg mstatus_reg >>= fun w15 =>
          ST.Defs.write_reg mstatus_reg (update_subrange_vec_dec w15 17 17 ('b"0"))
        else ST.returnM tt)
       s5 tt s6 trm).
   { unfold s6.
     destruct (negb (bool_decide (mpp = PrivM))); [|eexists; constructor].
     assert (Hmprv_eq : update_subrange_vec_dec ms3 17 17 ('b"0") =
                        bv_set_bit ms3 mstatus_MPRV_bit false).
     { unfold update_subrange_vec_dec. rewrite autocast_refl.
       unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
       apply (update_slice_1_eq_bv_set_bit ms3 mstatus_MPRV_bit ('b"0")).
       unfold mstatus_MPRV_bit; lia. }
     eexists. econstructor; [reflexivity |].
     unfold s5 at 1. rewrite register_lookup_set_same, Hmprv_eq.
     econstructor; [reflexivity | constructor]. }
  destruct Hmprv_sub as [trm Htrm].
   destruct (read_mstatus_runs reject_effects s6) as [tr_rm [v_rm Hrm]].
  assert (Hal_s6 : epc_aligned (ST.register_lookup sail_misa_reg s6) (ST.register_lookup mepc_reg s6)).
  { unfold s6, s5, s4, s3, s2, s1.
    destruct (negb (bool_decide (mpp = PrivM)));
      rewrite !register_lookup_set_other by reflexivity; exact Hal. }
  destruct (align_pc_noop_runs reject_effects s6 (ST.register_lookup mepc_reg s6) Hal_s6) as [tra Htra].
  set (s_final := put_sail_nextpc s6 (ST.register_lookup mepc_reg s6)).
  assert (Hmepc_s6 : ST.register_lookup mepc_reg s6 = ST.register_lookup mepc_reg s).
  { unfold s6, s5, s4, s3, s2, s1.
    destruct (negb (bool_decide (mpp = PrivM)));
      rewrite !register_lookup_set_other by reflexivity; reflexivity. }
  eexists. exists s_final. repeat split.
  - unfold sail_priv_reg, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in Hpriv.
    econstructor; [reflexivity |]. rewrite Hpriv.
    cbn [Instances.generic_neq Instances.generic_eq decide_rel bool_decide negb].
    change (Sail.ext_check_xret_priv ST.Machine) with true. cbn iota.
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
    fold mstatus_reg. fold ms.
    assert (H1 : update_subrange_vec_dec ms 3 3 (Sail._get_Mstatus_MPIE ms) = ms1).
    { unfold update_subrange_vec_dec. rewrite autocast_refl.
      unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      transitivity (bv_set_bit ms mstatus_MIE_bit (eq_vec (Sail._get_Mstatus_MPIE ms) ('b"1"))).
      - apply (update_slice_1_eq_bv_set_bit ms mstatus_MIE_bit (Sail._get_Mstatus_MPIE ms)).
        unfold mstatus_MIE_bit; lia.
      - unfold ms1. f_equal.
        change (Sail._get_Mstatus_MPIE ms) with (subrange_vec_dec ms 7 7).
        mword1_bit_eq_vec 7%N. }
    rewrite H1.
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
    unfold s1 in *. rewrite register_lookup_set_same.
    assert (H2 : update_subrange_vec_dec ms1 7 7 ('b"1") = ms2).
    { unfold update_subrange_vec_dec. rewrite autocast_refl.
      unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      apply (update_slice_1_eq_bv_set_bit ms1 mstatus_MPIE_bit ('b"1")).
      unfold mstatus_MPIE_bit; lia. }
    rewrite H2.
    econstructor; [reflexivity |].
    fold s1. fold s2.
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
    assert (Hlookup2 : ST.register_lookup mstatus_reg s2 = ms2)
      by (unfold s2; apply register_lookup_set_same).
    rewrite ?Hlookup2, ?register_lookup_set_same.
    fold s2.
    fold (@ST.Defs.bind (mword 1) ST.ExecutionResult).
    eapply sail_run_bind; [exact Htrp |].
    cbn beta. rewrite Hpriv_pure.
    econstructor; [reflexivity |].
    fold s3.
    econstructor; [reflexivity |].
    eapply sail_run_bind; [exact Htru |].
    cbn beta iota zeta.
    unfold s3 at 1, s2, s1.
    rewrite register_lookup_set_other by reflexivity.
    rewrite !register_lookup_set_same.
    assert (H3 : update_subrange_vec_dec ms2 12 11 (Sail.privLevel_to_bits ST.User) = ms3).
    { unfold update_subrange_vec_dec. rewrite autocast_refl.
      unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      apply (update_slice_eq_bv_set_field ms2 mstatus_MPP_lo 2%N (Sail.privLevel_to_bits ST.User)).
      unfold mstatus_MPP_lo; lia. }
    rewrite H3.
    econstructor; [reflexivity |].
    fold s4.
    econstructor; [reflexivity |].
    unfold s4. rewrite register_lookup_set_same.
    assert (Hmpv3 : update_subrange_vec_dec ms3 39 39 ('b"0") = ms3).
    { unfold update_subrange_vec_dec. rewrite autocast_refl.
      unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      transitivity (bv_set_bit ms3 39%N false).
      - apply (update_slice_1_eq_bv_set_bit ms3 39%N ('b"0")). lia.
      - apply bv_set_bit_noop; [lia |].
        unfold ms3.
        rewrite bv_bit_bv_set_field by (unfold mstatus_MPP_lo; lia).
        cbn. exact Hmpv_eq. }
    rewrite Hmpv3.
    econstructor; [reflexivity |].
    fold s5.
    econstructor; [reflexivity |].
    assert (Hpriv_s5 : ST.register_lookup sail_priv_reg s5 = sail_privilege_of mpp).
    { unfold s5, s4, s3. rewrite !register_lookup_set_other by reflexivity.
      apply register_lookup_set_same. }
    first [rewrite Hpriv_s5 |
      unfold sail_priv_reg, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in Hpriv_s5;
      unfold s5, s4, s3, s2, s1 in Hpriv_s5;
      rewrite Hpriv_s5].
    assert (HnotM : Instances.generic_neq (sail_privilege_of mpp) ST.Machine =
      negb (bool_decide (mpp = PrivM))) by (destruct mpp; reflexivity).
    rewrite HnotM.
    change Sail.xret_clears_mstatus_mprv with true.
    destruct (negb (bool_decide (mpp = PrivM))) eqn:Hclear in Htrm |- *;
      cbn [ST.returnM ST.Defs.returnm ST.Interface.iMon_bind].
    all: first
      [ lazymatch type of Htrm with
        | sail_run _ ?prefix _ _ _ _ => eapply sail_run_bind with (m := prefix); [exact Htrm |]
        end
      | lazymatch goal with
        | |- sail_run _ ?program _ _ _ _ =>
          eapply (sail_run_bind _ _ (fun _ : unit => program) _ _ _ _ _ _ _ Htrm)
        end ].
    all: econstructor; [reflexivity |].
    all: assert (Hpriv_s6 : ST.register_lookup sail_priv_reg s6 = sail_privilege_of mpp)
      by (unfold s6, s5, s4, s3; rewrite Hclear;
          rewrite !register_lookup_set_other by reflexivity; apply register_lookup_set_same).
    all: unfold sail_priv_reg, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in Hpriv_s6.
    all: rewrite Hpriv_s6.
    all: rewrite Hpriv;
      change (Sail.xret_clear_dbltrp ST.Machine (sail_privilege_of mpp)) with (ST.returnM tt).
    all: change (Sail.hartSupports ST.Ext_Zicfilp) with (ST.returnM false); cbn iota.
    all: change (Sail.hartSupports ST.Ext_Sdtrig) with (ST.returnM false); cbn iota.
    all: assert (Hcsr1 : Sail.csr_name_map_backwards "mstatus" = ST.returnM (Z_to_bv 12 0x300))
      by (vm_compute; reflexivity).
    all: assert (Hcsr2 : Sail.csr_name_map_backwards "mstatush" = ST.returnM (Z_to_bv 12 0x310))
      by (vm_compute; reflexivity).
    all: rewrite Hcsr1, Hcsr2;
      cbn [ST.Defs.bind0 ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm].
    all: eapply sail_run_bind with (m := Sail.read_mstatus tt); [exact Hrm |].
    all: cbn beta iota zeta; econstructor; [reflexivity |].
    all: rewrite Hpriv_s6;
      change (Sail.xret_modifies_vsstatus ST.Machine (sail_privilege_of mpp)) with (ST.returnM false).
    all: cbn beta iota zeta;
      change (Sail.get_config_print_exception tt) with false;
      change Sail.plat_reservation_invalidate_on_xret with false; cbn iota.
    all: change (Sail.prepare_xret_target ST.Machine) with (Sail.get_xepc ST.Machine);
      unfold Sail.get_xepc; econstructor; [reflexivity |].
    all: fold mepc_reg; eapply sail_run_bind; [exact Htra |].
    all: unfold Sail.set_next_pc; econstructor; [reflexivity | constructor].
  - unfold s_final, put_sail_nextpc.
    rewrite register_lookup_set_other by reflexivity.
    change (ST.register_lookup mstatus_reg s6 =
      if negb (bool_decide (mpp = PrivM))
      then bv_set_bit ms3 mstatus_MPRV_bit false else ms3).
    unfold s6.
    destruct (negb (bool_decide (mpp = PrivM))).
    + apply register_lookup_set_same.
    + unfold s5, s4. rewrite register_lookup_set_same. reflexivity.
  - unfold s_final, put_sail_nextpc.
    rewrite register_lookup_set_other by reflexivity.
    unfold s6. destruct (negb (bool_decide (mpp = PrivM))).
    + rewrite register_lookup_set_other by reflexivity.
      unfold s5, s4, s3. rewrite !register_lookup_set_other by reflexivity.
      apply register_lookup_set_same.
    + unfold s5, s4, s3. rewrite !register_lookup_set_other by reflexivity.
      apply register_lookup_set_same.
  - unfold s_final. rewrite sail_nextpc_put_nextpc. exact Hmepc_s6.
  - intros r Hm Hp Hn.
    unfold s_final, put_sail_nextpc.
    rewrite register_lookup_set_other by (apply xret_register_beq_other; exact Hn).
    unfold s6. destruct (negb (bool_decide (mpp = PrivM))).
    + rewrite register_lookup_set_other by (apply xret_register_beq_other; exact Hm).
      unfold s5, s4, s3, s2, s1.
      rewrite !register_lookup_set_other by (apply xret_register_beq_other; assumption).
      reflexivity.
    + unfold s5, s4, s3, s2, s1.
      rewrite !register_lookup_set_other by (apply xret_register_beq_other; assumption).
      reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* SRET Sail run                                                       *)
(* ------------------------------------------------------------------ *)

Definition sret_post_mstatus (ms : word64) : word64 :=
  let spie := bv_bit ms mstatus_SPIE_bit in
  let ms1 := bv_set_bit ms mstatus_SIE_bit spie in
  let ms2 := bv_set_bit ms1 mstatus_SPIE_bit true in
  let ms3 := bv_set_bit ms2 mstatus_SPP_bit false in
  bv_set_bit ms3 mstatus_MPRV_bit false.

Lemma sail_execute_SRET_illegal s :
  ST.register_lookup sail_priv_reg s = ST.User \/
  (ST.register_lookup sail_priv_reg s = ST.Supervisor /\
   bv_bit (ST.register_lookup mstatus_reg s) mstatus_TSR_bit = true) ->
  exists tr,
    sail_run (with_registers reject_effects) (Sail.execute (ST.SRET tt))
      s (ST.Illegal_Instruction tt) s tr.
Proof.
  intros [Huser | [Hsup Htsr]].
  - change (Sail.execute (ST.SRET tt)) with (Sail.execute_SRET tt).
    unfold Sail.execute_SRET.
    unfold sail_priv_reg, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in Huser.
    eexists. econstructor; [reflexivity |].
    rewrite Huser. cbn.
    econstructor; [reflexivity |].
    rewrite Huser. cbn. constructor.
  - change (Sail.execute (ST.SRET tt)) with (Sail.execute_SRET tt).
    unfold Sail.execute_SRET.
    unfold sail_priv_reg, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in Hsup.
    assert (Hsbit : forall w : mword 64, eq_vec (Sail._get_Misa_S w) ('b"1") = bv_bit w 18%N).
    { intro w. change (eq_vec (subrange_vec_dec w 18 18) ('b"1") = bv_bit w 18%N).
      mword1_bit_eq_vec 18%N. }
    assert (Htsrbit : forall w : mword 64, eq_vec (Sail._get_Mstatus_TSR w) ('b"1") = bv_bit w 22%N).
    { intro w. change (eq_vec (subrange_vec_dec w 22 22) ('b"1") = bv_bit w 22%N).
      mword1_bit_eq_vec 22%N. }
    destruct (bv_bit (ST.register_lookup sail_misa_reg s) 18) eqn:Hs;
      eexists; econstructor; [reflexivity | rewrite Hsup; cbn | reflexivity | rewrite Hsup; cbn].
    + unfold Sail.currentlyEnabled.
      econstructor; [reflexivity |]. cbn beta iota zeta.
      rewrite Hsbit. unfold sail_misa_reg in Hs. rewrite Hs. cbn.
      econstructor; [reflexivity |].
      fold mstatus_reg.
      rewrite Htsrbit. unfold mstatus_TSR_bit in Htsr. rewrite Htsr. cbn.
      econstructor; [reflexivity |].
      rewrite Hsup. cbn. constructor.
    + unfold Sail.currentlyEnabled.
      econstructor; [reflexivity |]. cbn beta iota zeta.
      rewrite Hsbit. unfold sail_misa_reg in Hs. rewrite Hs. cbn.
      econstructor; [reflexivity |].
      rewrite Hsup. cbn. constructor.
Qed.

Lemma sail_execute_SRET_runs s :
  (ST.register_lookup sail_priv_reg s = ST.Machine \/
   (ST.register_lookup sail_priv_reg s = ST.Supervisor /\
    bv_bit (ST.register_lookup mstatus_reg s) mstatus_TSR_bit = false)) ->
  bv_bit (ST.register_lookup sail_misa_reg s) 18 = true ->
  epc_aligned (ST.register_lookup sail_misa_reg s) (ST.register_lookup sepc_reg s) ->
  let ms := ST.register_lookup mstatus_reg s in
  let spp := if bv_bit ms mstatus_SPP_bit then PrivS else PrivU in
  exists tr s',
    sail_run (with_registers reject_effects) (Sail.execute (ST.SRET tt))
      s Sail.RETIRE_SUCCESS s' tr /\
    ST.register_lookup mstatus_reg s' = sret_post_mstatus ms /\
    ST.register_lookup sail_priv_reg s' = sail_privilege_of spp /\
    sail_nextpc s' = ST.register_lookup sepc_reg s /\
    (forall (r : ST.register),
      ST.R_bitvector_64 ST.mstatus <> r ->
      ST.R_bitvector_64 ST.hstatus <> r ->
      ST.R_Privilege ST.cur_privilege <> r ->
      ST.R_bitvector_64 ST.nextPC <> r ->
      ST.register_lookup r s' = ST.register_lookup r s).
Proof.
  intros Hpriv Hs Hal ms spp.
  change (Sail.execute (ST.SRET tt)) with (Sail.execute_SRET tt).
   unfold Sail.execute_SRET.
   destruct (sail_misa_s_enabled_run reject_effects s Hs) as [trs Htrs].
   set (prev_p := ST.register_lookup sail_priv_reg s).
   assert (Hleg : exists trl,
     sail_run (with_registers reject_effects)
       (match prev_p with
       | ST.User => ST.returnM true
       | ST.Supervisor =>
           ST.Defs.or_boolM
             (Sail.currentlyEnabled ST.Ext_S >>= fun w1 => ST.returnM (negb w1))
             (ST.Defs.read_reg mstatus_reg >>= fun w2 =>
              ST.returnM (eq_vec (Sail._get_Mstatus_TSR w2) ('b"1")))
       | ST.Machine => Sail.currentlyEnabled ST.Ext_S >>= fun w4 => ST.returnM (negb w4)
       | ST.VirtualUser => ST.returnM false
       | ST.VirtualSupervisor => ST.returnM false
       end)
      s false s trl).
   { unfold prev_p.
     destruct Hpriv as [Hm | [Hsup Htsr]].
     - eexists. rewrite Hm.
      eapply sail_run_bind; [exact Htrs |]. cbn. constructor.
     - eexists. rewrite Hsup.
      unfold ST.Defs.or_boolM.
      eapply sail_run_bind; [eapply sail_run_bind; [exact Htrs |] |].
      + cbn. constructor.
       + cbn. econstructor; [reflexivity |]. fold mstatus_reg.
         assert (Htsr_eq : forall w : mword 64, eq_vec (Sail._get_Mstatus_TSR w) ('b"1") = bv_bit w 22%N).
         { intro w. change (eq_vec (subrange_vec_dec w 22 22) ('b"1") = bv_bit w 22%N).
           mword1_bit_eq_vec 22%N. }
        rewrite Htsr_eq. unfold mstatus_TSR_bit in Htsr. rewrite Htsr. constructor. }
   destruct Hleg as [trl Htrl].
   assert (Hsvirt :
       (match prev_p with
       | ST.VirtualUser => ST.returnM true
       | ST.VirtualSupervisor =>
           ST.Defs.read_reg hstatus_reg >>= fun w6 =>
           ST.returnM (eq_vec (Sail._get_Hstatus_VTSR w6) ('b"1"))
       | _ => ST.returnM false
        end) = ST.returnM false).
   { unfold prev_p. destruct Hpriv as [Hm | [Hsup _]];
       [rewrite Hm | rewrite Hsup]; reflexivity. }
  set (hs' := update_subrange_vec_dec (ST.register_lookup hstatus_reg s) 7 7 ('b"0")).
  set (s1 := ST.register_set hstatus_reg hs' s).
  set (ms1 := bv_set_bit ms mstatus_SPP_bit false).
  set (ms2 := bv_set_bit ms1 mstatus_SIE_bit (bv_bit ms mstatus_SPIE_bit)).
  set (ms3 := bv_set_bit ms2 mstatus_SPIE_bit true).
  set (ms4 := bv_set_bit ms3 mstatus_MPRV_bit false).
  set (s2 := ST.register_set mstatus_reg ms1 s1).
  set (s3 := ST.register_set mstatus_reg ms2 s2).
  set (s4 := ST.register_set mstatus_reg ms3 s3).
  set (s5 := ST.register_set mstatus_reg ms4 s4).
  set (s6 := ST.register_set sail_priv_reg (sail_privilege_of spp) s5).
  assert (Hms_eq : ms4 = sret_post_mstatus ms).
  { unfold sret_post_mstatus, ms4, ms3, ms2, ms1.
    apply bv64_eq_by_testbit; intros j Hj.
    rewrite !bv_bit_bv_set_bit by (unfold mstatus_MPRV_bit, mstatus_SPIE_bit, mstatus_SIE_bit, mstatus_SPP_bit; lia).
    unfold mstatus_MPRV_bit, mstatus_SPIE_bit, mstatus_SIE_bit, mstatus_SPP_bit.
    destruct (N.eqb_spec j 17); [subst; cbn; reflexivity|].
    destruct (N.eqb_spec j 5); [subst; cbn; reflexivity|].
    destruct (N.eqb_spec j 1); [subst; cbn; reflexivity|].
    destruct (N.eqb_spec j 8); [subst; cbn; reflexivity|].
    repeat match goal with
    | |- context [N.eqb ?a j] =>
      let H := fresh in destruct (N.eqb_spec a j) as [H|H]; [exfalso; lia|]
    end.
    reflexivity. }
   destruct (read_mstatus_runs reject_effects s6) as [tr_rm [v_rm Hrm]].
  assert (Hal_s6 : epc_aligned (ST.register_lookup sail_misa_reg s6) (ST.register_lookup sepc_reg s6)).
  { unfold s6, s5, s4, s3, s2, s1.
    rewrite !register_lookup_set_other by reflexivity. exact Hal. }
  destruct (align_pc_noop_runs reject_effects s6 (ST.register_lookup sepc_reg s6) Hal_s6) as [tra Htra].
  set (s_final := put_sail_nextpc s6 (ST.register_lookup sepc_reg s6)).
  assert (Hsepc_s6 : ST.register_lookup sepc_reg s6 = ST.register_lookup sepc_reg s).
  { unfold s6, s5, s4, s3, s2, s1.
    rewrite !register_lookup_set_other by reflexivity. reflexivity. }
  eexists. exists s_final. repeat split.
   - unfold sail_priv_reg, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in prev_p.
     econstructor; [reflexivity |].
     fold prev_p.
     eapply sail_run_bind; [exact Htrl |].
     econstructor; [reflexivity |].
     lazymatch goal with
     | |- sail_run _ (?body >>= _) _ _ _ _ =>
         let E := fresh in
         assert (E : body = ST.returnM false) by exact Hsvirt;
         rewrite E
     end.
    cbn beta iota zeta.
    change (Sail.ext_check_xret_priv ST.Supervisor) with true. cbn iota.
    econstructor; [reflexivity |].
     fold prev_p.
    unfold Sail.inVirtualPrivilege.
    econstructor; [reflexivity |].
    assert (Hnv : Sail.privLevel_is_virtual (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s) = false).
    { unfold sail_priv_reg, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in Hpriv.
      destruct Hpriv as [Hm | [Hsup _]]; [rewrite Hm | rewrite Hsup]; reflexivity. }
    rewrite Hnv. cbn iota.
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
     change (Sail.currentlyEnabled ST.Ext_H) with (ST.returnM false).
     cbn [ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm].
     fold hstatus_reg mstatus_reg ms.
     assert (Hand0 : and_vec (Sail._get_Hstatus_SPV (ST.register_lookup hstatus_reg s)) (Sail.bool_to_bit false) = ('b"0")).
     { change (bv_and (Sail._get_Hstatus_SPV (ST.register_lookup hstatus_reg s))
         (Z_to_bv 1 0) = Z_to_bv 1 0).
       apply bv_eq. rewrite bv_and_unsigned.
       change (bv_unsigned (Z_to_bv 1 0)) with 0.
       rewrite Z.land_0_r. reflexivity. }
    rewrite Hand0.
    assert (Hnp :
      Sail.privLevel_bits_forwards (concat_vec ('b"0") (Sail._get_Mstatus_SPP ms), ('b"0")) =
      ST.returnM (sail_privilege_of spp)).
    { unfold spp.
      change (Sail._get_Mstatus_SPP ms) with (subrange_vec_dec ms 8 8).
      assert (Hspp_eq : eq_vec (subrange_vec_dec ms 8 8) ('b"1") = bv_bit ms mstatus_SPP_bit)
        by (unfold mstatus_SPP_bit; mword1_bit_eq_vec 8%N).
      destruct (bv_bit ms mstatus_SPP_bit) eqn:Hb.
      - assert (H1 : subrange_vec_dec ms 8 8 = ('b"1")) by (apply eq_vec_true_iff; exact Hspp_eq).
        rewrite H1. vm_compute. reflexivity.
      - assert (H0 : subrange_vec_dec ms 8 8 = ('b"0")).
        { apply eq_vec_false_iff in Hspp_eq.
          apply bv_eq.
          pose proof (bv_unsigned_in_range 1 (subrange_vec_dec ms 8 8)) as Hr.
          change (0 <= bv_unsigned (subrange_vec_dec ms 8 8) < 2) in Hr.
          destruct (Z.eq_dec (bv_unsigned (subrange_vec_dec ms 8 8)) 1) as [H1|H0];
            [exfalso; apply Hspp_eq; apply bv_eq; exact H1 | change (bv_unsigned ('b"0")) with 0; lia]. }
        rewrite H0. vm_compute. reflexivity. }
    rewrite Hnp. cbn beta iota zeta.
    econstructor; [reflexivity |].
    fold hstatus_reg. fold hs'.
    econstructor; [reflexivity |]. fold s1.
    econstructor; [reflexivity |].
    unfold s1. rewrite register_lookup_set_other by reflexivity. fold ms.
    assert (Hs1 : update_subrange_vec_dec ms 8 8 ('b"0") = ms1).
    { unfold update_subrange_vec_dec. rewrite autocast_refl.
      unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      apply (update_slice_1_eq_bv_set_bit ms mstatus_SPP_bit ('b"0")).
      unfold mstatus_SPP_bit; lia. }
    rewrite Hs1.
    econstructor; [reflexivity |]. fold s2.
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
    unfold s2, s1. rewrite register_lookup_set_same.
    assert (Hs2 : update_subrange_vec_dec ms1 1 1 (Sail._get_Mstatus_SPIE ms1) = ms2).
    { unfold update_subrange_vec_dec. rewrite autocast_refl.
      unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      transitivity (bv_set_bit ms1 mstatus_SIE_bit (eq_vec (Sail._get_Mstatus_SPIE ms1) ('b"1"))).
      - apply (update_slice_1_eq_bv_set_bit ms1 mstatus_SIE_bit (Sail._get_Mstatus_SPIE ms1)).
        unfold mstatus_SIE_bit; lia.
      - unfold ms2. f_equal.
         assert (Hb : eq_vec (Sail._get_Mstatus_SPIE ms1) ('b"1") = bv_bit ms1 5%N).
         { change (eq_vec (subrange_vec_dec ms1 5 5) ('b"1") = bv_bit ms1 5%N).
           mword1_bit_eq_vec 5%N. }
        rewrite Hb. unfold ms1.
        rewrite bv_bit_bv_set_bit by (unfold mstatus_SPP_bit; lia).
        cbn [N.eqb]. reflexivity. }
    rewrite Hs2.
    econstructor; [reflexivity |]. fold s3.
    econstructor; [reflexivity |].
    unfold s3. rewrite register_lookup_set_same.
    assert (Hs3 : update_subrange_vec_dec ms2 5 5 ('b"1") = ms3).
    { unfold update_subrange_vec_dec. rewrite autocast_refl.
      unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      apply (update_slice_1_eq_bv_set_bit ms2 mstatus_SPIE_bit ('b"1")).
      unfold mstatus_SPIE_bit; lia. }
    rewrite Hs3.
    econstructor; [reflexivity |]. fold s4.
    assert (Hcond : andb (Instances.generic_neq (sail_privilege_of spp) ST.Machine)
                         Sail.xret_clears_mstatus_mprv = true).
    { unfold spp. destruct (bv_bit ms mstatus_SPP_bit); reflexivity. }
    rewrite Hcond. cbn iota.
    econstructor; [reflexivity |].
    unfold s4. rewrite register_lookup_set_same.
    assert (Hs4 : update_subrange_vec_dec ms3 17 17 ('b"0") = ms4).
    { unfold update_subrange_vec_dec. rewrite autocast_refl.
      unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
      apply (update_slice_1_eq_bv_set_bit ms3 mstatus_MPRV_bit ('b"0")).
      unfold mstatus_MPRV_bit; lia. }
    rewrite Hs4.
    econstructor; [reflexivity |]. fold s5.
    econstructor; [reflexivity |]. fold s6.
    cbn beta iota zeta.
    econstructor; [reflexivity |].
    unfold s6. rewrite register_lookup_set_same.
     change (Sail.xret_clear_dbltrp prev_p (sail_privilege_of spp)) with (ST.returnM tt).
    change (Sail.hartSupports ST.Ext_Zicfilp) with (ST.returnM false). cbn iota.
    assert (Hcsr1 : Sail.csr_name_map_backwards "mstatus" = ST.returnM (Z_to_bv 12 0x300))
      by (vm_compute; reflexivity).
    assert (Hcsr2 : Sail.csr_name_map_backwards "mstatush" = ST.returnM (Z_to_bv 12 0x310))
      by (vm_compute; reflexivity).
     rewrite Hcsr1, Hcsr2.
     cbn [ST.Defs.bind0 ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm].
     eapply sail_run_bind with (m := Sail.read_mstatus tt); [exact Hrm |].
    cbn beta iota zeta.
    unfold ST.Defs.or_boolM.
    assert (Hnv_prev : Sail.privLevel_is_virtual prev_p = false).
     { unfold prev_p.
       unfold sail_priv_reg, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in Hpriv.
       destruct Hpriv as [Hm | [Hsup _]]; [rewrite Hm | rewrite Hsup]; reflexivity. }
     rewrite Hnv_prev. cbn iota.
     econstructor; [reflexivity |].
     unfold s6. rewrite register_lookup_set_same.
     change (Sail.xret_modifies_vsstatus prev_p (sail_privilege_of spp)) with (ST.returnM false).
    cbn beta iota zeta.
    change (Sail.currentlyEnabled ST.Ext_H) with (ST.returnM false). cbn iota.
    change (Sail.get_config_print_exception tt) with false.
    change Sail.plat_reservation_invalidate_on_xret with false.
     cbn [ST.Defs.bind0 ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm].
    change (Sail.prepare_xret_target ST.Supervisor) with (Sail.get_xepc ST.Supervisor).
    unfold Sail.get_xepc.
    econstructor; [reflexivity |].
    fold sepc_reg.
    eapply sail_run_bind; [exact Htra |].
    unfold Sail.set_next_pc.
    econstructor; [reflexivity |].
    constructor.
  - unfold s_final, put_sail_nextpc.
    rewrite register_lookup_set_other by reflexivity.
    unfold s6. rewrite register_lookup_set_other by reflexivity.
    unfold s5. rewrite register_lookup_set_same. exact Hms_eq.
  - unfold s_final, put_sail_nextpc.
    rewrite register_lookup_set_other by reflexivity.
    unfold s6. apply register_lookup_set_same.
  - unfold s_final. rewrite sail_nextpc_put_nextpc. exact Hsepc_s6.
  - intros r Hm Hh Hp Hn.
    unfold s_final, put_sail_nextpc.
    rewrite register_lookup_set_other by (apply xret_register_beq_other; exact Hn).
    unfold s6. rewrite register_lookup_set_other by (apply xret_register_beq_other; exact Hp).
    unfold s5, s4, s3, s2, s1.
    rewrite !register_lookup_set_other by (apply xret_register_beq_other; assumption).
    reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Equivalence under R_hart and CSR/privilege relations                *)
(* ------------------------------------------------------------------ *)

Local Lemma xret_preserves_R_hart h s h' s' cs'
    (Hh : R_hart h s)
    (Hpriv_eq : ST.register_lookup sail_priv_reg s' = sail_privilege_of (hart_priv h'))
    (Hmstatus_eq : ST.register_lookup mstatus_reg s' = csr_mstatus cs')
    (Hpc_eq : hart_pc h' = sail_nextpc s')
    (Hframe : forall (r : ST.register),
      ST.R_bitvector_64 ST.mstatus <> r ->
      ST.R_bitvector_64 ST.hstatus <> r ->
      ST.R_Privilege ST.cur_privilege <> r ->
      ST.R_bitvector_64 ST.nextPC <> r ->
      ST.register_lookup r s' = ST.register_lookup r s)
    (Hxregs : hart_xregs h' = hart_xregs h)
    (Hfregs : hart_fregs h' = hart_fregs h)
    (Hwait : hart_wait h' = hart_wait h)
    (Hsbuf : hart_sbuf h' = hart_sbuf h)
    (Hcsr : hart_csr h' = cs')
    (Hcs_misa : csr_misa cs' = csr_misa (hart_csr h))
    (Hcs_medeleg : csr_medeleg cs' = csr_medeleg (hart_csr h))
    (Hcs_mideleg : csr_mideleg cs' = csr_mideleg (hart_csr h))
    (Hcs_mie : csr_mie cs' = csr_mie (hart_csr h))
    (Hcs_mtvec : csr_mtvec cs' = csr_mtvec (hart_csr h))
    (Hcs_mscratch : csr_mscratch cs' = csr_mscratch (hart_csr h))
    (Hcs_mepc : csr_mepc cs' = csr_mepc (hart_csr h))
    (Hcs_mcause : csr_mcause cs' = csr_mcause (hart_csr h))
    (Hcs_mtval : csr_mtval cs' = csr_mtval (hart_csr h))
    (Hcs_mcounteren : csr_mcounteren cs' = csr_mcounteren (hart_csr h))
    (Hcs_mcountinhibit : csr_mcountinhibit cs' = csr_mcountinhibit (hart_csr h))
    (Hcs_menvcfg : csr_menvcfg cs' = csr_menvcfg (hart_csr h))
    (Hcs_stvec : csr_stvec cs' = csr_stvec (hart_csr h))
    (Hcs_sscratch : csr_sscratch cs' = csr_sscratch (hart_csr h))
    (Hcs_sepc : csr_sepc cs' = csr_sepc (hart_csr h))
    (Hcs_scause : csr_scause cs' = csr_scause (hart_csr h))
    (Hcs_stval : csr_stval cs' = csr_stval (hart_csr h))
    (Hcs_satp : csr_satp cs' = csr_satp (hart_csr h))
    (Hcs_scounteren : csr_scounteren cs' = csr_scounteren (hart_csr h))
    (Hcs_senvcfg : csr_senvcfg cs' = csr_senvcfg (hart_csr h))
    (Hcs_stimecmp : csr_stimecmp cs' = csr_stimecmp (hart_csr h))
    (Hcs_fcsr : csr_fcsr cs' = csr_fcsr (hart_csr h))
    (Hcs_mcycle : csr_mcycle cs' = csr_mcycle (hart_csr h))
    (Hcs_minstret : csr_minstret cs' = csr_minstret (hart_csr h))
    (Hcs_pmp : csr_pmp cs' = csr_pmp (hart_csr h)) :
  R_hart h' (put_sail_pc s' (sail_nextpc s')).
Proof.
  set (sf := put_sail_pc s' (sail_nextpc s')).
  assert (Hsf : forall (r : ST.register),
    ST.R_bitvector_64 ST.mstatus <> r ->
    ST.R_bitvector_64 ST.hstatus <> r ->
    ST.R_Privilege ST.cur_privilege <> r ->
    ST.R_bitvector_64 ST.nextPC <> r ->
    ST.R_bitvector_64 ST.PC <> r ->
    ST.register_lookup r sf = ST.register_lookup r s).
  { intros r Hm Hh0 Hp Hn Hpc.
    unfold sf, put_sail_pc.
    rewrite register_lookup_set_other by (apply xret_register_beq_other; exact Hpc).
    apply Hframe; assumption. }
  constructor.
  - unfold R_pc, sf. rewrite sail_pc_put_pc. exact Hpc_eq.
   - intro r.
     pose proof (R_hart_xregs h s Hh r) as Hrx.
     unfold read_xreg in Hrx |- *. rewrite Hxregs, Hrx.
     unfold sail_xread.
     destruct (sail_xreg r) as [xr|] eqn:Hxr; [|reflexivity].
     symmetry. apply (Hsf (ST.R_bitvector_64 xr)); try discriminate.
     all: intro E; injection E as E;
       pose proof (sail_xreg_ordinal_range r xr Hxr) as Hrange;
       rewrite <- E in Hrange; cbn [ST.num_of_register_bitvector_64] in Hrange; lia.
  - unfold R_privilege, sf, put_sail_pc.
    rewrite register_lookup_set_other by reflexivity. exact Hpriv_eq.
  - rewrite Hcsr.
     destruct (R_hart_machine_csrs h s Hh) as [Hmisa Hms Hmie Hmideleg Hmedeleg Hmtvec Hmepc Hmcause Hmtval].
     constructor.
     + rewrite Hcs_misa. rewrite <- Hmisa. apply (Hsf sail_misa_reg); discriminate.
    + unfold sf, put_sail_pc. rewrite register_lookup_set_other by reflexivity. exact Hmstatus_eq.
     + rewrite Hcs_mie. rewrite <- Hmie. apply (Hsf (ST.R_bitvector_64 ST.mie)); discriminate.
     + rewrite Hcs_mideleg. rewrite <- Hmideleg. apply (Hsf (ST.R_bitvector_64 ST.mideleg)); discriminate.
     + rewrite Hcs_medeleg. rewrite <- Hmedeleg. apply (Hsf (ST.R_bitvector_64 ST.medeleg)); discriminate.
     + rewrite Hcs_mtvec. rewrite <- Hmtvec. apply (Hsf (ST.R_bitvector_64 ST.mtvec)); discriminate.
     + rewrite Hcs_mepc. rewrite <- Hmepc. apply (Hsf mepc_reg); discriminate.
     + rewrite Hcs_mcause. rewrite <- Hmcause. apply (Hsf (ST.R_bitvector_64 ST.mcause)); discriminate.
     + rewrite Hcs_mtval. rewrite <- Hmtval. apply (Hsf (ST.R_bitvector_64 ST.mtval)); discriminate.
  - rewrite Hcsr.
     destruct (R_hart_supervisor_csrs h s Hh) as [Hstvec Hsscratch Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg Hstimecmp].
    constructor.
     + rewrite Hcs_stvec. rewrite <- Hstvec. apply (Hsf (ST.R_bitvector_64 ST.stvec)); discriminate.
     + rewrite Hcs_sscratch. rewrite <- Hsscratch. apply (Hsf (ST.R_bitvector_64 ST.sscratch)); discriminate.
     + rewrite Hcs_sepc. rewrite <- Hsepc. apply (Hsf sepc_reg); discriminate.
     + rewrite Hcs_scause. rewrite <- Hscause. apply (Hsf (ST.R_bitvector_64 ST.scause)); discriminate.
     + rewrite Hcs_stval. rewrite <- Hstval. apply (Hsf (ST.R_bitvector_64 ST.stval)); discriminate.
     + rewrite Hcs_satp. rewrite <- Hsatp. apply (Hsf (ST.R_bitvector_64 ST.satp)); discriminate.
     + rewrite Hcs_scounteren. rewrite <- Hscounteren. apply (Hsf (ST.R_bitvector_32 ST.scounteren)); discriminate.
     + rewrite Hcs_senvcfg. rewrite <- Hsenvcfg. apply (Hsf (ST.R_bitvector_64 ST.senvcfg)); discriminate.
     + rewrite Hcs_stimecmp. rewrite <- Hstimecmp. apply (Hsf (ST.R_bitvector_64 ST.stimecmp)); discriminate.
  - rewrite Hcsr.
     destruct (R_hart_machine_extra_csrs h s Hh) as [Hmscratch Hmcounteren Hmcountinhibit Hmenvcfg].
    constructor.
     + rewrite Hcs_mscratch. rewrite <- Hmscratch. apply (Hsf (ST.R_bitvector_64 ST.mscratch)); discriminate.
     + rewrite Hcs_mcounteren. rewrite <- Hmcounteren. apply (Hsf (ST.R_bitvector_32 ST.mcounteren)); discriminate.
     + rewrite Hcs_mcountinhibit. rewrite <- Hmcountinhibit. apply (Hsf sail_mcountinhibit_reg); discriminate.
     + rewrite Hcs_menvcfg. rewrite <- Hmenvcfg. apply (Hsf (ST.R_bitvector_64 ST.menvcfg)); discriminate.
   - unfold R_counters. rewrite Hcsr.
     destruct (R_hart_counters h s Hh) as [Hcy Hir].
     constructor.
     + rewrite Hcs_mcycle, Hcy. symmetry. apply (Hsf sail_mcycle_reg); discriminate.
     + rewrite Hcs_minstret, Hir. symmetry. apply (Hsf sail_minstret_reg); discriminate.
   - unfold R_counter_inhibit. rewrite Hcsr.
     pose proof (R_hart_counter_inhibit h s Hh) as Hci.
     unfold R_counter_inhibit in Hci.
     rewrite Hcs_mcountinhibit, Hci. symmetry. apply (Hsf sail_mcountinhibit_reg); discriminate.
  - intro r. rewrite Hfregs.
    pose proof (R_hart_fregs h s Hh r) as Hrf.
    rewrite Hrf. unfold sail_fread.
    assert (Hfor : Forall (fun f => ST.register_lookup (ST.R_bitvector_64 f) sf =
                                    ST.register_lookup (ST.R_bitvector_64 f) s) sail_freg_names).
    { repeat constructor; apply Hsf; discriminate. }
     unfold sail_freg.
     pose proof (bv_unsigned_in_range 5 r) as Hr.
     change (0 <= bv_unsigned r < 32) in Hr.
    assert (Hlen : (Z.to_nat (bv_unsigned r) < length sail_freg_names)%nat)
      by (change (length sail_freg_names) with 32%nat; lia).
    rewrite Forall_forall in Hfor.
     symmetry. apply Hfor, nth_In; exact Hlen.
  - unfold R_fcsr. rewrite Hcsr, Hcs_fcsr.
     rewrite <- (R_hart_fcsr h s Hh). apply (Hsf (ST.R_bitvector_32 ST.fcsr)); discriminate.
   - rewrite Hcsr.
     destruct (R_hart_pmp h s Hh) as [Hc Ha].
     constructor; intro i; rewrite Hcs_pmp.
     + rewrite Hc. unfold sail_pmpcfg_at. f_equal. symmetry.
       apply (Hsf (ST.R_vector_64_bitvector_8 ST.pmpcfg_n)); discriminate.
     + rewrite Ha. unfold sail_pmpaddr_at. f_equal. symmetry.
       apply (Hsf (ST.R_vector_64_bitvector_64 ST.pmpaddr_n)); discriminate.
   - change (R_wait h' sf).
     unfold R_wait, sail_hart_state.
     rewrite Hwait, (Hsf SailPostlude.sail_hart_state_reg) by discriminate.
    exact (R_hart_wait h s Hh).
  - destruct (R_hart_boundary_rel h s Hh) as [Hsbuf_old Htrig Hev Help].
    constructor.
    + rewrite Hsbuf. exact Hsbuf_old.
     + rewrite <- Htrig. apply (Hsf SailPostlude.sail_written_trigger_index_reg); discriminate.
     + rewrite <- Hev. apply (Hsf SailPostlude.sail_written_event_index_reg); discriminate.
     + rewrite <- Help. apply (Hsf (ST.R_bitvector_1 ST.elp)); discriminate.
Qed.

Theorem mret_equiv_R_hart h s :
  R_hart h s ->
  hart_priv h = PrivM ->
  bv_extract 11 2 (csr_mstatus (hart_csr h)) <> Z_to_bv 2 2 ->
  bv_bit (csr_mstatus (hart_csr h)) 39 = false ->
  bv_bit (csr_misa (hart_csr h)) 20 = true ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  epc_aligned (csr_misa (hart_csr h)) (csr_mepc (hart_csr h)) ->
  let '(priv', pc', cs') := exec_mret (hart_csr h) in
  let h' := mkHartState priv' pc' (hart_xregs h) (hart_fregs h) cs'
              (hart_reservation h) (hart_wait h) (hart_sbuf h) (hart_tlb h) (hart_icache h) in
  exists tr s',
    sail_run (with_registers reject_effects) (Sail.execute (ST.MRET tt))
      s Sail.RETIRE_SUCCESS s' tr /\
    sail_nextpc s' = pc' /\
    R_hart h' (put_sail_pc s' (sail_nextpc s')).
Proof.
  intros Hh Hpriv Hmpp Hmpv Hu Hsd Hal.
  pose proof (R_hart_privilege h s Hh) as Hp.
  unfold R_privilege in Hp. rewrite Hpriv in Hp.
  pose proof (R_hart_machine_csrs h s Hh) as Hmc.
  rewrite <- (R_mc_mstatus _ _ Hmc) in Hmpp, Hmpv.
  rewrite <- (R_mc_misa _ _ Hmc) in Hu, Hal.
  rewrite <- (R_mc_mepc _ _ Hmc) in Hal.
  destruct (sail_execute_MRET_runs s Hp Hmpp Hmpv Hu Hal)
    as [tr [s' [Hrun [Hms' [Hp' [Hnpc' Hframe]]]]]].
  unfold exec_mret.
  set (ms := csr_mstatus (hart_csr h)).
  assert (Hms_eq : ST.register_lookup mstatus_reg s = ms)
    by exact (R_mc_mstatus _ _ Hmc).
   assert (Hmepc_eq : ST.register_lookup mepc_reg s = csr_mepc (hart_csr h))
     by exact (R_mc_mepc _ _ Hmc).
   exists tr, s'. split; [exact Hrun |]. split.
  - rewrite Hnpc', Hmepc_eq. reflexivity.
  - eapply xret_preserves_R_hart with (h := h) (s := s); try reflexivity;
      cbn [hart_priv hart_pc hart_csr hart_xregs hart_fregs hart_wait hart_sbuf].
    + exact Hh.
    + rewrite Hp', Hms_eq. reflexivity.
    + rewrite Hms', Hms_eq.
      unfold mret_post_mstatus.
      set (mpp := match priv_of_bv (bv_extract 11 2 ms) with Some p => p | None => PrivU end).
      set (ms1 := bv_set_bit ms mstatus_MIE_bit (bv_bit ms mstatus_MPIE_bit)).
      set (ms2 := bv_set_bit ms1 mstatus_MPIE_bit true).
      set (ms3 := bv_set_field ms2 mstatus_MPP_lo (priv_to_bv PrivU)).
      set (ms4 := if negb (bool_decide (mpp = PrivM)) then bv_set_bit ms3 mstatus_MPRV_bit false else ms3).
      symmetry. apply mstatus_sync_sd_preserves with (ms := ms).
      * exact Hsd.
      * unfold ms4, ms3, ms2, ms1.
        destruct (negb (bool_decide (mpp = PrivM)));
          repeat first [
            rewrite bv_extract_13_2_set_bit by (unfold mstatus_MPRV_bit, mstatus_MPIE_bit, mstatus_MIE_bit; lia)
          | rewrite bv_extract_13_2_set_field by (unfold mstatus_MPP_lo; lia)
          ]; reflexivity.
      * unfold ms4, ms3, ms2, ms1.
        destruct (negb (bool_decide (mpp = PrivM))).
         -- rewrite bv_bit_bv_set_bit by (unfold mstatus_MPRV_bit, mstatus_SD_bit; lia).
            cbn [N.eqb].
            rewrite bv_bit_bv_set_field by (unfold mstatus_MPP_lo, mstatus_SD_bit; lia).
            rewrite !bv_bit_bv_set_bit by (unfold mstatus_MPIE_bit, mstatus_MIE_bit, mstatus_SD_bit; lia).
            reflexivity.
         -- rewrite bv_bit_bv_set_field by (unfold mstatus_MPP_lo, mstatus_SD_bit; lia).
            rewrite !bv_bit_bv_set_bit by (unfold mstatus_MPIE_bit, mstatus_MIE_bit, mstatus_SD_bit; lia).
           reflexivity.
    + rewrite Hnpc', Hmepc_eq. reflexivity.
    + intros r Hm _ Hp0 Hn. apply Hframe; assumption.
Qed.

Theorem sret_equiv_R_hart h s :
  R_hart h s ->
  (hart_priv h = PrivM \/
   (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit = false)) ->
  bv_bit (csr_misa (hart_csr h)) 18 = true ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  epc_aligned (csr_misa (hart_csr h)) (csr_sepc (hart_csr h)) ->
  let '(priv', pc', cs') := exec_sret (hart_csr h) in
  let h' := mkHartState priv' pc' (hart_xregs h) (hart_fregs h) cs'
              (hart_reservation h) (hart_wait h) (hart_sbuf h) (hart_tlb h) (hart_icache h) in
  exists tr s',
    sail_run (with_registers reject_effects) (Sail.execute (ST.SRET tt))
      s Sail.RETIRE_SUCCESS s' tr /\
    sail_nextpc s' = pc' /\
    R_hart h' (put_sail_pc s' (sail_nextpc s')).
Proof.
  intros Hh Hpriv Hs Hsd Hal.
  pose proof (R_hart_privilege h s Hh) as Hp.
  pose proof (R_hart_machine_csrs h s Hh) as Hmc.
  pose proof (R_hart_supervisor_csrs h s Hh) as Hsc.
  assert (Hpriv_sail : ST.register_lookup sail_priv_reg s = ST.Machine \/
                       (ST.register_lookup sail_priv_reg s = ST.Supervisor /\
                        bv_bit (ST.register_lookup mstatus_reg s) mstatus_TSR_bit = false)).
   { unfold R_privilege in Hp. unfold sail_priv_reg, mstatus_reg.
    destruct Hpriv as [Hm | [Hsup Htsr]].
    - left. rewrite Hp, Hm. reflexivity.
    - right. split; [rewrite Hp, Hsup; reflexivity | rewrite (R_mc_mstatus _ _ Hmc); exact Htsr]. }
  rewrite <- (R_mc_misa _ _ Hmc) in Hs, Hal.
  rewrite <- (R_sc_sepc _ _ Hsc) in Hal.
  destruct (sail_execute_SRET_runs s Hpriv_sail Hs Hal)
    as [tr [s' [Hrun [Hms' [Hp' [Hnpc' Hframe]]]]]].
  unfold exec_sret.
  set (ms := csr_mstatus (hart_csr h)).
  assert (Hms_eq : ST.register_lookup mstatus_reg s = ms)
    by exact (R_mc_mstatus _ _ Hmc).
   assert (Hsepc_eq : ST.register_lookup sepc_reg s = csr_sepc (hart_csr h))
     by exact (R_sc_sepc _ _ Hsc).
   exists tr, s'. split; [exact Hrun |]. split.
  - rewrite Hnpc', Hsepc_eq. reflexivity.
  - eapply xret_preserves_R_hart with (h := h) (s := s); try reflexivity;
      cbn [hart_priv hart_pc hart_csr hart_xregs hart_fregs hart_wait hart_sbuf].
    + exact Hh.
    + rewrite Hp', Hms_eq. reflexivity.
    + rewrite Hms', Hms_eq.
      unfold sret_post_mstatus.
      set (ms1 := bv_set_bit ms mstatus_SIE_bit (bv_bit ms mstatus_SPIE_bit)).
      set (ms2 := bv_set_bit ms1 mstatus_SPIE_bit true).
      set (ms3 := bv_set_bit ms2 mstatus_SPP_bit false).
      set (ms4 := bv_set_bit ms3 mstatus_MPRV_bit false).
      symmetry. apply mstatus_sync_sd_preserves with (ms := ms).
      * exact Hsd.
      * unfold ms4, ms3, ms2, ms1.
        repeat rewrite bv_extract_13_2_set_bit by (unfold mstatus_MPRV_bit, mstatus_SPP_bit, mstatus_SPIE_bit, mstatus_SIE_bit; lia).
        reflexivity.
      * unfold ms4, ms3, ms2, ms1.
        repeat rewrite bv_bit_bv_set_bit by (unfold mstatus_MPRV_bit, mstatus_SPP_bit, mstatus_SPIE_bit, mstatus_SIE_bit, mstatus_SD_bit; lia).
        reflexivity.
    + rewrite Hnpc', Hsepc_eq. reflexivity.
    + exact Hframe.
Qed.
