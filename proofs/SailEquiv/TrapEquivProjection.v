(* Concrete post-read projections of the checked machine trap write fragment.

   [TrapEquivRegisters.trap_machine_write_fragment] is the MTI machine-mode
   write sequence extracted from [Sail.trap_handler_inner].  This file

     - records the exact post-state of that straight-line run,
     - projects the machine-visible fields mstatus.MPIE/MIE/MPP, mepc,
       mcause, mtval, and cur_privilege,
     - and matches the unconditional core fields against RocqVM
       [take_trap]/[apply_trap] for the narrow profile

         private machine mode, no delegation, cause 7 (MTI),
         interrupt tval = 0, and an EPC on which [legalize_epc] is a no-op.

   Semantic review / genuine source-level gaps found while checking the
   generated assignments (see also [TrapEquivEntry]):

   1. The checked fragment hard-codes the MTI cause word 7.  The generated
      illegal-instruction path writes cause 2 instead, so the fragment's
      mcause theorem is MTI-only.  Likewise it writes mtval = 0, whereas the
      generated illegal-instruction path writes the raw instruction word.

   2. Sail's auto-generated [trap_handler_inner] writes [mepc = pc] without
      calling [legalize_xepc].  RocqVM [take_trap] writes [legalize_epc pc],
      which always clears bit 0.  The two agree on the executable profile
      where [legalize_epc pc = pc] (in particular on even PCs).  This is a
      real difference at the source level, not merely a mask choice.

   3. Sail writes mstatus.MPV (bit 39) and mstatus.GVA (bit 38).  RocqVM
      [take_trap] does not write either bit.  The fragment therefore only
      matches a profile whose pre-state has both bits zero, or whose mstatus
      comparison is restricted to the fields projected below.

   4. The mstatus bit positions and the MPP field [11:11] width two do agree:
      the generated [update_subrange_vec_dec ... 7 7], [3 3], [12 11],
      [39 39], and [38 38] are the same slices as the checked fragment's
      [update_slice] calls.  mcause bit 63 is the interrupt bit and bits
      [62:0] are the zero-extended cause; both generated and checked code
      write exactly those slices.

   No source, manifest, or documentation file is edited by this module. *)

From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart CSR.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailRunDeterminism SailIrqUpdate Bitfield
  TrapEquivEntry TrapEquivRegisters.

Open Scope Z_scope.
Import ListNotations.

Definition sail_privilege_of (p : PrivilegeMode) : ST.Privilege :=
  match p with
  | PrivM => ST.Machine
  | PrivS => ST.Supervisor
  | PrivU => ST.User
  end.

Ltac trap_side := first [ (left; lia) | (right; lia) | lia ].

(* ------------------------------------------------------------------ *)
(* Small slice/update facts used by the projections.                   *)
(* ------------------------------------------------------------------ *)

Lemma extract_concat_low_w {W n m s w} (hi : bv n) (lo : bv m) :
  W = (n + m)%N ->
  (s + w <= m)%N ->
  bv_extract s w (bv_concat W hi lo) = bv_extract s w lo.
Proof. intros ->. apply Bitfield.extract_concat_low. Qed.

Lemma extract_extract_low {W} (w : bv W) (i n j : N)
    (H : (i + n <= j)%N) :
  bv_extract i n (bv_extract 0 j w) = bv_extract i n w.
Proof.
  apply bv_eq.
  rewrite !bv_extract_unsigned.
  cbn [Z.of_N].
  rewrite Z.shiftr_0_r.
  unfold bv_wrap, bv_modulus.
  apply Z.bits_inj_iff'; intros k Hk.
  rewrite Z.testbit_mod_pow2 by lia.
  rewrite Z.testbit_mod_pow2 by lia.
  rewrite Z.shiftr_spec by lia.
  rewrite Z.shiftr_spec by lia.
  rewrite Z.testbit_mod_pow2 by lia.
  destruct (Z.ltb_spec k (Z.of_N n)) as [Hkn|Hkn].
  - assert (Hlt : (k + Z.of_N i <? Z.of_N j) = true).
    { apply Z.ltb_lt.
      pose proof (proj1 (N2Z.inj_le (i + n) j) H) as HZ.
      rewrite N2Z.inj_add in HZ. lia. }
    rewrite Hlt. cbn. reflexivity.
  - cbn. reflexivity.
Qed.

Lemma extract_extract_high {W} (w : bv W) (i n a : N)
    (H : (a + i + n <= W)%N) :
  bv_extract i n (bv_extract a (W - a) w) = bv_extract (a + i) n w.
Proof.
  apply bv_eq.
  rewrite !bv_extract_unsigned.
  cbn [Z.of_N].
  unfold bv_wrap, bv_modulus.
  apply Z.bits_inj_iff'; intros k Hk.
  rewrite Z.testbit_mod_pow2 by lia.
  rewrite Z.testbit_mod_pow2 by lia.
  rewrite Z.shiftr_spec by lia.
  rewrite Z.shiftr_spec by lia.
  rewrite Z.testbit_mod_pow2 by lia.
  destruct (Z.ltb_spec k (Z.of_N n)) as [Hkn|Hkn].
  - assert (Hlt : (k + Z.of_N i <? Z.of_N (W - a)) = true).
    { apply Z.ltb_lt.
      pose proof (proj1 (N2Z.inj_le (a + i + n) W) H) as HZ.
      rewrite N2Z.inj_add in HZ. rewrite N2Z.inj_add in HZ.
      rewrite N2Z.inj_sub by (apply N2Z.inj_le; lia). lia. }
    rewrite Hlt. cbn.
    rewrite Z.shiftr_spec by lia.
    replace (k + Z.of_N i + Z.of_N a) with (k + Z.of_N (a + i)) by
      (rewrite N2Z.inj_add; lia).
    reflexivity.
  - cbn. reflexivity.
Qed.

Lemma extract_extract_high_w {W} (w : bv W) (i n a M : N)
    (HWa : M = (W - a)%N) (H : (a + i + n <= W)%N) :
  bv_extract i n (bv_extract a M w) = bv_extract (a + i) n w.
Proof. subst M. apply extract_extract_high. exact H. Qed.

Lemma extract_update_slice_same {W} (w : bv W) (i n : N) (v : bv n)
    (H : (i + n <= W)%N) :
  bv_extract i n (MachineWord.update_slice w i v) = v.
Proof.
  unfold MachineWord.update_slice, MachineWord.slice.
  set (hi := bv_extract (i + n) (W - n - i) w).
  set (lo := bv_extract 0 i w).
  change (bv_extract i n (bv_concat W hi (bv_concat (i+n) v lo)) = v).
  assert (Hw : W = ((W - n - i) + (i+n))%N).
  { apply N2Z.inj. rewrite N2Z.inj_add.
    rewrite N2Z.inj_sub by (apply N2Z.inj_le; lia).
    rewrite N2Z.inj_sub by (apply N2Z.inj_le; lia).
    rewrite N2Z.inj_add. lia. }
  erewrite (extract_concat_low_w (W := W) (n := W-n-i) (m := i+n)
    (s := i) (w := n)) by (exact Hw || lia).
  rewrite N.add_comm.
  erewrite bv_extract_concat_later by (reflexivity || lia).
  rewrite N.sub_diag.
  apply Bitfield.extract_all.
Qed.

Lemma extract_update_slice_other {W} (w : bv W) (i n j k : N) (v : bv k)
    (HjkW : (j + k <= W)%N) (HinW : (i + n <= W)%N) :
  (i + n <= j)%N \/ (j + k <= i)%N ->
  bv_extract i n (MachineWord.update_slice w j v) = bv_extract i n w.
Proof.
  intros Hdis.
  unfold MachineWord.update_slice, MachineWord.slice.
  assert (Hw : W = ((W - k - j) + (j+k))%N).
  { apply N2Z.inj. rewrite N2Z.inj_add.
    rewrite N2Z.inj_sub by (apply N2Z.inj_le; lia).
    rewrite N2Z.inj_sub by (apply N2Z.inj_le; lia).
    rewrite N2Z.inj_add. lia. }
  destruct Hdis as [Hbelow|Habove].
  - erewrite (extract_concat_low_w (W := W) (n := W-k-j) (m := j+k)
      (s := i) (w := n)) by (exact Hw || lia).
    erewrite (extract_concat_low_w (W := j+k) (n := k) (m := j)
      (s := i) (w := n)) by (apply N.add_comm || lia).
    apply extract_extract_low. exact Hbelow.
  - rewrite (bv_extract_concat_later W (W-k-j) (j+k) i n
      (bv_extract (j+k) (W-k-j) w) (bv_concat (j+k) v (bv_extract 0 j w))
      Habove Hw).
    assert (Hwidth : (W - k - j)%N = (W - (j+k))%N).
    { apply N2Z.inj. rewrite !N2Z.inj_sub by (apply N2Z.inj_le; lia).
      rewrite N2Z.inj_add. lia. }
    erewrite (extract_extract_high_w w (i-(j+k)) n (j+k) (W-k-j))
      by (exact Hwidth || lia).
    replace (j+k + (i-(j+k)))%N with i by
      (apply N2Z.inj; rewrite N2Z.inj_add;
       rewrite N2Z.inj_sub by (apply N2Z.inj_le; lia); lia).
    reflexivity.
Qed.

(* A full-width-overwrite helper for the concrete mcause cause word. *)
Lemma concat_zero_low0 {n} (v : bv n) (z : bv 0) :
  bv_concat n v z = v.
Proof.
  apply bv_eq.
  rewrite (bv_concat_unsigned n 0%N v z) by (apply eq_sym, N.add_0_r).
  assert (Hz : bv_unsigned z = 0).
  { pose proof (bv_unsigned_in_range 0 z) as H.
    change (bv_modulus 0) with 1 in H. lia. }
  rewrite Hz, Z.shiftl_0_r, Z.lor_0_r. reflexivity.
Qed.

Lemma update_zero_63 (w : bv 64) (v : bv 63) :
  MachineWord.update_slice w 0 v = bv_concat 64 (bv_extract 63 1 w) v.
Proof.
  unfold MachineWord.update_slice, MachineWord.slice.
  cbn [N.add N.sub].
  change (bv_concat 64 (bv_extract 63 1 w)
            (bv_concat 63 v (bv_extract 0 0 w)) =
          bv_concat 64 (bv_extract 63 1 w) v).
  rewrite (concat_zero_low0 v (bv_extract 0 0 w)).
  reflexivity.
Qed.

Lemma mcause_word_eq :
  bv_concat 64 (Z_to_bv 1 1) (zero_extend' 63 (Z_to_bv 6 7 : mword 6)) =
  Z_to_bv 64 0x8000000000000007.
Proof.
  apply bv_eq.
  erewrite (Bitfield.concat_unsigned_add 1%N 63%N).
  change (bv_unsigned (Z_to_bv 1 1)) with 1.
  change (bv_unsigned (Z_to_bv 64 0x8000000000000007)) with 0x8000000000000007.
  vm_compute. reflexivity.
Qed.

Lemma update_mcause_mti (w : bv 64) :
  MachineWord.update_slice
    (MachineWord.update_slice w 63 (Z_to_bv 1 1)) 0
    (zero_extend' 63 (Z_to_bv 6 7 : mword 6)) =
  mcause_mti.
Proof.
  rewrite update_zero_63.
  erewrite extract_update_slice_same by lia.
  unfold mcause_mti. apply mcause_word_eq.
Qed.

(* ------------------------------------------------------------------ *)
(* Exact post-state of the checked fragment.                           *)
(* ------------------------------------------------------------------ *)

Definition trap_post_mcause (s : ST.regstate) : word64 :=
  let m := ST.register_lookup mcause_mti_reg s in
  let m1 := MachineWord.update_slice m 63 (Z_to_bv 1 1) in
  MachineWord.update_slice m1 0
    (zero_extend' 63 (Z_to_bv 6 7 : mword 6)).

Definition trap_post_mstatus (s : ST.regstate) : word64 :=
  let ms := ST.register_lookup mstatus_reg s in
  let p := ST.register_lookup priv_reg s in
  let ms1 := MachineWord.update_slice ms 7 (Sail._get_Mstatus_MIE ms) in
  let ms2 := MachineWord.update_slice ms1 3 (Z_to_bv 1 0) in
  let ms3 := MachineWord.update_slice ms2 11 (Sail.privLevel_to_bits p) in
  let ms4 := MachineWord.update_slice ms3 39
    (Sail.bool_to_bit (Sail.privLevel_is_virtual p)) in
  MachineWord.update_slice ms4 38 (Z_to_bv 1 0).

Definition trap_machine_post_state (s : ST.regstate) (pc : word64) : ST.regstate :=
  let m := ST.register_lookup mcause_mti_reg s in
  let m1 := MachineWord.update_slice m 63 (Z_to_bv 1 1) in
  let m2 := MachineWord.update_slice m1 0
    (zero_extend' 63 (Z_to_bv 6 7 : mword 6)) in
  let ms := ST.register_lookup mstatus_reg s in
  let p := ST.register_lookup priv_reg s in
  let ms1 := MachineWord.update_slice ms 7 (Sail._get_Mstatus_MIE ms) in
  let ms2 := MachineWord.update_slice ms1 3 (Z_to_bv 1 0) in
  let ms3 := MachineWord.update_slice ms2 11 (Sail.privLevel_to_bits p) in
  let ms4 := MachineWord.update_slice ms3 39
    (Sail.bool_to_bit (Sail.privLevel_is_virtual p)) in
  let ms5 := MachineWord.update_slice ms4 38 (Z_to_bv 1 0) in
  ST.register_set priv_reg ST.Machine
    (ST.register_set mepc_reg pc
      (ST.register_set mtinst_reg (MachineWord.zeros 64)
        (ST.register_set mtval2_reg (MachineWord.zeros 64)
          (ST.register_set mtval_reg (MachineWord.zeros 64)
            (ST.register_set mstatus_reg ms5
              (ST.register_set mstatus_reg ms4
                (ST.register_set mstatus_reg ms3
                  (ST.register_set mstatus_reg ms2
                    (ST.register_set mstatus_reg ms1
                      (ST.register_set mcause_mti_reg m2
                        (ST.register_set mcause_mti_reg m1 s))))))))))).

Lemma trap_machine_write_fragment_exact_run (s : ST.regstate) (pc : word64) :
  exists tr, sail_run (with_registers reject_effects)
    (trap_machine_write_fragment pc) s tt
    (trap_machine_post_state s pc) tr.
Proof.
  eexists.
  unfold trap_machine_write_fragment, trap_machine_post_state,
    trap_post_mcause, trap_post_mstatus.
  repeat frag_step.
  all: try (repeat (try (rewrite register_lookup_set_other by reflexivity);
                      try (rewrite register_lookup_set_same))).
  all: constructor.
Qed.

Lemma trap_machine_write_fragment_post_state (s : ST.regstate) (pc : word64)
    (s' : ST.regstate) tr :
  sail_run (with_registers reject_effects)
    (trap_machine_write_fragment pc) s tt s' tr ->
  s' = trap_machine_post_state s pc.
Proof.
  intro Hrun.
  destruct (trap_machine_write_fragment_exact_run s pc) as [tr0 H0].
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun H0)
    as [_ [Hs _]].
  exact Hs.
Qed.

(* ------------------------------------------------------------------ *)
(* Concrete post-read field projections.                               *)
(* ------------------------------------------------------------------ *)

Lemma trap_fragment_mcause (s : ST.regstate) (pc : word64)
    (s' : ST.regstate) tr :
  sail_run (with_registers reject_effects)
    (trap_machine_write_fragment pc) s tt s' tr ->
  ST.register_lookup mcause_mti_reg s' = trap_post_mcause s.
Proof.
  intro Hrun.
  rewrite (trap_machine_write_fragment_post_state s pc s' tr Hrun).
  unfold trap_machine_post_state. cbn.
  repeat rewrite register_lookup_set_other by reflexivity.
  rewrite register_lookup_set_same. reflexivity.
Qed.

Lemma trap_fragment_mstatus (s : ST.regstate) (pc : word64)
    (s' : ST.regstate) tr :
  sail_run (with_registers reject_effects)
    (trap_machine_write_fragment pc) s tt s' tr ->
  ST.register_lookup mstatus_reg s' = trap_post_mstatus s.
Proof.
  intro Hrun.
  rewrite (trap_machine_write_fragment_post_state s pc s' tr Hrun).
  unfold trap_machine_post_state. cbn.
  repeat rewrite register_lookup_set_other by reflexivity.
  rewrite register_lookup_set_same. reflexivity.
Qed.

Lemma trap_fragment_mepc (s : ST.regstate) (pc : word64)
    (s' : ST.regstate) tr :
  sail_run (with_registers reject_effects)
    (trap_machine_write_fragment pc) s tt s' tr ->
  ST.register_lookup mepc_reg s' = pc.
Proof.
  intro Hrun.
  rewrite (trap_machine_write_fragment_post_state s pc s' tr Hrun).
  unfold trap_machine_post_state. cbn.
  repeat rewrite register_lookup_set_other by reflexivity.
  rewrite register_lookup_set_same. reflexivity.
Qed.

Lemma trap_fragment_mtval (s : ST.regstate) (pc : word64)
    (s' : ST.regstate) tr :
  sail_run (with_registers reject_effects)
    (trap_machine_write_fragment pc) s tt s' tr ->
  ST.register_lookup mtval_reg s' = MachineWord.zeros 64.
Proof.
  intro Hrun.
  rewrite (trap_machine_write_fragment_post_state s pc s' tr Hrun).
  unfold trap_machine_post_state. cbn.
  repeat rewrite register_lookup_set_other by reflexivity.
  rewrite register_lookup_set_same. reflexivity.
Qed.

Lemma trap_fragment_priv (s : ST.regstate) (pc : word64)
    (s' : ST.regstate) tr :
  sail_run (with_registers reject_effects)
    (trap_machine_write_fragment pc) s tt s' tr ->
  ST.register_lookup priv_reg s' = ST.Machine.
Proof.
  intro Hrun.
  rewrite (trap_machine_write_fragment_post_state s pc s' tr Hrun).
  unfold trap_machine_post_state. cbn.
  rewrite register_lookup_set_same. reflexivity.
Qed.

Lemma trap_post_mcause_mti (s : ST.regstate) :
  trap_post_mcause s = mcause_mti.
Proof.
  unfold trap_post_mcause.
  apply update_mcause_mti.
Qed.

(* Concrete projection helpers for the fixed mstatus slices. *)
Lemma ext7_ignore38 (w : bv 64) (v : bv 1) :
  bv_extract 7 1 (MachineWord.update_slice w 38 v) = bv_extract 7 1 w.
Proof. intros. apply extract_update_slice_other; [lia|lia|left; lia]. Qed.

Lemma ext7_ignore39 (w : bv 64) (v : bv 1) :
  bv_extract 7 1 (MachineWord.update_slice w 39 v) = bv_extract 7 1 w.
Proof. intros. apply extract_update_slice_other; [lia|lia|left; lia]. Qed.

Lemma ext7_ignore11 (w : bv 64) (v : bv 2) :
  bv_extract 7 1 (MachineWord.update_slice w 11 v) = bv_extract 7 1 w.
Proof. intros. apply extract_update_slice_other; [lia|lia|left; lia]. Qed.

Lemma ext7_ignore3 (w : bv 64) (v : bv 1) :
  bv_extract 7 1 (MachineWord.update_slice w 3 v) = bv_extract 7 1 w.
Proof. intros. apply extract_update_slice_other; [lia|lia|right; lia]. Qed.

Lemma ext7_set7 (w : bv 64) (v : bv 1) :
  bv_extract 7 1 (MachineWord.update_slice w 7 v) = v.
Proof. intros. apply extract_update_slice_same. lia. Qed.

Lemma ext3_ignore38 (w : bv 64) (v : bv 1) :
  bv_extract 3 1 (MachineWord.update_slice w 38 v) = bv_extract 3 1 w.
Proof. intros. apply extract_update_slice_other; [lia|lia|left; lia]. Qed.

Lemma ext3_ignore39 (w : bv 64) (v : bv 1) :
  bv_extract 3 1 (MachineWord.update_slice w 39 v) = bv_extract 3 1 w.
Proof. intros. apply extract_update_slice_other; [lia|lia|left; lia]. Qed.

Lemma ext3_ignore11 (w : bv 64) (v : bv 2) :
  bv_extract 3 1 (MachineWord.update_slice w 11 v) = bv_extract 3 1 w.
Proof. intros. apply extract_update_slice_other; [lia|lia|left; lia]. Qed.

Lemma ext3_set3 (w : bv 64) (v : bv 1) :
  bv_extract 3 1 (MachineWord.update_slice w 3 v) = v.
Proof. intros. apply extract_update_slice_same. lia. Qed.

Lemma ext11_ignore38 (w : bv 64) (v : bv 1) :
  bv_extract 11 2 (MachineWord.update_slice w 38 v) = bv_extract 11 2 w.
Proof. intros. apply extract_update_slice_other; [lia|lia|left; lia]. Qed.

Lemma ext11_ignore39 (w : bv 64) (v : bv 1) :
  bv_extract 11 2 (MachineWord.update_slice w 39 v) = bv_extract 11 2 w.
Proof. intros. apply extract_update_slice_other; [lia|lia|left; lia]. Qed.

Lemma ext11_set11 (w : bv 64) (v : bv 2) :
  bv_extract 11 2 (MachineWord.update_slice w 11 v) = v.
Proof. intros. apply extract_update_slice_same. lia. Qed.

(* mstatus MPIE: the generated write at bit 7 copies the old MIE. *)
Lemma trap_post_mstatus_MPIE (s : ST.regstate) :
  bv_extract 7 1 (trap_post_mstatus s) =
  Sail._get_Mstatus_MIE (ST.register_lookup mstatus_reg s).
Proof.
  unfold trap_post_mstatus.
  cbn zeta.
  set (wms := ST.register_lookup mstatus_reg s).
  set (wp := ST.register_lookup priv_reg s).
  set (wms1 := MachineWord.update_slice wms 7 (Sail._get_Mstatus_MIE wms)).
  set (wms2 := MachineWord.update_slice wms1 3 (Z_to_bv 1 0)).
  set (wms3 := MachineWord.update_slice wms2 11 (Sail.privLevel_to_bits wp)).
  set (wms4 := MachineWord.update_slice wms3 39
    (Sail.bool_to_bit (Sail.privLevel_is_virtual wp))).
  rewrite ext7_ignore38.
  unfold wms4.
  rewrite ext7_ignore39.
  unfold wms3.
  rewrite ext7_ignore11.
  unfold wms2.
  rewrite ext7_ignore3.
  unfold wms1.
  rewrite ext7_set7.
  reflexivity.
Qed.

(* mstatus MIE: the generated write at bit 3 clears it. *)
Lemma trap_post_mstatus_MIE (s : ST.regstate) :
  bv_extract 3 1 (trap_post_mstatus s) = Z_to_bv 1 0.
Proof.
  unfold trap_post_mstatus.
  cbn zeta.
  set (wms := ST.register_lookup mstatus_reg s).
  set (wp := ST.register_lookup priv_reg s).
  set (wms1 := MachineWord.update_slice wms 7 (Sail._get_Mstatus_MIE wms)).
  set (wms2 := MachineWord.update_slice wms1 3 (Z_to_bv 1 0)).
  set (wms3 := MachineWord.update_slice wms2 11 (Sail.privLevel_to_bits wp)).
  set (wms4 := MachineWord.update_slice wms3 39
    (Sail.bool_to_bit (Sail.privLevel_is_virtual wp))).
  rewrite ext3_ignore38.
  unfold wms4.
  rewrite ext3_ignore39.
  unfold wms3.
  rewrite ext3_ignore11.
  unfold wms2.
  rewrite ext3_set3.
  reflexivity.
Qed.

(* mstatus MPP: the generated write at [12:11] stores the privilege bits. *)
Lemma trap_post_mstatus_MPP (s : ST.regstate) :
  bv_extract 11 2 (trap_post_mstatus s) =
  Sail.privLevel_to_bits (ST.register_lookup priv_reg s).
Proof.
  unfold trap_post_mstatus.
  cbn zeta.
  set (wms := ST.register_lookup mstatus_reg s).
  set (wp := ST.register_lookup priv_reg s).
  set (wms1 := MachineWord.update_slice wms 7 (Sail._get_Mstatus_MIE wms)).
  set (wms2 := MachineWord.update_slice wms1 3 (Z_to_bv 1 0)).
  set (wms3 := MachineWord.update_slice wms2 11 (Sail.privLevel_to_bits wp)).
  set (wms4 := MachineWord.update_slice wms3 39
    (Sail.bool_to_bit (Sail.privLevel_is_virtual wp))).
  rewrite ext11_ignore38.
  unfold wms4.
  rewrite ext11_ignore39.
  unfold wms3.
  rewrite ext11_set11.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Matching the unconditional core fields of RocqVM [take_trap].       *)
(* ------------------------------------------------------------------ *)

Lemma apply_trap_machine_mepc h is_irq code tval :
  hart_priv h = PrivM ->
  csr_mepc (hart_csr (apply_trap h is_irq code tval)) =
  legalize_epc (hart_pc h).
Proof.
  intro Hpriv.
  unfold apply_trap, take_trap.
  rewrite Hpriv. cbn. reflexivity.
Qed.

Lemma apply_trap_machine_mtval h is_irq code tval :
  hart_priv h = PrivM ->
  csr_mtval (hart_csr (apply_trap h is_irq code tval)) = tval.
Proof.
  intro Hpriv.
  unfold apply_trap, take_trap.
  rewrite Hpriv. cbn. reflexivity.
Qed.

Lemma apply_trap_machine_priv h is_irq code tval :
  hart_priv h = PrivM ->
  hart_priv (apply_trap h is_irq code tval) = PrivM.
Proof.
  intro Hpriv.
  unfold apply_trap, take_trap.
  rewrite Hpriv. cbn. reflexivity.
Qed.

Theorem trap_fragment_mti_mcause_agrees h s pc s' tr :
  hart_priv h = PrivM ->
  sail_run (with_registers reject_effects)
    (trap_machine_write_fragment pc) s tt s' tr ->
  ST.register_lookup mcause_mti_reg s' =
  csr_mcause (hart_csr (apply_trap h true 7 (MachineWord.zeros 64))).
Proof.
  intros Hpriv Hrun.
  rewrite (trap_fragment_mcause s pc s' tr Hrun).
  rewrite trap_post_mcause_mti.
  symmetry. apply apply_trap_mti_mcause. exact Hpriv.
Qed.

Theorem trap_fragment_mti_mepc_agrees h s pc s' tr :
  hart_priv h = PrivM ->
  hart_pc h = pc ->
  legalize_epc pc = pc ->
  sail_run (with_registers reject_effects)
    (trap_machine_write_fragment pc) s tt s' tr ->
  ST.register_lookup mepc_reg s' =
  csr_mepc (hart_csr (apply_trap h true 7 (MachineWord.zeros 64))).
Proof.
  intros Hpriv Hpc Hlegal Hrun.
  rewrite (trap_fragment_mepc s pc s' tr Hrun).
  rewrite apply_trap_machine_mepc by exact Hpriv.
  rewrite Hpc, Hlegal. reflexivity.
Qed.

Theorem trap_fragment_mti_mtval_agrees h s pc s' tr :
  hart_priv h = PrivM ->
  sail_run (with_registers reject_effects)
    (trap_machine_write_fragment pc) s tt s' tr ->
  ST.register_lookup mtval_reg s' =
  csr_mtval (hart_csr (apply_trap h true 7 (MachineWord.zeros 64))).
Proof.
  intros Hpriv Hrun.
  rewrite (trap_fragment_mtval s pc s' tr Hrun).
  symmetry. apply apply_trap_machine_mtval. exact Hpriv.
Qed.

Theorem trap_fragment_mti_priv_agrees h s pc s' tr :
  hart_priv h = PrivM ->
  sail_run (with_registers reject_effects)
    (trap_machine_write_fragment pc) s tt s' tr ->
  ST.register_lookup priv_reg s' =
  sail_privilege_of (hart_priv (apply_trap h true 7 (MachineWord.zeros 64))).
Proof.
  intros Hpriv Hrun.
  rewrite (trap_fragment_priv s pc s' tr Hrun).
  rewrite apply_trap_machine_priv by exact Hpriv.
  reflexivity.
Qed.
