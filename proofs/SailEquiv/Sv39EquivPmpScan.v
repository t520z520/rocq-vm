From Stdlib Require Import List ZArith Lia Bool Program.Equality.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords Instances.
From Riscv Require Import sail_riscv_types.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn RamReadAdapter
  PmpEquiv PmpEquivTor PmpEquivTorRun PmpEquivTorComplete
  Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivCheckedPte.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Definition sv39_pmp_index (i : Fin.t 16) : Z := Z.of_nat (proj1_sig (Fin.to_nat i)).

Definition sv39_sail_prev_pmpaddr (s : ST.regstate) (i : Z) : mword 64 :=
  if i >? 0 then sail_pmpaddr s (i - 1) else Sail.zeros' 64.

(** Per-entry agreement suffices for the scan, including when several entries
    match. The permission byte belongs to the first matching entry. *)
Record R_sv39_pmp_matches (st : PmpState) (s : ST.regstate) (pa : paddr) : Prop := {
  sv39_pmp_match_cfg : forall i, sail_pmpcfg s (sv39_pmp_index i) = pmp_cfg st i;
  sv39_pmp_match_addr : forall i,
    Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z W8))
      (sail_pmpcfg s (sv39_pmp_index i)) (sail_pmpaddr s (sv39_pmp_index i))
      (sv39_sail_prev_pmpaddr s (sv39_pmp_index i)) =
    ST.returnM (pmp_match_to_sail
      (pmp_match_range (pmp_entry_range st i) (bv_unsigned pa) (width_bytes_Z W8)))
}.

Local Definition pte_pmp_result (allow : bool) : option ST.ExceptionType :=
  if allow then None else Some (pmp_sail_fault AccLoad).

Local Lemma pmp_read_addr_exact base size s ram i :
  exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.pmpReadAddrReg i) (s, ram) (sail_pmpaddr s i) (s, ram) tr.
Proof.
  unfold Sail.pmpReadAddrReg, sail_pmpaddr. eexists.
  econstructor; [reflexivity |]. econstructor; [reflexivity |]. constructor.
Qed.

Local Ltac pmp_follow_match Hmatch Hcfg Hrest :=
  rewrite Hmatch, mr_lift_return, mr_bind_return;
  cbn [pmp_match_to_sail];
  cbn beta iota;
  first
    [ rewrite mr_bind_return; exact Hrest
    | rewrite sail_access_fault_pmp, mr_lift_return, mr_bind_return;
      constructor
    | rewrite sail_perm_eq, Hcfg, mr_lift_return;
      unfold ST.Defs.or_boolM;
      rewrite mr_bind_return;
      cbn beta iota;
      rewrite ?generic_eq_supervisor_machine_false;
      destruct (pmp_perm_ok _ AccLoad);
      repeat (cbn beta iota; rewrite ?mr_bind_return, ?sail_access_fault_pmp, ?mr_lift_return);
      constructor ].

Local Lemma pmp_scan_run base size st s ram pa
    (d : ST.MR (option ST.ExceptionType) (option ST.ExceptionType)) :
  R_sv39_pmp_matches st s pa ->
  sail_run (registers_and_ram_reads base size)
    (ST.Defs.catch_early_return d) (s, ram) (pte_pmp_result false) (s, ram) [] ->
  forall indices from,
    map sv39_pmp_index indices = map Z.of_nat (seq from (length indices)) ->
    (from + length indices = 16)%nat ->
    exists tr, sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (ST.Defs.bind0
          (ST.Defs.foreach_ZM_up' (Z.of_nat from) 15 1 (length indices) tt
            (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z W8)
              (pmp_sail_access AccLoad) (pmp_sail_priv PrivS))) d))
      (s, ram)
      (pte_pmp_result (pmp_check_loop st PrivS (bv_unsigned pa) (width_bytes_Z W8)
        AccLoad indices)) (s, ram) tr.
Proof.
  intros [Hcfg Hmatch] Hd indices.
  induction indices as [|i rest IH]; intros from Hindices Hbound.
  - cbn [length] in Hbound. assert (Hfrom : from = 16%nat) by lia. subst from.
    exact (ex_intro _ [] Hd).
  - cbn [length map seq] in Hindices, Hbound.
    injection Hindices as Hindex Hrest_indices.
    destruct (IH (S from) Hrest_indices ltac:(lia)) as [trest Hrest].
    replace (Z.of_nat (S from)) with (Z.of_nat from + 1) in Hrest by lia.
    specialize (Hmatch i) as Hcurmatch.
    specialize (Hcfg i) as Hcurcfg.
    rewrite Hindex in Hcurmatch, Hcurcfg.
    destruct (pmp_read_addr_exact base size s ram (Z.of_nat from - 1)) as [tprev Hprev].
    destruct (pmp_read_addr_exact base size s ram (Z.of_nat from)) as [tcur Hcur].
    cbn [length ST.Defs.foreach_ZM_up' pmp_check_loop].
    assert (Hguard : (Z.of_nat from <=? 15) = true) by (apply Z.leb_le; lia).
    rewrite Hguard. clear Hguard.
    unfold ST.Defs.bind0, pmp_loop_body at 1.
    cbn beta iota.
    unfold sv39_sail_prev_pmpaddr in Hcurmatch.
    unfold sail_pmpcfg in Hcurmatch, Hcurcfg.
    destruct (Z.of_nat from >? 0).
    + destruct (pmp_match_range (pmp_entry_range st i) (bv_unsigned pa) (width_bytes_Z W8));
        eexists.
      all: eapply run_lift_then_catch3; [intros; reflexivity | exact Hprev |].
      all: cbn beta iota.
      all: eapply run_lift_then_catch3;
        [intros; reflexivity | econstructor; [reflexivity | constructor] |].
      all: cbn beta iota.
      all: eapply run_lift_then_catch3; [intros; reflexivity | exact Hcur |].
      all: cbn beta iota; pmp_follow_match Hcurmatch Hcurcfg Hrest.
    + destruct (pmp_match_range (pmp_entry_range st i) (bv_unsigned pa) (width_bytes_Z W8));
        eexists; rewrite mr_bind_return; cbn beta iota.
      all: eapply run_lift_then_catch3;
        [intros; reflexivity | econstructor; [reflexivity | constructor] |].
      all: cbn beta iota.
      all: eapply run_lift_then_catch3; [intros; reflexivity | exact Hcur |].
      all: cbn beta iota; pmp_follow_match Hcurmatch Hcurcfg Hrest.
Qed.

Theorem sv39_pmp_scan_plain_agrees base size st s ram pa :
  R_sv39_pmp_matches st s pa ->
  exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.Load ST.PageTableEntry) ST.Supervisor)
    (s, ram) (pte_pmp_result (pmp_check st PrivS pa W8 AccLoad)) (s, ram) tr.
Proof.
  intro Hmatch.
  pose (d :=
    if Instances.generic_eq (pmp_sail_priv PrivS) ST.Machine
    then ST.Defs.returnR (E := ST.exception) (option ST.ExceptionType) None
    else ST.Defs.bind (ST.Defs.liftR (Sail.accessFaultFromAccessType (pmp_sail_access AccLoad)))
      (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e))).
  assert (Hd : sail_run (registers_and_ram_reads base size)
    (ST.Defs.catch_early_return d) (s, ram) (pte_pmp_result false) (s, ram) []) by constructor.
  destruct (pmp_scan_run base size st s ram pa d Hmatch Hd all_pmp_indices 0
    ltac:(reflexivity) ltac:(reflexivity)) as [tr Hrun].
  exists tr.
  change (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.Load ST.PageTableEntry) ST.Supervisor)
    with (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z W8) (pmp_sail_access AccLoad) (pmp_sail_priv PrivS)).
  unfold Sail.pmpCheck.
  change Sail.sys_pmp_count with 16.
  change (Z.eqb 16 0) with false.
  cbn beta iota.
  change (16 - 1) with 15.
  unfold ST.Defs.foreach_ZM_up.
  change (S (Z.abs_nat (0 - 15))) with (length all_pmp_indices).
  exact Hrun.
Qed.

Theorem sv39_pmp_scan_agrees base size st s ram pa :
  R_sv39_pmp_matches st s pa ->
  exists tr, sail_run (registers_and_pte_reads base size)
    (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.Load ST.PageTableEntry) ST.Supervisor)
    (s, ram) (pte_pmp_result (pmp_check st PrivS pa W8 AccLoad)) (s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intro Hmatch.
  destruct (sv39_pmp_scan_plain_agrees base size st s ram pa Hmatch) as [tr Hrun].
  exists tr. eapply plain_read_run_no_pte. exact Hrun.
Qed.

(** Corresponding configuration and address registers at all sixteen usable entries. *)
Record R_sv39_pmp_table (st : PmpState) (s : ST.regstate) : Prop := {
  sv39_pmp_table_cfg : forall i, sail_pmpcfg s (sv39_pmp_index i) = pmp_cfg st i;
  sv39_pmp_table_addr : forall i, sail_pmpaddr s (sv39_pmp_index i) = pmp_addr st i
}.

Local Definition pmp_prev_addr (st : PmpState) (i : Fin.t 16) : mword 64 :=
  match Fin.to_nat i with
  | exist _ O _ => Sail.zeros' 64
  | exist _ (S m) Hlt =>
      pmp_addr st (Fin.of_nat_lt (Nat.lt_trans m (S m) 16 (Nat.lt_succ_diag_r m) Hlt))
  end.

Local Lemma pmp_prev_addr_agrees st s i :
  R_sv39_pmp_table st s ->
  sv39_sail_prev_pmpaddr s (sv39_pmp_index i) = pmp_prev_addr st i.
Proof.
  intros [_ Haddr].
  unfold sv39_sail_prev_pmpaddr, sv39_pmp_index, pmp_prev_addr.
  destruct (Fin.to_nat i) as [[|m] Hlt]; [reflexivity |].
  cbn [proj1_sig].
  assert (Hg : (Z.of_nat (S m) >? 0) = true) by (apply Z.gtb_lt; lia).
  rewrite Hg. rewrite <- Haddr.
  unfold sv39_pmp_index. rewrite Fin.to_nat_of_nat. cbn [proj1_sig].
  now replace (Z.of_nat (S m) - 1) with (Z.of_nat m) by lia.
Qed.

Local Definition sail_pmp_cfg_mode (cfg : mword 8) :=
  match pmpcfg_mode cfg with
  | PmpOFF => ST.OFF
  | PmpTOR => ST.TOR
  | PmpNA4 => ST.NA4
  | PmpNAPOT => ST.NAPOT
  end.

Local Lemma pmp_cfg_mode_agrees cfg :
  Sail.pmpAddrMatchType_encdec_backwards (Sail._get_Pmpcfg_ent_A cfg) =
    sail_pmp_cfg_mode cfg.
Proof.
  unfold Sail._get_Pmpcfg_ent_A. rewrite sail_slice_pmp_a.
  unfold sail_pmp_cfg_mode, pmpcfg_mode.
  set (field := bv_extract 3 2 cfg).
  change (Sail.pmpAddrMatchType_encdec_backwards field =
    match (match @bv_unsigned 2 field with
      | 0 => PmpOFF | 1 => PmpTOR | 2 => PmpNA4 | _ => PmpNAPOT
      end) with
    | PmpOFF => ST.OFF | PmpTOR => ST.TOR | PmpNA4 => ST.NA4 | PmpNAPOT => ST.NAPOT
    end).
  pose proof (bv_unsigned_in_range 2 field) as Hrange.
  change (bv_modulus 2) with 4 in Hrange.
  assert (Hv : bv_unsigned field = 0 \/ bv_unsigned field = 1 \/
    bv_unsigned field = 2 \/ bv_unsigned field = 3) by lia.
  destruct Hv as [Hv | [Hv | [Hv | Hv]]];
    let E := fresh in
    match type of Hv with _ = ?n => assert (E : field = Z_to_bv 2 n) by (apply bv_eq; exact Hv) end;
    now rewrite E.
Qed.

Local Definition sail_napot_mask (a : mword 64) : mword 64 :=
  xor_vec a (add_vec_int a 1).

Definition sv39_pmp_napot_bounds_agree (a : mword 64) : Prop :=
  let n := count_trailing_ones 54 (bv_unsigned a) in
  bv_unsigned (and_vec a (not_vec (sail_napot_mask a))) =
    Z.land (bv_unsigned a) (Z.lnot (Z.ones n)) /\
  4 * (bv_unsigned (sail_napot_mask a) + 1) = 2 ^ (n + 3).

Local Lemma pmp_lxor_cons_bit a b (x y : bool) :
  Z.lxor (2 * a + Z.b2z x) (2 * b + Z.b2z y) =
    2 * Z.lxor a b + Z.b2z (xorb x y).
Proof.
  apply Z.bits_inj'. intros j Hj.
  destruct (Z.eq_dec j 0) as [-> | Hnz].
  - now rewrite Z.lxor_spec, !Z.testbit_0_r.
  - replace j with (Z.succ (j - 1)) by lia.
    rewrite Z.lxor_spec, !Z.testbit_succ_r by lia.
    apply eq_sym, Z.lxor_spec.
Qed.

Local Lemma pmp_napot_trailing_ones fuel a :
  0 <= a < 2 ^ Z.of_nat fuel ->
  let k := count_trailing_ones fuel a in
  0 <= k <= Z.of_nat fuel /\ Z.testbit a k = false /\ Z.lxor a (a + 1) = Z.ones (k + 1).
Proof.
  revert a. induction fuel as [|fuel IH]; intros a Hbound.
  - change (2 ^ Z.of_nat 0) with 1 in Hbound.
    assert (a = 0) by lia. now subst.
  - destruct (Z.exists_div2 a) as [b [odd ->]].
    change (count_trailing_ones (S fuel) (2 * b + Z.b2z odd)) with
      (if Z.testbit (2 * b + Z.b2z odd) 0
       then 1 + count_trailing_ones fuel (Z.shiftr (2 * b + Z.b2z odd) 1) else 0).
    rewrite Z.testbit_0_r. destruct odd.
    + change (Z.b2z true) with 1 in Hbound.
      rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hbound by lia.
      assert (Hb : 0 <= b < 2 ^ Z.of_nat fuel) by lia.
      specialize (IH b Hb). cbv zeta in IH.
      destruct IH as [Hk [Hbit Hxor]].
      replace (Z.shiftr (2 * b + Z.b2z true) 1) with b.
      2: { rewrite Z.shiftr_div_pow2 by lia.
           change (2 ^ 1) with 2. rewrite Z.add_comm. symmetry. apply Z.add_b2z_double_div2. }
      cbv zeta. split; [lia |]. split.
      * replace (1 + count_trailing_ones fuel b) with (Z.succ (count_trailing_ones fuel b)) by lia.
        now rewrite Z.testbit_succ_r by lia.
      * replace (2 * b + Z.b2z true + 1) with (2 * (b + 1) + Z.b2z false) by (cbn [Z.b2z]; ring).
        rewrite pmp_lxor_cons_bit, Hxor.
        rewrite !Z.ones_equiv.
        replace (1 + count_trailing_ones fuel b + 1) with
          (Z.succ (count_trailing_ones fuel b + 1)) by lia.
        rewrite Z.pow_succ_r by lia. cbn [xorb Z.b2z]. lia.
    + cbv zeta. split; [lia |]. split; [apply Z.testbit_0_r |].
      replace (2 * b + Z.b2z false + 1) with (2 * b + Z.b2z true) by (cbn [Z.b2z]; ring).
      now rewrite pmp_lxor_cons_bit, Z.lxor_nilpotent.
Qed.

Local Lemma pmp_napot_clear_trailing a k :
  0 <= k ->
  Z.testbit a k = false ->
  Z.land a (Z.lnot (Z.ones (k + 1))) = Z.land a (Z.lnot (Z.ones k)).
Proof.
  intros Hk Hbit. apply Z.bits_inj'. intros j Hj.
  rewrite !Z.land_spec, !Z.lnot_spec by lia.
  destruct (Z.lt_ge_cases j k) as [Hlow | Hhigh].
  - now rewrite !Z.ones_spec_low by lia.
  - destruct (Z.eq_dec j k) as [-> | Hneq].
    + now rewrite Hbit.
    + now rewrite !Z.ones_spec_high by lia.
Qed.

Lemma pmp_napot_bounds_legal (a : mword 64) :
  bv_unsigned a < 2 ^ 54 -> sv39_pmp_napot_bounds_agree a.
Proof.
  intro Haddr.
  pose proof (bv_unsigned_in_range 64 a) as Hword.
  assert (Hlegal : 0 <= bv_unsigned a < 2 ^ Z.of_nat 54)
    by (split; [exact (proj1 Hword) | exact Haddr]).
  destruct (pmp_napot_trailing_ones 54 (bv_unsigned a) Hlegal) as [Hk [Hbit Hxor]].
  unfold sv39_pmp_napot_bounds_agree.
  cbv zeta.
  set (mask := bv_xor a (bv_add a (Z_to_bv 64 1))).
  change (bv_unsigned (bv_and a (bv_not mask)) =
    Z.land (bv_unsigned a) (Z.lnot (Z.ones (count_trailing_ones 54 (bv_unsigned a)))) /\
    4 * (bv_unsigned mask + 1) = 2 ^ (count_trailing_ones 54 (bv_unsigned a) + 3)).
  assert (Hmask : bv_unsigned mask = Z.ones (count_trailing_ones 54 (bv_unsigned a) + 1)).
  { unfold mask. rewrite bv_xor_unsigned, bv_add_unsigned.
    change (bv_unsigned (Z_to_bv 64 1)) with 1.
    rewrite bv_wrap_small; [exact Hxor |].
    change (0 <= bv_unsigned a + 1 < 2 ^ 64). lia. }
  split.
  - set (k := count_trailing_ones 54 (bv_unsigned a)) in *.
    rewrite bv_and_unsigned, bv_not_unsigned, Hmask.
    rewrite <- (pmp_napot_clear_trailing (bv_unsigned a) k ltac:(lia) Hbit).
    change (Z.land (bv_unsigned a) (Z.lnot (Z.ones (k + 1)) mod 2 ^ 64) =
      Z.land (bv_unsigned a) (Z.lnot (Z.ones (k + 1)))).
    rewrite <- Z.land_ones by lia.
    rewrite (Z.land_comm (Z.lnot _) (Z.ones 64)).
    rewrite Z.land_assoc, Z.land_ones by lia.
    rewrite Z.mod_small; [reflexivity | exact Hword].
  - rewrite Hmask, Z.ones_equiv.
    replace (4 * (Z.pred (2 ^ (count_trailing_ones 54 (bv_unsigned a) + 1)) + 1))
      with (2 ^ 2 * 2 ^ (count_trailing_ones 54 (bv_unsigned a) + 1)) by lia.
    rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Local Lemma pmp_match_sail_roundtrip result :
  pmp_match_to_sail (sail_match_to_pmp result) = result.
Proof. now destruct result. Qed.

(** Per-entry matching for any byte count represented exactly by the
    generated 64-bit width argument. The TOR/NA4/NAPOT arithmetic is
    independent of the access kind and privilege. *)
Theorem pmp_match_entry_from_table st s pa bytes i :
  R_sv39_pmp_table st s ->
  (forall j, pmpcfg_mode (pmp_cfg st j) = PmpNAPOT ->
    sv39_pmp_napot_bounds_agree (pmp_addr st j)) ->
  @uint 64 (Sail.to_bits 64 bytes) = bytes ->
  Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 bytes)
    (sail_pmpcfg s (sv39_pmp_index i)) (sail_pmpaddr s (sv39_pmp_index i))
    (sv39_sail_prev_pmpaddr s (sv39_pmp_index i)) =
  ST.returnM (pmp_match_to_sail
    (pmp_match_range (pmp_entry_range st i) (bv_unsigned pa) bytes)).
Proof.
  intros Htable Hnapot Hwidth.
  rewrite (sv39_pmp_table_cfg _ _ Htable i), (sv39_pmp_table_addr _ _ Htable i).
  rewrite (pmp_prev_addr_agrees st s i Htable).
  unfold Sail.pmpMatchAddr. cbn zeta.
  rewrite pmp_cfg_mode_agrees.
  unfold pmp_entry_range, sail_pmp_cfg_mode.
  destruct (pmpcfg_mode (pmp_cfg st i)) eqn:Hmode; [reflexivity | | |].
  - cbn beta iota. rewrite !pmpTORBound_zero.
    unfold Sail.zopz0zKzJ_u.
    rewrite Hwidth, !uint_bv_unsigned64.
    unfold pmp_prev_addr.
    destruct (Fin.to_nat i) as [[|m] Hlt].
    all: cbn beta iota; rewrite ?Z.shiftl_mul_pow2 by lia.
    all: try change (bv_unsigned (Sail.zeros' 64)) with 0.
    all: lazymatch goal with
    | |- context [Z.geb ?lo ?hi] =>
      destruct (Z.geb lo hi) eqn:Hguard;
      [ apply Z.geb_le in Hguard
      | rewrite Z.geb_leb in Hguard; apply Z.leb_gt in Hguard ];
      lazymatch goal with
      | |- context [bool_decide ?cond] =>
        let Heq := fresh in
        first [assert (Heq : bool_decide cond = false) by (apply bool_decide_eq_false; lia)
              |assert (Heq : bool_decide cond = true) by (apply bool_decide_eq_true; lia)];
        rewrite Heq
      end
    end.
    all: try reflexivity.
    all: now rewrite pmp_match_range_sail, pmp_match_sail_roundtrip.
  - cbn beta iota.
    change (Z.ltb Sail.sys_pmp_grain 1) with true.
    cbn [ST.Defs.assert_exp' ST.Defs.bind ST.Interface.iMon_bind].
    rewrite Hwidth, !uint_bv_unsigned64, Z.shiftl_mul_pow2 by lia.
    now rewrite pmp_match_range_sail, pmp_match_sail_roundtrip.
  - cbn beta iota zeta.
    rewrite Hwidth, !uint_bv_unsigned64.
    set (a := pmp_addr st i).
    set (k := count_trailing_ones 54 (bv_unsigned a)).
    set (mask := sail_napot_mask a).
    set (raw := bv_unsigned (@and_vec 64 a (@not_vec 64 mask))).
    set (base := Z.land (bv_unsigned a) (Z.lnot (Z.ones k))).
    specialize (Hnapot i Hmode) as [Hbase Hsize].
    change (raw = base) in Hbase.
    change (4 * (bv_unsigned mask + 1) = 2 ^ (k + 3)) in Hsize.
    change (ST.returnM (Sail.pmpRangeMatch (raw * 4)
      ((raw + bv_unsigned mask + 1) * 4) (bv_unsigned pa) bytes) =
      ST.returnM (pmp_match_to_sail (pmp_match_range
        (Some (Z.shiftl base 2, Z.shiftl base 2 + 2 ^ (k + 3))) (bv_unsigned pa) bytes))).
    rewrite Z.shiftl_mul_pow2 by lia.
    change (2 ^ 2) with 4.
    rewrite Hbase, <- Hsize, pmp_match_range_sail, pmp_match_sail_roundtrip.
    now replace ((base + bv_unsigned mask + 1) * 4)
      with (base * 4 + 4 * (bv_unsigned mask + 1)) by ring.
Qed.

Theorem sv39_pmp_matches_from_table st s pa :
  R_sv39_pmp_table st s ->
  (forall i, pmpcfg_mode (pmp_cfg st i) = PmpNAPOT ->
    sv39_pmp_napot_bounds_agree (pmp_addr st i)) ->
  R_sv39_pmp_matches st s pa.
Proof.
  intros Htable Hnapot. constructor; [exact (sv39_pmp_table_cfg _ _ Htable) |].
  intro i. apply pmp_match_entry_from_table; try assumption.
  apply uint_to_bits_width.
Qed.

(** All four address modes under the architectural 54-bit NAPOT register
    bound. The relation on register contents is independent of the request. *)
Corollary sv39_pmp_matches_from_legal_table st s pa :
  R_sv39_pmp_table st s ->
  (forall i, pmpcfg_mode (pmp_cfg st i) = PmpNAPOT -> bv_unsigned (pmp_addr st i) < 2 ^ 54) ->
  R_sv39_pmp_matches st s pa.
Proof.
  intros Htable Hlegal. apply sv39_pmp_matches_from_table; [exact Htable |].
  intros i Hmode. now apply pmp_napot_bounds_legal, Hlegal.
Qed.

Lemma sv39_legalize_pmpaddr_bound (addr : mword 64) :
  bv_unsigned (legalize_pmpaddr addr) < 2 ^ 54.
Proof.
  unfold legalize_pmpaddr. rewrite bv_and_unsigned.
  change (Z.land (bv_unsigned addr) (Z.ones 54) < 2 ^ 54).
  rewrite Z.land_ones by lia.
  apply Z.mod_pos_bound. lia.
Qed.

(** The RocqVM address bound holds at reset and is preserved by the PMP
    CSR update helpers. The configuration update does not write addresses. *)
Definition sv39_pmp_addresses_legal (st : PmpState) : Prop :=
  forall i, bv_unsigned (pmp_addr st i) < 2 ^ 54.

Lemma sv39_pmp_addresses_legal_init : sv39_pmp_addresses_legal init_pmp_state.
Proof. unfold sv39_pmp_addresses_legal. intro i. reflexivity. Qed.

Lemma sv39_pmp_addresses_legal_cfg_write st base v :
  sv39_pmp_addresses_legal st -> sv39_pmp_addresses_legal (write_pmpcfg_8 st base v).
Proof. exact (fun H => H). Qed.

Lemma sv39_pmp_addresses_legal_addr_write st n v :
  sv39_pmp_addresses_legal st -> sv39_pmp_addresses_legal (write_pmpaddr_idx st n v).
Proof.
  intros Hlegal i. unfold write_pmpaddr_idx. destruct (lt_dec n 16) as [Hn |]; [|apply Hlegal].
  destruct (pmpaddr_locked st (Fin.of_nat_lt Hn)); [apply Hlegal |].
  cbn [pmp_addr]. destruct (bool_decide (i = Fin.of_nat_lt Hn)); [apply sv39_legalize_pmpaddr_bound | apply Hlegal].
Qed.
