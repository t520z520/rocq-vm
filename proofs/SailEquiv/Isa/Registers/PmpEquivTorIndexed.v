(* ========================================================================= *)
(* Indexed TOR result: entry 1 behind an OFF entry 0                         *)
(* ========================================================================= *)

(* The zero-index TOR development always passes [zeros] as the predecessor
   address.  With entry 0 OFF and entry 1 active TOR, the generated loop still
   reads [pmpaddr0] for entry 1; that value becomes the lower TOR bound.  This
   file bridges that indexed range to the handwritten decision and constructs
   an actual complete [pmpCheck] run for a permitted whole-fit access through
   entry 1.  Entry 0 must first report a no-match, then entry 1 has priority
   over the OFF suffix. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable numbers bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord Instances ConcurrencyInterfaceBuiltinsV2.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import PMP.
From RocqVMProofs.SailEquiv Require Import SailRun SailEarlyReturn RamReadAdapter
  PmpEquiv PmpEquivTor PmpEquivTorRun PmpEquivTorDeny PmpEquivTorComplete.
Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Open Scope Z_scope.

Definition pmp1 : Fin.t 16 := Fin.of_nat_lt (p := 1) (n := 16) ltac:(lia).

Record R_pmp_tor1 (st : PmpState) (s : ST.regstate) : Prop := {
  r1_cfg0_off : pmpcfg_mode (pmp_cfg st pmp0) = PmpOFF;
  r1_sail_off0 : Sail._get_Pmpcfg_ent_A (sail_pmpcfg s 0) = Z_to_bv 2 0;
  r1_cfg1 : pmp_cfg st pmp1 = sail_pmpcfg s 1;
  r1_addr0 : pmp_addr st pmp0 = sail_pmpaddr s 0;
  r1_addr1 : pmp_addr st pmp1 = sail_pmpaddr s 1;
  r1_mode1 : pmpcfg_mode (pmp_cfg st pmp1) = PmpTOR;
  r1_unlocked1 : pmpcfg_L (pmp_cfg st pmp1) = false;
  r1_pred_nonzero : 0 < @Operators_mwords.uint 64 (sail_pmpaddr s 0);
  r1_nonempty1 : @Operators_mwords.uint 64 (sail_pmpaddr s 0) <
    @Operators_mwords.uint 64 (sail_pmpaddr s 1);
  r1_sail_mode1 : Sail._get_Pmpcfg_ent_A (sail_pmpcfg s 1) = Z_to_bv 2 1;
  r1_sail_unlocked1 : Sail.pmpLocked (sail_pmpcfg s 1) = false;
  r1_rest_off : forall i, i <> pmp0 -> i <> pmp1 ->
    pmpcfg_mode (pmp_cfg st i) = PmpOFF;
  r1_sail_rest_off : forall i, 0 <= i < 16 -> i <> 0 -> i <> 1 ->
    Sail._get_Pmpcfg_ent_A (sail_pmpcfg s i) = Z_to_bv 2 0;
}.

Lemma pmp_entry_range_tor1 st :
  pmpcfg_mode (pmp_cfg st pmp1) = PmpTOR ->
  bv_unsigned (pmp_addr st pmp0) < bv_unsigned (pmp_addr st pmp1) ->
  pmp_entry_range st pmp1 =
    Some (Z.shiftl (bv_unsigned (pmp_addr st pmp0)) 2,
          Z.shiftl (bv_unsigned (pmp_addr st pmp1)) 2).
Proof.
  intros Hmode Hlt.
  unfold pmp_entry_range.
  rewrite Hmode.
  unfold pmp1, pmp0.
  rewrite Fin.to_nat_of_nat.
  cbn.
  assert (Hb : bool_decide
      (Z.shiftl (bv_unsigned (pmp_addr st Fin.F1)) 2 <
       Z.shiftl (bv_unsigned (pmp_addr st (Fin.FS Fin.F1))) 2) = true).
  { apply bool_decide_eq_true.
    unfold pmp0, pmp1 in Hlt. cbn in Hlt.
    rewrite !Z.shiftl_mul_pow2 by lia.
    change (2 ^ 2) with 4.
    lia. }
  rewrite Hb. reflexivity.
Qed.

Lemma pmp_entry_range_tor0_off st s (H : R_pmp_tor1 st s) :
  pmp_entry_range st pmp0 = None.
Proof.
  apply pmp_entry_range_off. apply (r1_cfg0_off st s H).
Qed.

(* ========================================================================= *)
(* Generated indexed matching and early branches                             *)
(* ========================================================================= *)

Definition pmp_indexed_after_addr (pa : ST.physaddr) width0
    (access : ST.MemoryAccessType ST.mem_payload) (priv : ST.Privilege)
    (cfg : mword 8) (w2 prev : mword 64) :
    ST.Defs.monadR (option ST.ExceptionType) ST.exception unit :=
  ST.Defs.bind
    (ST.Defs.liftR
      (Sail.pmpMatchAddr pa (Sail.to_bits 64 width0) cfg w2 prev))
    (fun w__3 =>
      match w__3 with
      | ST.PMP_NoMatch => ST.Defs.returnR (option ST.ExceptionType) tt
      | ST.PMP_PartialMatch =>
          ST.Defs.bind
            (ST.Defs.liftR (Sail.accessFaultFromAccessType access))
            (fun w__4 => ST.Defs.early_return (Some w__4))
      | ST.PMP_Match =>
          ST.Defs.bind
            (ST.Defs.or_boolM
              (ST.Defs.liftR (Sail.pmpCheckRWX cfg access))
              (ST.Defs.returnR (option ST.ExceptionType)
                (Instances.generic_eq priv ST.Machine &&
                 ST.not (Sail.pmpLocked cfg))))
            (fun w__6 =>
              ST.Defs.bind
                (if w__6
                 then ST.Defs.returnR (option ST.ExceptionType) None
                 else ST.Defs.bind
                   (ST.Defs.liftR (Sail.accessFaultFromAccessType access))
                   (fun w__7 =>
                     ST.Defs.returnR (option ST.ExceptionType) (Some w__7)))
                (fun w__8 => ST.Defs.early_return w__8))
      end).

Lemma pmp_indexed_after_addr_full_success pa w (access : AccessType)
    priv cfg w2 prev
    (Hmatch :
      Sail.pmpMatchAddr pa (Sail.to_bits 64 (width_bytes_Z w)) cfg w2 prev =
      ST.returnM ST.PMP_Match)
    (Hperm : pmp_perm_ok cfg access = true) :
  pmp_indexed_after_addr pa (width_bytes_Z w) (pmp_sail_access access)
      (pmp_sail_priv priv) cfg w2 prev =
  ST.Defs.early_return None.
Proof.
  unfold pmp_indexed_after_addr.
  rewrite Hmatch, mr_lift_return, mr_bind_return.
  cbn beta iota.
  rewrite sail_perm_eq, Hperm, mr_lift_return.
  unfold ST.Defs.or_boolM.
  rewrite mr_bind_return.
  cbn beta iota.
  rewrite mr_bind_returnm.
  cbn beta iota.
  rewrite mr_bind_return.
  cbn beta iota.
  reflexivity.
Qed.

Local Lemma pmpReadAddrReg_runs base size s ram i :
  exists v tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpReadAddrReg i) (s, ram) v (s, ram) tr.
Proof.
  unfold Sail.pmpReadAddrReg.
  eexists. eexists.
  econstructor; [reflexivity |].
  econstructor; [reflexivity |].
  constructor.
Qed.

Local Lemma pmpReadAddrReg_fixed_runs base size s ram i :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpReadAddrReg i) (s, ram) (sail_pmpaddr s i) (s, ram) tr.
Proof.
  unfold sail_pmpaddr, Sail.pmpReadAddrReg.
  cbn.
  eexists.
  econstructor; [reflexivity |].
  econstructor; [reflexivity |].
  constructor.
Qed.

Local Lemma pmpMatchAddr_off pa width0 cfg pmpaddr prev_pmpaddr :
  Sail._get_Pmpcfg_ent_A cfg = Z_to_bv 2 0 ->
  Sail.pmpMatchAddr pa width0 cfg pmpaddr prev_pmpaddr =
  ST.returnM ST.PMP_NoMatch.
Proof.
  intro Hoff. destruct pa as [pa]. unfold Sail.pmpMatchAddr. cbn zeta.
  rewrite Hoff. reflexivity. 
Qed.

Lemma pmpMatchAddr_tor_eq_general pa w cfg addr0 addr1
    (Hcfg : Sail._get_Pmpcfg_ent_A cfg = Z_to_bv 2 1)
    (Hlt : @Operators_mwords.uint 64 addr0 <
      @Operators_mwords.uint 64 addr1) :
  Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
    cfg addr1 addr0 =
  ST.returnM (Sail.pmpRangeMatch
    (4 * @Operators_mwords.uint 64 addr0)
    (4 * @Operators_mwords.uint 64 addr1)
    (@Operators_mwords.uint 64 pa) (width_bytes_Z w)).
Proof.
  unfold Sail.pmpMatchAddr. cbn zeta.
  rewrite Hcfg.
  change (Sail.pmpAddrMatchType_encdec_backwards (Z_to_bv 2 1)) with ST.TOR.
  cbn beta iota.
  rewrite !pmpTORBound_zero.
  assert (Hguard : Sail.zopz0zKzJ_u addr0 addr1 = false).
  { unfold Sail.zopz0zKzJ_u.
    destruct (Z.geb (@Operators_mwords.uint 64 addr0)
      (@Operators_mwords.uint 64 addr1)) eqn:E; [|reflexivity].
    apply Z.geb_le in E. lia. }
  rewrite Hguard.
  cbn beta iota.
  replace (@Operators_mwords.uint 64 addr0 * 4) with
    (4 * @Operators_mwords.uint 64 addr0) by lia.
  replace (@Operators_mwords.uint 64 addr1 * 4) with
    (4 * @Operators_mwords.uint 64 addr1) by lia.
  rewrite uint_to_bits_width.
  reflexivity.
Qed.

Local Lemma sail_run_inv {S R} (handle : effect_handler_on S) (m : ST.M R)
    s r s' tr :
  sail_run handle m s r s' tr ->
  match m with
  | SI.Ret x => r = x /\ s' = s /\ tr = nil
  | SI.Next oc k => exists v s1 tr0,
      tr = SI.IEvent oc v :: tr0 /\ handle _ oc s = Some (v, s1) /\
      sail_run handle (k v) s1 r s' tr0
  end.
Proof.
  destruct 1; [repeat split; reflexivity |
    exists v, s1, tr; repeat split; assumption].
Qed.

Local Lemma sail_run_catch_bind_assoc {S A B R} (handle : effect_handler_on S)
    (m : ST.MR R A) (f : A -> ST.MR R B) (g : B -> ST.MR R R)
    s r s' tr :
  sail_run handle
    (ST.Defs.catch_early_return
      (ST.Defs.bind m (fun x => ST.Defs.bind (f x) g))) s r s' tr ->
  sail_run handle
    (ST.Defs.catch_early_return
      (ST.Defs.bind (ST.Defs.bind m f) g)) s r s' tr.
Proof.
  revert s r s' tr.
  induction m as [x|T oc k IH]; intros s r s' tr Hrun.
  - exact Hrun.
  - destruct oc.
    all: try (match goal with e : (_ + _)%type |- _ => destruct e as [r0|e0]; exact Hrun end).
    all: cbn [ST.Defs.catch_early_return ST.Defs.try_catch ST.Defs.bind
      ST.Interface.iMon_bind] in Hrun |- *.
    all: apply sail_run_inv in Hrun as (v & s1 & tr0 & -> & Hh & Hnext).
    all: econstructor; [exact Hh | apply IH; exact Hnext].
Qed.

Lemma pmp_loop_from1_early_opt_runs base size s ram pa w
    (access : AccessType) priv
    (d : ST.Defs.monadR (option ST.ExceptionType) ST.exception
      (option ST.ExceptionType)) (r : option ST.ExceptionType)
    (Hcont :
      pmp_indexed_after_addr (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access access) (pmp_sail_priv priv)
        (sail_pmpcfg s 1) (sail_pmpaddr s 1) (sail_pmpaddr s 0) =
      ST.Defs.early_return r) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (ST.Defs.bind0
          (ST.Defs.foreach_ZM_up' 1 15 1 15 tt
            (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
              (pmp_sail_access access) (pmp_sail_priv priv)))
          d))
      (s, ram) r (s, ram) tr.
Proof.
  cbn [ST.Defs.foreach_ZM_up'].
  unfold ST.Defs.bind0 in *.
  unfold pmp_loop_body.
  cbn beta iota.
  destruct (pmpReadAddrReg_fixed_runs base size s ram 0)
    as [tprev Hprev].
  destruct (pmpReadAddrReg_fixed_runs base size s ram 1)
    as [tcur Hcur].
  eexists.
  apply sail_run_catch_bind_assoc.
  apply sail_run_catch_bind_assoc.
  eapply run_lift_then_catch;
    [intros; reflexivity | exact Hprev |].
  cbn beta iota.
  apply sail_run_catch_bind_assoc.
  eapply run_lift_then_catch;
    [intros; reflexivity |
     econstructor; [reflexivity | constructor] |].
  cbn beta iota.
  apply sail_run_catch_bind_assoc.
  eapply run_lift_then_catch;
    [intros; reflexivity | exact Hcur |].
  cbn beta iota.
  unfold sail_pmpcfg, pmp_indexed_after_addr in Hcont.
  rewrite Hcont.
  rewrite catch_bind_early_return.
  cbn [ST.Defs.returnm]. apply SailRunRet.
Qed.

Lemma pmp_loop_from0_no_match_then_runs base size s ram pa w
    (access : AccessType) priv
    (d : ST.Defs.monadR (option ST.ExceptionType) ST.exception
      (option ST.ExceptionType)) (r : option ST.ExceptionType)
    (Hmatch0 :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
        (sail_pmpcfg s 0) (sail_pmpaddr s 0) (Sail.zeros' 64) =
      ST.returnM ST.PMP_NoMatch)
    (Hrest :
      exists tr,
        sail_run (registers_and_ram_reads base size)
          (ST.Defs.catch_early_return
            (ST.Defs.bind0
              (ST.Defs.foreach_ZM_up' 1 15 1 15 tt
                (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
                  (pmp_sail_access access) (pmp_sail_priv priv)))
              d))
          (s, ram) r (s, ram) tr) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (ST.Defs.bind0
          (ST.Defs.foreach_ZM_up' 0 15 1 16 tt
            (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
              (pmp_sail_access access) (pmp_sail_priv priv)))
          d))
      (s, ram) r (s, ram) tr.
Proof.
  destruct Hrest as [trest Hrest].
  assert (Hbody :
    exists tr,
      sail_run (registers_and_ram_reads base size)
        (ST.Defs.catch_early_return
          (ST.Defs.bind
            (pmp_tor0_body0 (ST.Physaddr pa) (width_bytes_Z w)
              (pmp_sail_access access) (pmp_sail_priv priv))
            (fun _ =>
              ST.Defs.bind
                (ST.Defs.foreach_ZM_up' 1 15 1 15 tt
                  (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
                    (pmp_sail_access access) (pmp_sail_priv priv)))
                (fun _ => d))))
        (s, ram) r (s, ram) tr).
  { destruct (pmpReadAddrReg0_runs base size s ram) as [tread Hread].
    eexists.
    eapply run_lift_then_catch_left;
      [intros; reflexivity | econstructor; [reflexivity | constructor] |].
    cbn beta iota.
    unfold pmp_tor0_after_cfg. cbn beta iota.
    eapply run_lift_then_catch_left;
      [intros; reflexivity | exact Hread |].
    cbn beta iota.
    unfold sail_pmpcfg in Hmatch0.
    rewrite (pmp_tor0_after_addr_no_match pa w access priv
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) 0)
      (sail_pmpaddr s 0) Hmatch0).
    rewrite mr_bind_return.
    exact Hrest.
  }
  destruct Hbody as [tr Hbody].
  eexists.
  change (ST.Defs.foreach_ZM_up' 0 15 1 16 tt
    (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
      (pmp_sail_access access) (pmp_sail_priv priv)))
    with (ST.Defs.foreach_ZM_up' 0 15 1 (S 15) tt
      (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access access) (pmp_sail_priv priv))).
  rewrite (ST.Defs.unroll_foreach_ZM_up' (option ST.ExceptionType + ST.exception)%type unit 0 15 1 15 tt
    (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
      (pmp_sail_access access) (pmp_sail_priv priv))
    ltac:(lia)).
  cbn [ST.Defs.bind0].
  rewrite <- (pmp_tor0_body0_is_loop_body pa w access priv).
  eapply (sail_run_catch_bind_assoc
    (registers_and_ram_reads base size)
    (pmp_tor0_body0 (ST.Physaddr pa) (width_bytes_Z w)
      (pmp_sail_access access) (pmp_sail_priv priv))
    (fun _ => ST.Defs.foreach_ZM_up' 1 15 1 15 tt
      (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access access) (pmp_sail_priv priv)))
    (fun _ => d)).
  exact Hbody.
Qed.

(* ========================================================================= *)
(* Complete generated run for a permitted whole-fit access through entry 1   *)
(* ========================================================================= *)

Theorem sail_pmpCheck_tor1_full_runs (st : PmpState) base size
    (s : ST.regstate) (ram : RamState) (pa : paddr) (w : AccessWidth)
    (priv : PrivilegeMode) (acc : AccessType) (H : R_pmp_tor1 st s)
    (Hperm : pmp_perm_ok (sail_pmpcfg s 1) acc = true)
    (Hlow : 4 * @Operators_mwords.uint 64 (sail_pmpaddr s 0) <=
      @Operators_mwords.uint 64 pa)
    (Hhigh : @Operators_mwords.uint 64 pa + width_bytes_Z w <=
      4 * @Operators_mwords.uint 64 (sail_pmpaddr s 1))
    (Hnowrap :
      @Operators_mwords.uint 64 pa + width_bytes_Z w < 2 ^ 64) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access acc) (pmp_sail_priv priv))
      (s, ram) None (s, ram) tr.
Proof.
  assert (Hmatch1 :
    Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
      (sail_pmpcfg s 1) (sail_pmpaddr s 1) (sail_pmpaddr s 0) =
    ST.returnM ST.PMP_Match).
  { rewrite (pmpMatchAddr_tor_eq_general pa w (sail_pmpcfg s 1)
      (sail_pmpaddr s 0) (sail_pmpaddr s 1)
      (r1_sail_mode1 st s H) (r1_nonempty1 st s H)).
    rewrite (sail_pmpRangeMatch_full
      (4 * @Operators_mwords.uint 64 (sail_pmpaddr s 0))
      (4 * @Operators_mwords.uint 64 (sail_pmpaddr s 1))
      (@Operators_mwords.uint 64 pa) (width_bytes_Z w)
      Hlow (width_bytes_Z_pos w) Hhigh).
    reflexivity. }
  assert (Hcont :
    pmp_indexed_after_addr (ST.Physaddr pa) (width_bytes_Z w)
      (pmp_sail_access acc) (pmp_sail_priv priv)
      (sail_pmpcfg s 1) (sail_pmpaddr s 1) (sail_pmpaddr s 0) =
    ST.Defs.early_return None).
  { apply pmp_indexed_after_addr_full_success;
      [exact Hmatch1 | exact Hperm]. }
  assert (Hmatch0 :
    Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
      (sail_pmpcfg s 0) (sail_pmpaddr s 0) (Sail.zeros' 64) =
    ST.returnM ST.PMP_NoMatch).
  { apply pmpMatchAddr_off. exact (r1_sail_off0 st s H). }
  destruct (pmp_default_runs base size s ram priv acc) as [td Hd].
  destruct (pmp_loop_from1_early_opt_runs base size s ram pa w acc priv
    (if Instances.generic_eq (pmp_sail_priv priv) ST.Machine
     then ST.Defs.returnR (option ST.ExceptionType) None
     else ST.Defs.bind
       (ST.Defs.liftR (Sail.accessFaultFromAccessType (pmp_sail_access acc)))
       (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e)))
    None Hcont) as [tr1 Hrest].
  destruct (pmp_loop_from0_no_match_then_runs base size s ram pa w acc priv
    (if Instances.generic_eq (pmp_sail_priv priv) ST.Machine
     then ST.Defs.returnR (option ST.ExceptionType) None
     else ST.Defs.bind
       (ST.Defs.liftR (Sail.accessFaultFromAccessType (pmp_sail_access acc)))
       (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e)))
    None Hmatch0 (ex_intro _ tr1 Hrest)) as [tr Htr].
  eexists.
  unfold Sail.pmpCheck.
  change Sail.sys_pmp_count with 16.
  change (Z.eqb 16 0) with false.
  cbn beta iota.
  change (16 - 1) with 15.
  unfold ST.Defs.foreach_ZM_up.
  change (S (Z.abs_nat (0 - 15))) with 16%nat.
  exact Htr.
Qed.

(* ========================================================================= *)
(* Pure priority/range bridge for the indexed entry                          *)
(* ========================================================================= *)

Lemma all_pmp_indices_head2 :
  all_pmp_indices = pmp0 :: pmp1 :: tail (tail all_pmp_indices).
Proof. reflexivity. Qed.

Lemma pmp0_not_in_tail2 : ~ In pmp0 (tail (tail all_pmp_indices)).
Proof.
  intro H.
  unfold all_pmp_indices, pmp0, pmp1, tail in H.
  cbn in H.
  repeat (destruct H as [H|H]; [discriminate|]).
  contradiction.
Qed.

Lemma pmp1_not_in_tail2 : ~ In pmp1 (tail (tail all_pmp_indices)).
Proof.
  intro H.
  unfold all_pmp_indices, pmp0, pmp1, tail in H.
  cbn in H.
  repeat (destruct H as [H|H]; [discriminate|]).
  contradiction.
Qed.

Lemma pmp_check_loop_head_tor1 st s priv addr len acc
    (H : R_pmp_tor1 st s) :
  pmp_check_loop st priv addr len acc all_pmp_indices =
  match pmp_match_range (pmp_entry_range st pmp1) addr len with
  | PmpNoMatch =>
      match priv with PrivM => true | PrivS | PrivU => false end
  | PmpPartialMatch => false
  | PmpFullMatch =>
      let cfg := pmp_cfg st pmp1 in
      match priv with
      | PrivM => if pmpcfg_L cfg then pmp_perm_ok cfg acc else true
      | PrivS | PrivU => pmp_perm_ok cfg acc
      end
  end.
Proof.
  rewrite all_pmp_indices_head2.
  cbn [pmp_check_loop].
  rewrite (pmp_entry_range_off st pmp0 (r1_cfg0_off st s H)).
  cbn [pmp_match_range].
  cbn [pmp_check_loop].
  destruct (pmp_match_range (pmp_entry_range st pmp1) addr len).
  - apply pmp_check_loop_all_off.
    intros i Hin.
    apply (r1_rest_off st s H i).
    + intro Heq. apply pmp0_not_in_tail2. now subst i.
    + intro Heq. apply pmp1_not_in_tail2. now subst i.
  - reflexivity.
  - reflexivity.
Qed.

Theorem pmp_check_tor1_sail_unlocked st s priv pa w acc
    (H : R_pmp_tor1 st s) :
  pmp_check st priv pa w acc =
  match sail_match_to_pmp
    (Sail.pmpRangeMatch
      (4 * @Operators_mwords.uint 64 (sail_pmpaddr s 0))
      (4 * @Operators_mwords.uint 64 (sail_pmpaddr s 1))
      (@Operators_mwords.uint 64 pa) (width_bytes_Z w)) with
  | PmpNoMatch =>
      match priv with PrivM => true | PrivS | PrivU => false end
  | PmpPartialMatch => false
  | PmpFullMatch =>
      match priv with
      | PrivM => true
      | PrivS | PrivU => pmp_perm_ok (sail_pmpcfg s 1) acc
      end
  end.
Proof.
  unfold pmp_check.
  rewrite <- (uint_bv_unsigned64 (pa : mword 64)).
  rewrite (pmp_check_loop_head_tor1 st s priv (@Operators_mwords.uint 64 pa)
    (width_bytes_Z w) acc H).
  rewrite (pmp_entry_range_tor1 st (r1_mode1 st s H)).
  2: { rewrite (r1_addr0 st s H), (r1_addr1 st s H).
       rewrite <- (uint_bv_unsigned64 (sail_pmpaddr s 0)).
       rewrite <- (uint_bv_unsigned64 (sail_pmpaddr s 1)).
       exact (r1_nonempty1 st s H). }
  rewrite (r1_addr0 st s H), (r1_addr1 st s H).
  rewrite !shiftl_bv_unsigned2.
  rewrite pmp_match_range_sail.
  destruct (sail_match_to_pmp (Sail.pmpRangeMatch
    (4 * @Operators_mwords.uint 64 (sail_pmpaddr s 0))
    (4 * @Operators_mwords.uint 64 (sail_pmpaddr s 1))
    (@Operators_mwords.uint 64 pa) (width_bytes_Z w)));
    [reflexivity|reflexivity|].
  destruct priv; cbn [pmpcfg_L].
  - rewrite (r1_cfg1 st s H). reflexivity.
  - rewrite (r1_cfg1 st s H). reflexivity.
  - rewrite (r1_unlocked1 st s H). reflexivity.
Qed.





