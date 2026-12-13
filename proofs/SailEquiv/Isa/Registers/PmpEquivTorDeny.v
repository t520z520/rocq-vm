(* ========================================================================= *)
(* Actual Sail pmpCheck deny paths for the one-active-entry TOR profile      *)
(* ========================================================================= *)

(* PmpEquivTorRun proves the successful whole-fit branch of entry 0.  This
   file starts the complementary branches.  The main result runs the actual
   generated [pmpCheck] when entry 0 reports a partial overlap: Sail faults
   immediately with the access fault and never examines the OFF suffix.  A
   second result covers S/U mode with a full match whose permission bits are
   false.

   The pure range layer is checked first, for both overlap endpoints and in
   both no-match directions.  For an actual TOR entry at index 0 the lower
   bound is zero, so an unsigned access can only cross the upper endpoint;
   the lower-endpoint pure lemma is retained for the general TOR case.

   Source check: no discrepancy was found in this region.  The handwritten
   [pmp_match_range] and Sail [pmpRangeMatch] are already identified by
   [PmpEquivTor.pmp_match_range_sail], and both use the same strict no-match
   boundaries [end <= lo] and [hi <= addr]. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable numbers bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord Instances ConcurrencyInterfaceBuiltinsV2.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import PMP.
From RocqVMProofs.SailEquiv Require Import SailRun SailEarlyReturn RamReadAdapter
  PmpEquiv PmpEquivTor PmpEquivTorRun.
Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Open Scope Z_scope.

(* ========================================================================= *)
(* Pure range matching: both overlap directions and no-match separation      *)
(* ========================================================================= *)

Lemma sail_pmpRangeMatch_partial_low lo hi addr len :
  addr < lo ->
  lo < addr + len ->
  addr + len <= hi ->
  Sail.pmpRangeMatch lo hi addr len = ST.PMP_PartialMatch.
Proof.
  intros Hbelow Hcross Hfit.
  unfold Sail.pmpRangeMatch.
  assert (H1 : Z.leb (addr + len) lo = false) by (apply Z.leb_gt; lia).
  assert (H2 : Z.leb hi addr = false) by (apply Z.leb_gt; lia).
  assert (H3 : Z.leb lo addr = false) by (apply Z.leb_gt; lia).
  rewrite H1, H2, H3. reflexivity.
Qed.

Lemma sail_pmpRangeMatch_partial_high lo hi addr len :
  lo <= addr ->
  addr < hi ->
  hi < addr + len ->
  Sail.pmpRangeMatch lo hi addr len = ST.PMP_PartialMatch.
Proof.
  intros Hinside Habove Hcross.
  unfold Sail.pmpRangeMatch.
  assert (H1 : Z.leb (addr + len) lo = false) by (apply Z.leb_gt; lia).
  assert (H2 : Z.leb hi addr = false) by (apply Z.leb_gt; lia).
  assert (H3 : Z.leb lo addr = true) by (apply Z.leb_le; lia).
  assert (H4 : Z.leb (addr + len) hi = false) by (apply Z.leb_gt; lia).
  rewrite H1, H2, H3, H4. reflexivity.
Qed.

Lemma sail_pmpRangeMatch_partial_straddle lo hi addr len :
  lo < hi ->
  addr < lo ->
  hi < addr + len ->
  Sail.pmpRangeMatch lo hi addr len = ST.PMP_PartialMatch.
Proof.
  intros Hnonempty Hbelow Habove.
  unfold Sail.pmpRangeMatch.
  assert (H1 : Z.leb (addr + len) lo = false) by (apply Z.leb_gt; lia).
  assert (H2 : Z.leb hi addr = false) by (apply Z.leb_gt; lia).
  assert (H3 : Z.leb lo addr = false) by (apply Z.leb_gt; lia).
  rewrite H1, H2, H3. reflexivity.
Qed.

Lemma sail_pmpRangeMatch_no_match_low lo hi addr len :
  addr + len <= lo ->
  Sail.pmpRangeMatch lo hi addr len = ST.PMP_NoMatch.
Proof.
  intro Hbelow. unfold Sail.pmpRangeMatch.
  assert (H1 : Z.leb (addr + len) lo = true) by (apply Z.leb_le; exact Hbelow).
  rewrite H1. reflexivity.
Qed.

Lemma sail_pmpRangeMatch_no_match_high lo hi addr len :
  hi <= addr ->
  Sail.pmpRangeMatch lo hi addr len = ST.PMP_NoMatch.
Proof.
  intro Habove. unfold Sail.pmpRangeMatch.
  destruct (Z.leb (addr + len) lo) eqn:E1; cbn.
  - reflexivity.
  - assert (H2 : Z.leb hi addr = true) by (apply Z.leb_le; exact Habove).
    rewrite H2. reflexivity.
Qed.

(* The two no-match directions are separate from the overlap lemmas above:
   an access ending at or before [lo], or starting at or after [hi], never
   reaches [PMP_PartialMatch]. *)

Lemma sail_pmpRangeMatch_partial_not_no_match lo hi addr len :
  Sail.pmpRangeMatch lo hi addr len = ST.PMP_PartialMatch ->
  Sail.pmpRangeMatch lo hi addr len <> ST.PMP_NoMatch.
Proof.
  intros H. rewrite H. discriminate.
Qed.

(* The concrete Sail TOR match at entry 0 reduces to the pure range test once
   the entry is active and non-empty.  The upper-endpoint overlap is the
   reachable partial case for a [0, 4 * pmpaddr0) range. *)
Lemma pmpMatchAddr_tor0_partial_high pa w cfg addr0
    (Hcfg : Sail._get_Pmpcfg_ent_A cfg = Z_to_bv 2 1)
    (Hpos : 0 < @Operators_mwords.uint 64 addr0)
    (Hbelow : @Operators_mwords.uint 64 pa <
      4 * @Operators_mwords.uint 64 addr0)
    (Hcross : 4 * @Operators_mwords.uint 64 addr0 <
      @Operators_mwords.uint 64 pa + width_bytes_Z w) :
  Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
    cfg addr0 (Sail.zeros' 64) = ST.returnM ST.PMP_PartialMatch.
Proof.
  unfold Sail.pmpMatchAddr. cbn zeta.
  rewrite Hcfg.
  change (Sail.pmpAddrMatchType_encdec_backwards (Z_to_bv 2 1)) with ST.TOR.
  cbn beta iota.
  rewrite !pmpTORBound_zero.
  assert (Hzero : Sail.zopz0zKzJ_u (Sail.zeros' 64) addr0 = false).
  { unfold Sail.zopz0zKzJ_u. rewrite uint_zeros64.
    destruct (Z.geb 0 (@Operators_mwords.uint 64 addr0)) eqn:E;
      [|reflexivity].
    apply Z.geb_le in E. lia. }
  rewrite Hzero, uint_zeros64.
  cbn beta iota.
  replace (@Operators_mwords.uint 64 addr0 * 4) with
    (4 * @Operators_mwords.uint 64 addr0) by lia.
  rewrite uint_to_bits_width.
  change (0 * 4) with 0.
  rewrite (sail_pmpRangeMatch_partial_high 0
    (4 * @Operators_mwords.uint 64 addr0) (@Operators_mwords.uint 64 pa)
    (width_bytes_Z w));
    [reflexivity|apply (proj1 (uint_range pa ltac:(lia)))|exact Hbelow|
     exact Hcross].
Qed.

(* ========================================================================= *)
(* Running the generated loop after entry 0 early-returns                    *)
(* ========================================================================= *)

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

Lemma pmp_tor0_after_addr_partial pa w (access : AccessType) priv cfg w2
    (Hmatch :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
        cfg w2 (Sail.zeros' 64) = ST.returnM ST.PMP_PartialMatch) :
  pmp_tor0_after_addr (ST.Physaddr pa) (width_bytes_Z w)
    (pmp_sail_access access) (pmp_sail_priv priv) cfg w2 =
  ST.Defs.early_return (Some (pmp_sail_fault access)).
Proof.
  unfold pmp_tor0_after_addr.
  rewrite Hmatch, mr_lift_return, mr_bind_return.
  cbn beta iota.
  rewrite sail_access_fault_pmp, mr_lift_return, mr_bind_return.
  reflexivity.
Qed.

(* Once the entry-0 body produces an early return [Some r], the generated
   catch and the remaining OFF iterations are not run. *)
Lemma pmp_tor0_loop_early_runs base size s ram pa w (access : AccessType) priv
    (d : ST.Defs.monadR (option ST.ExceptionType) ST.exception
      (option ST.ExceptionType)) (r : ST.ExceptionType)
    (Hafter :
      pmp_tor0_after_addr (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access access) (pmp_sail_priv priv)
        (sail_pmpcfg s 0) (sail_pmpaddr s 0) =
      ST.Defs.early_return (Some r)) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (ST.Defs.bind0
          (ST.Defs.foreach_ZM_up' 0 15 1 16 tt
            (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
              (pmp_sail_access access) (pmp_sail_priv priv)))
          d))
      (s, ram) (Some r) (s, ram) tr.
Proof.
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
        (s, ram) (Some r) (s, ram) tr).
  { destruct (pmpReadAddrReg0_runs base size s ram) as [tread Hread].
    eexists.
    eapply run_lift_then_catch_left;
      [intros; reflexivity | econstructor; [reflexivity | constructor] |].
    cbn beta iota.
    unfold pmp_tor0_after_cfg. cbn beta iota.
    eapply run_lift_then_catch_left;
      [intros; reflexivity | exact Hread |].
    cbn beta iota.
    unfold sail_pmpcfg in Hafter.
    rewrite Hafter.
    rewrite catch_bind_early_return.
    cbn [ST.Defs.returnm]. apply SailRunRet.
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

Lemma pmp_tor0_loop_partial_runs base size s ram pa w (access : AccessType) priv
    (d : ST.Defs.monadR (option ST.ExceptionType) ST.exception
      (option ST.ExceptionType))
    (Hmatch :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
        (sail_pmpcfg s 0) (sail_pmpaddr s 0) (Sail.zeros' 64) =
      ST.returnM ST.PMP_PartialMatch) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (ST.Defs.bind0
          (ST.Defs.foreach_ZM_up' 0 15 1 16 tt
            (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
              (pmp_sail_access access) (pmp_sail_priv priv)))
          d))
      (s, ram) (Some (pmp_sail_fault access)) (s, ram) tr.
Proof.
  eapply (pmp_tor0_loop_early_runs base size s ram pa w access priv d
    (pmp_sail_fault access)).
  apply pmp_tor0_after_addr_partial. exact Hmatch.
Qed.

Theorem sail_pmpCheck_tor0_partial_runs (st : PmpState) base size
    (s : ST.regstate) (ram : RamState) (pa : paddr) (w : AccessWidth)
    (priv : PrivilegeMode) (acc : AccessType) (H : R_pmp_tor0 st s)
    (Hpartial :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
        (sail_pmpcfg s 0) (sail_pmpaddr s 0) (Sail.zeros' 64) =
      ST.returnM ST.PMP_PartialMatch) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access acc) (pmp_sail_priv priv))
      (s, ram) (Some (pmp_sail_fault acc)) (s, ram) tr.
Proof.
  unfold Sail.pmpCheck.
  change Sail.sys_pmp_count with 16.
  change (Z.eqb 16 0) with false.
  cbn beta iota.
  change (16 - 1) with 15.
  unfold ST.Defs.foreach_ZM_up.
  change (S (Z.abs_nat (0 - 15))) with 16%nat.
  eapply (pmp_tor0_loop_partial_runs base size s ram pa w acc priv
    (if Instances.generic_eq (pmp_sail_priv priv) ST.Machine
     then ST.Defs.returnR (option ST.ExceptionType) None
     else ST.Defs.bind
       (ST.Defs.liftR (Sail.accessFaultFromAccessType (pmp_sail_access acc)))
       (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e)))).
  exact Hpartial.
Qed.

(* Concrete upper-endpoint overlap of entry 0.  The hypotheses imply the
   entry is non-empty, so the Sail TOR guard reduces to the range test. *)
Corollary sail_pmpCheck_tor0_partial_high_runs (st : PmpState) base size
    (s : ST.regstate) (ram : RamState) (pa : paddr) (w : AccessWidth)
    (priv : PrivilegeMode) (acc : AccessType) (H : R_pmp_tor0 st s)
    (Hbelow : @Operators_mwords.uint 64 pa <
      4 * @Operators_mwords.uint 64 (sail_pmpaddr s 0))
    (Hcross : 4 * @Operators_mwords.uint 64 (sail_pmpaddr s 0) <
      @Operators_mwords.uint 64 pa + width_bytes_Z w) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access acc) (pmp_sail_priv priv))
      (s, ram) (Some (pmp_sail_fault acc)) (s, ram) tr.
Proof.
  apply (sail_pmpCheck_tor0_partial_runs st base size s ram pa w priv acc H).
  unfold sail_pmpaddr in *.
  apply (pmpMatchAddr_tor0_partial_high pa w (sail_pmpcfg s 0)
    (Values.vec_access_dec
      (ST.register_lookup (ST.R_vector_64_bitvector_64 ST.pmpaddr_n) s) 0)).
  - exact (r_sail_mode0 st s H).
  - pose proof (proj1 (uint_range
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_64 ST.pmpaddr_n) s) 0)
      ltac:(lia))) as Hpos.
    pose proof (proj1 (uint_range (pa : mword 64) ltac:(lia))) as Hpa.
    lia.
  - exact Hbelow.
  - exact Hcross.
Qed.

(* ========================================================================= *)
(* S/U deny on a full match with false permission bits                       *)
(* ========================================================================= *)

Lemma pmp_tor0_after_addr_full_deny pa w (access : AccessType) priv cfg w2
    (Hmatch :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
        cfg w2 (Sail.zeros' 64) = ST.returnM ST.PMP_Match)
    (Hperm : pmp_perm_ok cfg access = false)
    (Hpriv : Instances.generic_eq (pmp_sail_priv priv) ST.Machine = false) :
  pmp_tor0_after_addr (ST.Physaddr pa) (width_bytes_Z w)
    (pmp_sail_access access) (pmp_sail_priv priv) cfg w2 =
  ST.Defs.early_return (Some (pmp_sail_fault access)).
Proof.
  unfold pmp_tor0_after_addr.
  rewrite Hmatch, mr_lift_return, mr_bind_return.
  cbn beta iota.
  rewrite sail_perm_eq, Hperm, mr_lift_return.
  unfold ST.Defs.or_boolM.
  rewrite mr_bind_return.
  cbn beta iota.
  rewrite Hpriv.
  cbn beta iota.
  rewrite mr_bind_return.
  cbn beta iota.
  rewrite sail_access_fault_pmp, mr_lift_return, mr_bind_return.
  reflexivity.
Qed.

Lemma pmp_tor0_loop_full_deny_runs base size s ram pa w (access : AccessType)
    priv
    (d : ST.Defs.monadR (option ST.ExceptionType) ST.exception
      (option ST.ExceptionType))
    (Hmatch :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
        (sail_pmpcfg s 0) (sail_pmpaddr s 0) (Sail.zeros' 64) =
      ST.returnM ST.PMP_Match)
    (Hperm : pmp_perm_ok (sail_pmpcfg s 0) access = false)
    (Hpriv : Instances.generic_eq (pmp_sail_priv priv) ST.Machine = false) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (ST.Defs.bind0
          (ST.Defs.foreach_ZM_up' 0 15 1 16 tt
            (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
              (pmp_sail_access access) (pmp_sail_priv priv)))
          d))
      (s, ram) (Some (pmp_sail_fault access)) (s, ram) tr.
Proof.
  eapply (pmp_tor0_loop_early_runs base size s ram pa w access priv d
    (pmp_sail_fault access)).
  apply pmp_tor0_after_addr_full_deny; [exact Hmatch | exact Hperm | exact Hpriv].
Qed.

Theorem sail_pmpCheck_tor0_full_deny_runs (st : PmpState) base size
    (s : ST.regstate) (ram : RamState) (pa : paddr) (w : AccessWidth)
    (priv : PrivilegeMode) (acc : AccessType) (H : R_pmp_tor0 st s)
    (Hfull :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
        (sail_pmpcfg s 0) (sail_pmpaddr s 0) (Sail.zeros' 64) =
      ST.returnM ST.PMP_Match)
    (Hperm : pmp_perm_ok (sail_pmpcfg s 0) acc = false)
    (Hpriv : Instances.generic_eq (pmp_sail_priv priv) ST.Machine = false) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access acc) (pmp_sail_priv priv))
      (s, ram) (Some (pmp_sail_fault acc)) (s, ram) tr.
Proof.
  unfold Sail.pmpCheck.
  change Sail.sys_pmp_count with 16.
  change (Z.eqb 16 0) with false.
  cbn beta iota.
  change (16 - 1) with 15.
  unfold ST.Defs.foreach_ZM_up.
  change (S (Z.abs_nat (0 - 15))) with 16%nat.
  eapply (pmp_tor0_loop_full_deny_runs base size s ram pa w acc priv
    (if Instances.generic_eq (pmp_sail_priv priv) ST.Machine
     then ST.Defs.returnR (option ST.ExceptionType) None
     else ST.Defs.bind
       (ST.Defs.liftR (Sail.accessFaultFromAccessType (pmp_sail_access acc)))
       (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e))));
    [exact Hfull | exact Hperm | exact Hpriv].
Qed.

Corollary sail_pmpCheck_tor0_su_perm_deny_runs (st : PmpState) base size
    (s : ST.regstate) (ram : RamState) (pa : paddr) (w : AccessWidth)
    (priv : PrivilegeMode) (acc : AccessType) (H : R_pmp_tor0 st s)
    (Hsu : priv = PrivS \/ priv = PrivU)
    (Hfull :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
        (sail_pmpcfg s 0) (sail_pmpaddr s 0) (Sail.zeros' 64) =
      ST.returnM ST.PMP_Match)
    (Hperm : pmp_perm_ok (sail_pmpcfg s 0) acc = false) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access acc) (pmp_sail_priv priv))
      (s, ram) (Some (pmp_sail_fault acc)) (s, ram) tr.
Proof.
  destruct Hsu as [-> | ->].
  - apply (sail_pmpCheck_tor0_full_deny_runs st base size s ram pa w
      PrivS acc H Hfull Hperm). cbn. reflexivity.
  - apply (sail_pmpCheck_tor0_full_deny_runs st base size s ram pa w
      PrivU acc H Hfull Hperm). cbn. reflexivity.
Qed.
