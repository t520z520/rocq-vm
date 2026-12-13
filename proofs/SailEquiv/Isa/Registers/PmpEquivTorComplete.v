(* ========================================================================= *)
(* Complete generated Sail pmpCheck run for one active TOR entry             *)
(* ========================================================================= *)

(* PmpEquivTorRun covers a permitted whole-fit access, PmpEquivTorDeny covers
   partial overlap and S/U permission failure.  This file fills the remaining
   generated-loop paths: a no-match at entry 0 runs the all-OFF suffix and the
   normal privilege default, while a full match in M mode with an unlocked
   entry bypasses the permission bits and a full match with a false bypass
   condition faults (S/U, or M with a locked entry).  It then combines every
   branch into one actual [pmpCheck] run whose allow/fault result matches the
   handwritten decision.

   Widths are [AccessWidth] values (1, 2, 4, or 8 bytes, verified below), and
   the combined theorem takes an explicit non-wrapping address premise. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable numbers bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord Instances ConcurrencyInterfaceBuiltinsV2.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import PMP.
From RocqVMProofs.SailEquiv Require Import SailRun SailEarlyReturn RamReadAdapter
  PmpEquiv PmpEquivTor PmpEquivTorRun PmpEquivTorDeny.
Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Open Scope Z_scope.

Lemma width_bytes_Z_valid (w : AccessWidth) :
  width_bytes_Z w = 1 \/ width_bytes_Z w = 2 \/
  width_bytes_Z w = 4 \/ width_bytes_Z w = 8.
Proof.
  destruct w; cbn; auto.
Qed.

(* ========================================================================= *)
(* All-OFF suffix after a no-match at entry 0                                *)
(* ========================================================================= *)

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

Local Lemma pmpMatchAddr_off pa width0 cfg pmpaddr prev_pmpaddr :
  Sail._get_Pmpcfg_ent_A cfg = Z_to_bv 2 0 ->
  Sail.pmpMatchAddr pa width0 cfg pmpaddr prev_pmpaddr =
  ST.returnM ST.PMP_NoMatch.
Proof.
  intro Hoff. destruct pa as [pa]. unfold Sail.pmpMatchAddr. cbn zeta.
  rewrite Hoff. reflexivity.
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

(* Starting at [from], run [n] iterations of the generated PMP body when every
   reached entry is OFF.  Each iteration finishes normally (no early return),
   so the loop falls through to [d]. *)
Lemma foreach_pmp_off_suffix base size s ram pa width0
    (access : ST.MemoryAccessType ST.mem_payload) (priv : ST.Privilege)
    (d : ST.Defs.monadR (option ST.ExceptionType) ST.exception
      (option ST.ExceptionType)) r0 td :
  forall n from,
  (forall i, from <= i < 16 ->
    Sail._get_Pmpcfg_ent_A (sail_pmpcfg s i) = Z_to_bv 2 0) ->
  sail_run (registers_and_ram_reads base size)
    (ST.Defs.catch_early_return d) (s, ram) r0 (s, ram) td ->
  0 <= from ->
  from + Z.of_nat n = 16 ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (ST.Defs.bind0
          (ST.Defs.foreach_ZM_up' from 15 1 n tt
            (pmp_loop_body (ST.Physaddr pa) width0 access priv))
          d))
      (s, ram) r0 (s, ram) tr.
Proof.
  intro n. induction n as [|nrec IH];
    intros from Hoff Hd Hlo Hhi.
  - cbn [ST.Defs.foreach_ZM_up' ST.Defs.bind0 ST.Defs.bind].
    destruct (from <=? 15); [|exact (ex_intro _ td Hd)].
    cbn [ST.Interface.iMon_bind ST.Defs.returnm].
    exact (ex_intro _ td Hd).
  - cbn [ST.Defs.foreach_ZM_up'].
    destruct (from <=? 15) eqn:Hle.
    + assert (Hfrom : 0 <= from < 16) by (apply Z.leb_le in Hle; lia).
      destruct (pmpReadAddrReg_runs base size s ram (from - 1))
        as (vprev & tprev & Hprev).
      destruct (pmpReadAddrReg_runs base size s ram from)
        as (vcur & tcur & Hcur).
      destruct (IH (from + 1)
        ltac:(intros i Hi; apply Hoff; lia) Hd ltac:(lia) ltac:(lia))
        as [trest Hrest].
      unfold ST.Defs.bind0 in *.
      unfold pmp_loop_body.
      cbn beta iota zeta.
      destruct (from >? 0).
      * eexists.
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
        apply sail_run_catch_bind_assoc.
        eapply run_lift_then_catch;
          [intros; reflexivity |
           rewrite pmpMatchAddr_off by (apply Hoff; lia); constructor |].
        cbn beta iota.
        rewrite mr_bind_return.
        exact Hrest.
      * eexists.
        apply sail_run_catch_bind_assoc.
        apply sail_run_catch_bind_assoc.
        rewrite mr_bind_return.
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
        apply sail_run_catch_bind_assoc.
        eapply run_lift_then_catch;
          [intros; reflexivity |
           rewrite pmpMatchAddr_off by (apply Hoff; lia); constructor |].
        cbn beta iota.
        rewrite mr_bind_return.
        exact Hrest.
    + cbn [ST.Defs.bind0 ST.Defs.bind ST.Interface.iMon_bind
        ST.Defs.returnm].
      exact (ex_intro _ td Hd).
Qed.

(* ========================================================================= *)
(* Normal privilege default                                                  *)
(* ========================================================================= *)

Local Lemma pmp_none_default_runs base size s ram :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (ST.Defs.returnR (option ST.ExceptionType) None))
      (s, ram) None (s, ram) tr.
Proof.
  eexists.
  cbn [ST.Defs.catch_early_return ST.Defs.try_catch]. constructor.
Qed.

Local Lemma pmp_fault_default_runs base size s ram acc :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (ST.Defs.bind
          (ST.Defs.liftR
            (Sail.accessFaultFromAccessType (pmp_sail_access acc)))
          (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e))))
      (s, ram) (Some (pmp_sail_fault acc)) (s, ram) tr.
Proof.
  eexists.
  rewrite sail_access_fault_pmp, mr_lift_return.
  cbn [ST.Defs.catch_early_return ST.Defs.try_catch].
  change (ST.Defs.bind (ST.Defs.returnR (option ST.ExceptionType)
      (pmp_sail_fault acc))
    (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e))) with
    (ST.Defs.returnR (E := ST.exception) (option ST.ExceptionType)
      (Some (pmp_sail_fault acc))).
  constructor.
Qed.

Lemma pmp_default_runs base size s ram (priv : PrivilegeMode) acc :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (if Instances.generic_eq (pmp_sail_priv priv) ST.Machine
         then ST.Defs.returnR (option ST.ExceptionType) None
         else ST.Defs.bind
           (ST.Defs.liftR
             (Sail.accessFaultFromAccessType (pmp_sail_access acc)))
           (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e))))
      (s, ram)
      (match priv with
       | PrivM => None
       | PrivS | PrivU => Some (pmp_sail_fault acc)
       end)
      (s, ram) tr.
Proof.
  destruct priv; cbn [pmp_sail_priv].
  - (* PrivU *) apply pmp_fault_default_runs.
  - (* PrivS *) apply pmp_fault_default_runs.
  - (* PrivM *) apply pmp_none_default_runs.
Qed.

(* ========================================================================= *)
(* No-match at entry 0: normal fall-through to the privilege default        *)
(* ========================================================================= *)

Lemma pmp_tor0_after_addr_no_match pa w (access : AccessType) priv cfg w2
    (Hmatch :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
        cfg w2 (Sail.zeros' 64) = ST.returnM ST.PMP_NoMatch) :
  pmp_tor0_after_addr (ST.Physaddr pa) (width_bytes_Z w)
    (pmp_sail_access access) (pmp_sail_priv priv) cfg w2 =
  ST.Defs.returnR (option ST.ExceptionType) tt.
Proof.
  unfold pmp_tor0_after_addr.
  rewrite Hmatch, mr_lift_return, mr_bind_return.
  cbn beta iota. reflexivity.
Qed.

Lemma pmp_tor0_loop_no_match_runs base size s ram pa w (access : AccessType)
    priv
    (d : ST.Defs.monadR (option ST.ExceptionType) ST.exception
      (option ST.ExceptionType)) (r : option ST.ExceptionType) td
    (Hmatch :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
        (sail_pmpcfg s 0) (sail_pmpaddr s 0) (Sail.zeros' 64) =
      ST.returnM ST.PMP_NoMatch)
    (Hoff : forall i, 1 <= i < 16 ->
      Sail._get_Pmpcfg_ent_A (sail_pmpcfg s i) = Z_to_bv 2 0)
    (Hd : sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return d) (s, ram) r (s, ram) td) :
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
  destruct (foreach_pmp_off_suffix base size s ram pa (width_bytes_Z w)
    (pmp_sail_access access) (pmp_sail_priv priv) d r td 15 1
    Hoff Hd ltac:(lia) ltac:(reflexivity)) as [trest Hrest].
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
    unfold sail_pmpcfg in Hmatch.
    rewrite (pmp_tor0_after_addr_no_match pa w access priv
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) 0)
      (sail_pmpaddr s 0) Hmatch).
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

Theorem sail_pmpCheck_tor0_no_match_runs (st : PmpState) base size
    (s : ST.regstate) (ram : RamState) (pa : paddr) (w : AccessWidth)
    (priv : PrivilegeMode) (acc : AccessType) (H : R_pmp_tor0 st s)
    (Hno :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
        (sail_pmpcfg s 0) (sail_pmpaddr s 0) (Sail.zeros' 64) =
      ST.returnM ST.PMP_NoMatch) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access acc) (pmp_sail_priv priv))
      (s, ram)
      (match priv with
       | PrivM => None
       | PrivS | PrivU => Some (pmp_sail_fault acc)
       end)
      (s, ram) tr.
Proof.
  destruct (pmp_default_runs base size s ram priv acc) as [td Hd].
  unfold Sail.pmpCheck.
  change Sail.sys_pmp_count with 16.
  change (Z.eqb 16 0) with false.
  cbn beta iota.
  change (16 - 1) with 15.
  unfold ST.Defs.foreach_ZM_up.
  change (S (Z.abs_nat (0 - 15))) with 16%nat.
  eapply (pmp_tor0_loop_no_match_runs base size s ram pa w acc priv
    (if Instances.generic_eq (pmp_sail_priv priv) ST.Machine
     then ST.Defs.returnR (option ST.ExceptionType) None
     else ST.Defs.bind
       (ST.Defs.liftR (Sail.accessFaultFromAccessType (pmp_sail_access acc)))
       (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e)))
    (match priv with
     | PrivM => None
     | PrivS | PrivU => Some (pmp_sail_fault acc)
     end) td Hno).
  - intros i Hi. apply (r_sail_rest_off st s H i); lia.
  - exact Hd.
Qed.

(* ========================================================================= *)
(* Early-return loop runner for an arbitrary option result                   *)
(* ========================================================================= *)

Lemma pmp_tor0_loop_early_opt_runs base size s ram pa w
    (access : AccessType) priv
    (d : ST.Defs.monadR (option ST.ExceptionType) ST.exception
      (option ST.ExceptionType)) (r : option ST.ExceptionType)
    (Hafter :
      pmp_tor0_after_addr (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access access) (pmp_sail_priv priv)
        (sail_pmpcfg s 0) (sail_pmpaddr s 0) =
      ST.Defs.early_return r) :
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

(* ========================================================================= *)
(* Full match: M-mode unlocked bypass and locked/denied permission branch     *)
(* ========================================================================= *)

Lemma pmp_tor0_after_addr_full_bypass pa w (access : AccessType) priv cfg w2
    (Hmatch :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
        cfg w2 (Sail.zeros' 64) = ST.returnM ST.PMP_Match)
    (Hbypass : (Instances.generic_eq (pmp_sail_priv priv) ST.Machine &&
      ST.not (Sail.pmpLocked cfg)) = true) :
  pmp_tor0_after_addr (ST.Physaddr pa) (width_bytes_Z w)
    (pmp_sail_access access) (pmp_sail_priv priv) cfg w2 =
  ST.Defs.early_return None.
Proof.
  unfold pmp_tor0_after_addr.
  rewrite Hmatch, mr_lift_return, mr_bind_return.
  cbn beta iota.
  rewrite sail_perm_eq.
  unfold ST.Defs.or_boolM.
  rewrite mr_lift_return, mr_bind_return.
  rewrite Hbypass.
  cbn beta iota.
  destruct (pmp_perm_ok cfg access); cbn beta iota; reflexivity.
Qed.

Lemma pmp_tor0_after_addr_full_fault pa w (access : AccessType) priv cfg w2
    (Hmatch :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
        cfg w2 (Sail.zeros' 64) = ST.returnM ST.PMP_Match)
    (Hperm : pmp_perm_ok cfg access = false)
    (Hbypass : (Instances.generic_eq (pmp_sail_priv priv) ST.Machine &&
      ST.not (Sail.pmpLocked cfg)) = false) :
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
  rewrite Hbypass.
  cbn beta iota.
  rewrite mr_bind_return.
  cbn beta iota.
  rewrite sail_access_fault_pmp, mr_lift_return, mr_bind_return.
  reflexivity.
Qed.

Lemma pmp_tor0_loop_full_bypass_runs base size s ram pa w
    (access : AccessType) priv
    (d : ST.Defs.monadR (option ST.ExceptionType) ST.exception
      (option ST.ExceptionType))
    (Hmatch :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
        (sail_pmpcfg s 0) (sail_pmpaddr s 0) (Sail.zeros' 64) =
      ST.returnM ST.PMP_Match)
    (Hbypass : (Instances.generic_eq (pmp_sail_priv priv) ST.Machine &&
      ST.not (Sail.pmpLocked (sail_pmpcfg s 0))) = true) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (ST.Defs.bind0
          (ST.Defs.foreach_ZM_up' 0 15 1 16 tt
            (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z w)
              (pmp_sail_access access) (pmp_sail_priv priv)))
          d))
      (s, ram) None (s, ram) tr.
Proof.
  eapply (pmp_tor0_loop_early_opt_runs base size s ram pa w access priv d None).
  apply pmp_tor0_after_addr_full_bypass; [exact Hmatch | exact Hbypass].
Qed.

Lemma pmp_tor0_loop_full_fault_runs base size s ram pa w
    (access : AccessType) priv
    (d : ST.Defs.monadR (option ST.ExceptionType) ST.exception
      (option ST.ExceptionType))
    (Hmatch :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
        (sail_pmpcfg s 0) (sail_pmpaddr s 0) (Sail.zeros' 64) =
      ST.returnM ST.PMP_Match)
    (Hperm : pmp_perm_ok (sail_pmpcfg s 0) access = false)
    (Hbypass : (Instances.generic_eq (pmp_sail_priv priv) ST.Machine &&
      ST.not (Sail.pmpLocked (sail_pmpcfg s 0))) = false) :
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
  eapply (pmp_tor0_loop_early_opt_runs base size s ram pa w access priv d
    (Some (pmp_sail_fault access))).
  apply pmp_tor0_after_addr_full_fault;
    [exact Hmatch | exact Hperm | exact Hbypass].
Qed.

Theorem sail_pmpCheck_tor0_full_bypass_runs (st : PmpState) base size
    (s : ST.regstate) (ram : RamState) (pa : paddr) (w : AccessWidth)
    (priv : PrivilegeMode) (acc : AccessType) (H : R_pmp_tor0 st s)
    (Hfull :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
        (sail_pmpcfg s 0) (sail_pmpaddr s 0) (Sail.zeros' 64) =
      ST.returnM ST.PMP_Match)
    (Hbypass : (Instances.generic_eq (pmp_sail_priv priv) ST.Machine &&
      ST.not (Sail.pmpLocked (sail_pmpcfg s 0))) = true) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access acc) (pmp_sail_priv priv))
      (s, ram) None (s, ram) tr.
Proof.
  unfold Sail.pmpCheck.
  change Sail.sys_pmp_count with 16.
  change (Z.eqb 16 0) with false.
  cbn beta iota.
  change (16 - 1) with 15.
  unfold ST.Defs.foreach_ZM_up.
  change (S (Z.abs_nat (0 - 15))) with 16%nat.
  eapply (pmp_tor0_loop_full_bypass_runs base size s ram pa w acc priv
    (if Instances.generic_eq (pmp_sail_priv priv) ST.Machine
     then ST.Defs.returnR (option ST.ExceptionType) None
     else ST.Defs.bind
       (ST.Defs.liftR (Sail.accessFaultFromAccessType (pmp_sail_access acc)))
       (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e))));
    [exact Hfull | exact Hbypass].
Qed.

Theorem sail_pmpCheck_tor0_full_fault_runs (st : PmpState) base size
    (s : ST.regstate) (ram : RamState) (pa : paddr) (w : AccessWidth)
    (priv : PrivilegeMode) (acc : AccessType) (H : R_pmp_tor0 st s)
    (Hfull :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
        (sail_pmpcfg s 0) (sail_pmpaddr s 0) (Sail.zeros' 64) =
      ST.returnM ST.PMP_Match)
    (Hperm : pmp_perm_ok (sail_pmpcfg s 0) acc = false)
    (Hbypass : (Instances.generic_eq (pmp_sail_priv priv) ST.Machine &&
      ST.not (Sail.pmpLocked (sail_pmpcfg s 0))) = false) :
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
  eapply (pmp_tor0_loop_full_fault_runs base size s ram pa w acc priv
    (if Instances.generic_eq (pmp_sail_priv priv) ST.Machine
     then ST.Defs.returnR (option ST.ExceptionType) None
     else ST.Defs.bind
       (ST.Defs.liftR (Sail.accessFaultFromAccessType (pmp_sail_access acc)))
       (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e))));
    [exact Hfull | exact Hperm | exact Hbypass].
Qed.

(* ========================================================================= *)
(* Whole-profile result and one generated pmpCheck correspondence            *)
(* ========================================================================= *)

Lemma pmpMatchAddr_tor0_eq pa w cfg addr0
    (Hcfg : Sail._get_Pmpcfg_ent_A cfg = Z_to_bv 2 1)
    (Hpos : 0 < @Operators_mwords.uint 64 addr0) :
  Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z w))
    cfg addr0 (Sail.zeros' 64) =
  ST.returnM (Sail.pmpRangeMatch 0 (4 * @Operators_mwords.uint 64 addr0)
    (@Operators_mwords.uint 64 pa) (width_bytes_Z w)).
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
  reflexivity.
Qed.

Lemma sail_pmpRangeMatch_full_bounds lo hi addr len :
  Sail.pmpRangeMatch lo hi addr len = ST.PMP_Match ->
  lo <= addr /\ addr + len <= hi.
Proof.
  unfold Sail.pmpRangeMatch. intro H.
  destruct (Z.leb (addr + len) lo) eqn:E1; [discriminate H|].
  destruct (Z.leb hi addr) eqn:E2; [discriminate H|].
  destruct (Z.leb lo addr) eqn:E3;
    destruct (Z.leb (addr + len) hi) eqn:E4; cbn in H;
    try discriminate H.
  split; apply Z.leb_le; assumption.
Qed.

Lemma tor0_addr0_pos st s (H : R_pmp_tor0 st s) :
  0 < @Operators_mwords.uint 64 (sail_pmpaddr s 0).
Proof.
  pose proof (r_nonempty0 st s H) as Hnz.
  rewrite (r_addr0 st s H) in Hnz.
  rewrite <- uint_bv_unsigned64 in Hnz.
  rewrite Z.shiftl_mul_pow2 in Hnz by lia.
  cbn in Hnz. lia.
Qed.

Lemma shiftl_bv_unsigned2 (w : mword 64) :
  Z.shiftl (bv_unsigned w) 2 = 4 * @Operators_mwords.uint 64 w.
Proof.
  rewrite uint_bv_unsigned64.
  rewrite Z.shiftl_mul_pow2 by lia.
  cbn. lia.
Qed.

Lemma generic_eq_user_machine_false :
  Instances.generic_eq ST.User ST.Machine = false.
Proof.
  unfold Instances.generic_eq. apply bool_decide_eq_false. discriminate.
Qed.

Lemma generic_eq_supervisor_machine_false :
  Instances.generic_eq ST.Supervisor ST.Machine = false.
Proof.
  unfold Instances.generic_eq. apply bool_decide_eq_false. discriminate.
Qed.

Lemma generic_eq_machine_machine_true :
  Instances.generic_eq ST.Machine ST.Machine = true.
Proof.
  unfold Instances.generic_eq. apply bool_decide_eq_true. reflexivity.
Qed.

Definition pmp_tor0_sail_result (s : ST.regstate) (priv : PrivilegeMode)
    (pa : paddr) (w : AccessWidth) (acc : AccessType) :
    option ST.ExceptionType :=
  match Sail.pmpRangeMatch 0
          (4 * @Operators_mwords.uint 64 (sail_pmpaddr s 0))
          (@Operators_mwords.uint 64 pa) (width_bytes_Z w) with
  | ST.PMP_NoMatch =>
      match priv with
      | PrivM => None
      | PrivS | PrivU => Some (pmp_sail_fault acc)
      end
  | ST.PMP_PartialMatch => Some (pmp_sail_fault acc)
  | ST.PMP_Match =>
      if pmp_perm_ok (sail_pmpcfg s 0) acc then None
      else if Instances.generic_eq (pmp_sail_priv priv) ST.Machine &&
              ST.not (Sail.pmpLocked (sail_pmpcfg s 0))
           then None
           else Some (pmp_sail_fault acc)
  end.

Theorem sail_pmpCheck_tor0_complete_runs (st : PmpState) base size
    (s : ST.regstate) (ram : RamState) (pa : paddr) (w : AccessWidth)
    (priv : PrivilegeMode) (acc : AccessType) (H : R_pmp_tor0 st s)
    (Hnowrap :
      @Operators_mwords.uint 64 pa + width_bytes_Z w < 2 ^ 64) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access acc) (pmp_sail_priv priv))
      (s, ram) (pmp_tor0_sail_result s priv pa w acc) (s, ram) tr.
Proof.
  pose proof (tor0_addr0_pos st s H) as Hpos.
  pose proof (pmpMatchAddr_tor0_eq pa w (sail_pmpcfg s 0)
    (sail_pmpaddr s 0) (r_sail_mode0 st s H) Hpos) as Hma.
  destruct (Sail.pmpRangeMatch 0
    (4 * @Operators_mwords.uint 64 (sail_pmpaddr s 0))
    (@Operators_mwords.uint 64 pa) (width_bytes_Z w)) eqn:Hrange.
  - (* no match *) unfold pmp_tor0_sail_result. rewrite Hrange.
    apply (sail_pmpCheck_tor0_no_match_runs st base size s ram pa w priv acc H).
    exact Hma.
  - (* partial overlap *) unfold pmp_tor0_sail_result. rewrite Hrange.
    apply (sail_pmpCheck_tor0_partial_runs st base size s ram pa w priv acc H).
    exact Hma.
  - (* full match *) unfold pmp_tor0_sail_result. rewrite Hrange.
    destruct (pmp_perm_ok (sail_pmpcfg s 0) acc) eqn:Hperm.
    + apply (sail_pmpCheck_tor0_full_runs st base size s ram pa w priv acc H
        Hperm).
      * apply (proj2 (sail_pmpRangeMatch_full_bounds 0
          (4 * @Operators_mwords.uint 64 (sail_pmpaddr s 0))
          (@Operators_mwords.uint 64 pa) (width_bytes_Z w) Hrange)).
      * exact Hnowrap.
    + destruct (Instances.generic_eq (pmp_sail_priv priv) ST.Machine &&
        ST.not (Sail.pmpLocked (sail_pmpcfg s 0))) eqn:Hbypass.
      * apply (sail_pmpCheck_tor0_full_bypass_runs st base size s ram pa w
          priv acc H).
        -- exact Hma.
        -- exact Hbypass.
      * apply (sail_pmpCheck_tor0_full_fault_runs st base size s ram pa w
          priv acc H).
        -- exact Hma.
        -- exact Hperm.
        -- exact Hbypass.
Qed.

Lemma pmp_tor0_sail_result_agrees st s priv pa w acc (H : R_pmp_tor0 st s) :
  (pmp_tor0_sail_result s priv pa w acc = None) <->
  pmp_check st priv pa w acc = true.
Proof.
  rewrite (pmp_check_tor0_sail_unlocked st s priv pa w acc H).
  rewrite shiftl_bv_unsigned2.
  rewrite <- (uint_bv_unsigned64 (pa : mword 64)).
  change (PmpEquivTor.Sail.pmpRangeMatch 0
            (4 * @Operators_mwords.uint 64 (sail_pmpaddr s 0))
            (@Operators_mwords.uint 64 pa) (width_bytes_Z w))
    with (Sail.pmpRangeMatch 0
            (4 * @Operators_mwords.uint 64 (sail_pmpaddr s 0))
            (@Operators_mwords.uint 64 pa) (width_bytes_Z w)).
  unfold pmp_tor0_sail_result.
  destruct (Sail.pmpRangeMatch 0
    (4 * @Operators_mwords.uint 64 (sail_pmpaddr s 0))
    (@Operators_mwords.uint 64 pa) (width_bytes_Z w)) eqn:Hrange.
  - (* no match *) destruct priv; cbn [sail_match_to_pmp pmp_sail_priv];
      split; intro Hc; congruence.
  - (* partial *) destruct priv; cbn [sail_match_to_pmp pmp_sail_priv];
      split; intro Hc; congruence.
  - (* full match *)
    destruct priv; cbn [sail_match_to_pmp pmp_sail_priv].
    + (* User *) rewrite generic_eq_user_machine_false.
      destruct (pmp_perm_ok (sail_pmpcfg s 0) acc); cbn;
        split; intro Hc; congruence.
    + (* Supervisor *) rewrite generic_eq_supervisor_machine_false.
      destruct (pmp_perm_ok (sail_pmpcfg s 0) acc); cbn;
        split; intro Hc; congruence.
    + (* Machine *) rewrite generic_eq_machine_machine_true.
      rewrite (r_sail_unlocked0 st s H).
      destruct (pmp_perm_ok (sail_pmpcfg s 0) acc); cbn;
        split; intro Hc; reflexivity.
Qed.

Theorem sail_pmpCheck_tor0_complete (st : PmpState) base size
    (s : ST.regstate) (ram : RamState) (pa : paddr) (w : AccessWidth)
    (priv : PrivilegeMode) (acc : AccessType) (H : R_pmp_tor0 st s)
    (Hnowrap :
      @Operators_mwords.uint 64 pa + width_bytes_Z w < 2 ^ 64) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access acc) (pmp_sail_priv priv))
      (s, ram) (pmp_tor0_sail_result s priv pa w acc) (s, ram) tr /\
    ((pmp_tor0_sail_result s priv pa w acc = None) <->
     pmp_check st priv pa w acc = true).
Proof.
  destruct (sail_pmpCheck_tor0_complete_runs st base size s ram pa w priv acc
    H Hnowrap) as [tr Hrun].
  exists tr. split; [exact Hrun |].
  apply pmp_tor0_sail_result_agrees. exact H.
Qed.




