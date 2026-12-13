From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  Sv39EquivPteRead Sv39EquivWalkRun.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Local Lemma add_addr_zero8 (pa : paddr) : @add_vec_int 64 pa 0 = pa.
Proof.
  change (bv_add pa (Z_to_bv 64 0) = pa).
  apply bv_eq. rewrite bv_add_unsigned.
  change (bv_wrap 64 (bv_unsigned pa + 0) = bv_unsigned pa).
  rewrite Z.add_0_r. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma assert_true_returns msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

(** The generated PMA wrapper checks PMP for priority if PMA denies the
    request. If PMA allows it, the later checked-read loop still checks PMP. *)
Lemma sail_pte_pma_priority_run base size pa s ram (pma : result _ _) pmp tpma tpmp :
  let access := ST.Load ST.PageTableEntry in
  let addr := ST.Physaddr pa in
  sail_run (registers_and_pte_reads base size)
    (Sail.pmaCheck addr 8 access ST.PBMT_PMA false) (s, ram) pma (s, ram) tpma ->
  sail_run (registers_and_pte_reads base size)
    (Sail.pmpCheck addr 8 access ST.Supervisor) (s, ram) pmp (s, ram) tpmp ->
  ptw_read_txns base size tpma = [] ->
  ptw_read_txns base size tpmp = [] ->
  exists tr, sail_run (registers_and_pte_reads base size)
    (Sail.check_pma_with_pmp_priority access ST.PBMT_PMA ST.Supervisor addr 8 false)
    (s, ram)
    (match pma, pmp with
     | Values.Ok info, _ => Values.Ok info
     | Values.Err _, Some e => Values.Err e
     | Values.Err e, None => Values.Err e
     end) (s, ram) tr /\ ptw_read_txns base size tr = [].
Proof.
  intros access addr Hpma Hpmp Htma Htmp.
  unfold Sail.check_pma_with_pmp_priority.
  destruct pma.
  - exists (tpma ++ []). split.
    + eapply sail_run_bind; [exact Hpma | constructor].
    + now rewrite app_nil_r.
  - exists (tpma ++ tpmp ++ []). split.
    + eapply sail_run_bind; [exact Hpma |].
      eapply sail_run_bind; [exact Hpmp | constructor].
    + now rewrite app_nil_r, ptw_read_txns_app, Htma, Htmp.
Qed.

Lemma sail_read_pte_checked_error base size pa s ram fault tr :
  let access := ST.Load ST.PageTableEntry in
  let addr := ST.Physaddr pa in
  sail_run (registers_and_pte_reads base size)
    (Sail.checked_mem_read access ST.PBMT_PMA ST.Supervisor addr 8 false false false false)
    (s, ram) (Values.Err fault) (s, ram) tr ->
  sail_run (registers_and_pte_reads base size)
    (Sail.read_pte addr 8) (s, ram) (Values.Err fault) (s, ram) tr.
Proof.
  intros access addr Hrun.
  rewrite <- (app_nil_r tr).
  unfold Sail.read_pte, Sail.mem_read, Sail.mem_read_priv_meta.
  cbn beta iota zeta.
  eapply sail_run_bind.
  - rewrite <- (app_nil_r tr).
    eapply sail_run_bind; [exact Hrun |]. destruct fault. constructor.
  - constructor.
Qed.

(** Protection denial returns before any RAM or MMIO read. *)
Lemma sail_read_pte_pma_denied base size pa s ram fault tr :
  sail_run (registers_and_pte_reads base size)
    (Sail.check_pma_with_pmp_priority (ST.Load ST.PageTableEntry) ST.PBMT_PMA ST.Supervisor
      (ST.Physaddr pa) 8 false) (s, ram) (Values.Err fault) (s, ram) tr ->
  sail_run (registers_and_pte_reads base size) (Sail.read_pte (ST.Physaddr pa) 8)
    (s, ram) (Values.Err (ST.Physaddr pa, fault)) (s, ram) tr.
Proof.
  intro Hrun. apply sail_read_pte_checked_error.
  rewrite <- (app_nil_r tr).
  unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hrun | constructor].
Qed.

Lemma sail_read_pte_pmp_denied base size pa s ram info fault tpma tpmp :
  let access := ST.Load ST.PageTableEntry in
  let addr := ST.Physaddr pa in
  Z.rem (bv_unsigned pa) 8 = 0 ->
  sail_run (registers_and_pte_reads base size)
    (Sail.check_pma_with_pmp_priority access ST.PBMT_PMA ST.Supervisor addr 8 false)
    (s, ram) (Values.Ok info) (s, ram) tpma ->
  sail_run (registers_and_pte_reads base size)
    (Sail.pmpCheck addr 8 access ST.Supervisor) (s, ram) (Some fault) (s, ram) tpmp ->
  sail_run (registers_and_pte_reads base size) (Sail.read_pte addr 8)
    (s, ram) (Values.Err (addr, fault)) (s, ram) (tpma ++ tpmp).
Proof.
  intros access addr Halign Hpma Hpmp. apply sail_read_pte_checked_error.
  rewrite <- (app_nil_r tpmp).
  unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite sail_split_misaligned_aligned8 by exact Halign.
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta. cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite assert_true_returns, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr].
  change (0 * 8) with 0. rewrite !add_addr_zero8.
  eapply run_lift_then_catch3; [intros; reflexivity | exact Hpmp | constructor].
Qed.
