From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords Instances.
From Riscv Require Import sail_riscv_types.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn RamReadAdapter
  PmpEquiv PmpEquivTor PmpEquivTorRun PmpEquivTorComplete PmpEquivTorIndexed
  Sv39EquivPteRead Sv39EquivWalkRun Sv39EquivCheckedPte Sv39EquivPmpScan HartStateEquiv.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

(** PMP configurations with an executable S-stage W8 page-table check. *)
Inductive sv39_pte_pmp_profile (st : PmpState) (s : ST.regstate) (pa : paddr) : Prop :=
| Sv39PtePmpAllOff :
    (forall i, pmpcfg_mode (pmp_cfg st i) = PmpOFF) ->
    (forall i, 0 <= i < 16 ->
      Sail._get_Pmpcfg_ent_A (sail_pmpcfg s i) = Z_to_bv 2 0) ->
    sv39_pte_pmp_profile st s pa
| Sv39PtePmpTor0 :
    R_pmp_tor0 st s ->
    sv39_pte_pmp_profile st s pa
| Sv39PtePmpTor1 :
    R_pmp_tor1 st s ->
    sv39_pte_pmp_profile st s pa
| Sv39PtePmpTable :
    R_sv39_pmp_table st s ->
    (forall i, pmpcfg_mode (pmp_cfg st i) = PmpNAPOT -> bv_unsigned (pmp_addr st i) < 2 ^ 54) ->
    sv39_pte_pmp_profile st s pa.

Lemma sv39_pte_pmp_profile_from_csr cs s pa :
  R_pmp cs s ->
  (forall i, pmpcfg_mode (pmp_cfg (csr_pmp cs) i) = PmpNAPOT ->
    bv_unsigned (pmp_addr (csr_pmp cs) i) < 2 ^ 54) ->
  sv39_pte_pmp_profile (csr_pmp cs) s pa.
Proof.
  intros [Hcfg Haddr] Hbound. apply Sv39PtePmpTable; [|exact Hbound].
  constructor; intro i; symmetry; [apply Hcfg | apply Haddr].
Qed.

Local Lemma sv39_pte_pmp_tor0_fault_result st s pa :
  R_pmp_tor0 st s ->
  pmp_tor0_sail_result s PrivS pa W8 AccLoad =
    if pmp_check st PrivS pa W8 AccLoad then None else Some (ST.E_Load_Access_Fault tt).
Proof.
  intro Htor.
  pose proof (pmp_tor0_sail_result_agrees st s PrivS pa W8 AccLoad Htor) as Hresult.
  assert (Hcases : pmp_tor0_sail_result s PrivS pa W8 AccLoad = None \/
    pmp_tor0_sail_result s PrivS pa W8 AccLoad = Some (ST.E_Load_Access_Fault tt)).
  { unfold pmp_tor0_sail_result. cbn [pmp_sail_priv].
    destruct (Sail.pmpRangeMatch _ _ _ _); try (now right).
    rewrite generic_eq_supervisor_machine_false.
    destruct (pmp_perm_ok (sail_pmpcfg s 0) AccLoad); [now left | now right]. }
  destruct Hcases as [Hz | Hz]; rewrite Hz.
  - now rewrite (proj1 Hresult Hz).
  - destruct (pmp_check st PrivS pa W8 AccLoad) eqn:Hcheck; [|reflexivity].
    discriminate (eq_trans (eq_sym Hz) (proj2 Hresult eq_refl)).
Qed.

Local Lemma sv39_pte_tor1_fallthrough base size s ram pa
    (d : ST.Defs.monadR (option ST.ExceptionType) ST.exception
      (option ST.ExceptionType)) (r : option ST.ExceptionType)
    (Hmatch :
      Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z W8))
        (sail_pmpcfg s 1) (sail_pmpaddr s 1) (sail_pmpaddr s 0) =
      ST.returnM ST.PMP_NoMatch) :
  (exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (ST.Defs.bind0
          (ST.Defs.foreach_ZM_up' 2 15 1 14 tt
            (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z W8)
              (pmp_sail_access AccLoad) (pmp_sail_priv PrivS)))
          d))
      (s, ram) r (s, ram) tr) ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (ST.Defs.bind0
          (ST.Defs.foreach_ZM_up' 1 15 1 15 tt
            (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z W8)
              (pmp_sail_access AccLoad) (pmp_sail_priv PrivS)))
          d))
      (s, ram) r (s, ram) tr.
Proof.
  intros [trest Hrest].
  destruct (pmpReadAddrReg0_runs base size s ram) as [tprev Hprev].
  assert (Hcur : exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.pmpReadAddrReg 1) (s, ram) (sail_pmpaddr s 1) (s, ram) tr).
  { unfold sail_pmpaddr, Sail.pmpReadAddrReg. cbn. eexists.
    econstructor; [reflexivity |]. econstructor; [reflexivity |]. constructor. }
  destruct Hcur as [tcur Hcur].
  cbn [ST.Defs.foreach_ZM_up'].
  unfold ST.Defs.bind0 in *.
  unfold pmp_loop_body at 1.
  cbn beta iota.
  eexists.
  eapply run_lift_then_catch3; [intros; reflexivity | exact Hprev |].
  cbn beta iota.
  eapply run_lift_then_catch3;
    [intros; reflexivity | econstructor; [reflexivity | constructor] |].
  cbn beta iota.
  eapply run_lift_then_catch3; [intros; reflexivity | exact Hcur |].
  cbn beta iota.
  unfold sail_pmpcfg in Hmatch.
  rewrite Hmatch, mr_lift_return, mr_bind_return. cbn beta iota.
  rewrite mr_bind_return. exact Hrest.
Qed.

Local Lemma sv39_pte_tor1_complete_runs (st : PmpState) base size s ram pa
    (Htor : R_pmp_tor1 st s) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z W8)
        (pmp_sail_access AccLoad) (pmp_sail_priv PrivS))
      (s, ram)
      (if pmp_check st PrivS pa W8 AccLoad then None else Some (pmp_sail_fault AccLoad))
      (s, ram) tr.
Proof.
  rewrite (pmp_check_tor1_sail_unlocked st s PrivS pa W8 AccLoad Htor).
  set (test := Sail.pmpRangeMatch
    (4 * @Operators_mwords.uint 64 (sail_pmpaddr s 0))
    (4 * @Operators_mwords.uint 64 (sail_pmpaddr s 1))
    (@Operators_mwords.uint 64 pa) (width_bytes_Z W8)).
  set (result :=
    if match sail_match_to_pmp test with
       | PmpNoMatch | PmpPartialMatch => false
       | PmpFullMatch => pmp_perm_ok (sail_pmpcfg s 1) AccLoad
       end
    then @None ST.ExceptionType
    else Some (pmp_sail_fault AccLoad)).
  assert (Hmatch1 :
    Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z W8))
      (sail_pmpcfg s 1) (sail_pmpaddr s 1) (sail_pmpaddr s 0) = ST.returnM test).
  { apply pmpMatchAddr_tor_eq_general;
      [exact (r1_sail_mode1 st s Htor) | exact (r1_nonempty1 st s Htor)]. }
  assert (Hmatch0 :
    Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 (width_bytes_Z W8))
      (sail_pmpcfg s 0) (sail_pmpaddr s 0) (Sail.zeros' 64) =
    ST.returnM ST.PMP_NoMatch).
  { unfold Sail.pmpMatchAddr. cbn zeta. rewrite (r1_sail_off0 st s Htor). reflexivity. }
  pose (d :=
    if Instances.generic_eq (pmp_sail_priv PrivS) ST.Machine
    then ST.Defs.returnR (E := ST.exception) (option ST.ExceptionType) None
    else ST.Defs.bind
      (ST.Defs.liftR (Sail.accessFaultFromAccessType (pmp_sail_access AccLoad)))
      (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e))).
  assert (Hrest : exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (ST.Defs.bind0
          (ST.Defs.foreach_ZM_up' 1 15 1 15 tt
            (pmp_loop_body (ST.Physaddr pa) (width_bytes_Z W8)
              (pmp_sail_access AccLoad) (pmp_sail_priv PrivS)))
          d))
      (s, ram) result (s, ram) tr).
  { unfold result. destruct test.
    - apply sv39_pte_tor1_fallthrough; [exact Hmatch1 |].
      destruct (pmp_default_runs base size s ram PrivS AccLoad) as [td Hd].
      eapply (foreach_pmp_off_suffix base size s ram pa (width_bytes_Z W8)
        (pmp_sail_access AccLoad) (pmp_sail_priv PrivS) d
        (Some (pmp_sail_fault AccLoad)) td 14 2).
      + intros i Hi. apply (r1_sail_rest_off st s Htor); lia.
      + exact Hd.
      + lia.
      + reflexivity.
    - apply pmp_loop_from1_early_opt_runs.
      unfold pmp_indexed_after_addr.
      rewrite Hmatch1, mr_lift_return, mr_bind_return. cbn beta iota.
      rewrite sail_access_fault_pmp, mr_lift_return, mr_bind_return. reflexivity.
    - apply pmp_loop_from1_early_opt_runs.
      destruct (pmp_perm_ok (sail_pmpcfg s 1) AccLoad) eqn:Hperm.
      + apply pmp_indexed_after_addr_full_success; assumption.
      + unfold pmp_indexed_after_addr.
        rewrite Hmatch1, mr_lift_return, mr_bind_return. cbn beta iota.
        rewrite sail_perm_eq, Hperm, mr_lift_return.
        unfold ST.Defs.or_boolM. rewrite mr_bind_return. cbn beta iota.
        cbn [pmp_sail_priv].
        rewrite ?generic_eq_supervisor_machine_false, mr_bind_return. cbn beta iota.
        rewrite sail_access_fault_pmp, mr_lift_return, mr_bind_return. reflexivity. }
  pose proof (pmp_loop_from0_no_match_then_runs base size s ram pa W8 AccLoad PrivS
    d result Hmatch0 Hrest) as Hrun.
  unfold Sail.pmpCheck.
  change Sail.sys_pmp_count with 16.
  change (Z.eqb 16 0) with false.
  cbn beta iota.
  change (16 - 1) with 15.
  unfold ST.Defs.foreach_ZM_up.
  change (S (Z.abs_nat (0 - 15))) with 16%nat.
  exact Hrun.
Qed.

Local Lemma sv39_pte_pmp_plain_run base size st s ram pa :
  sv39_pte_pmp_profile st s pa ->
  bv_unsigned pa + 8 < 2 ^ 64 ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.Load ST.PageTableEntry) ST.Supervisor)
      (s, ram)
      (if pmp_check st PrivS pa W8 AccLoad then None else Some (ST.E_Load_Access_Fault tt))
      (s, ram) tr.
Proof.
  intros Hprofile Hnowrap.
  change (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.Load ST.PageTableEntry) ST.Supervisor)
    with (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z W8)
      (pmp_sail_access AccLoad) (pmp_sail_priv PrivS)).
  destruct Hprofile as [Hvm Hoff | Htor | Htor | Htable Hlegal].
  - rewrite pmp_check_all_off by exact Hvm.
    exact (sail_pmpCheck_all_off base size s ram pa 8 PrivS AccLoad Hoff).
  - rewrite <- (sv39_pte_pmp_tor0_fault_result st s pa Htor).
    apply (sail_pmpCheck_tor0_complete_runs st base size s ram pa W8 PrivS AccLoad Htor).
    now rewrite uint_bv_unsigned64.
  - exact (sv39_pte_tor1_complete_runs st base size s ram pa Htor).
  - apply sv39_pmp_scan_plain_agrees. now apply sv39_pmp_matches_from_legal_table.
Qed.

Theorem sv39_pte_pmp_agrees base size st s ram pa :
  sv39_pte_pmp_profile st s pa ->
  bv_unsigned pa + 8 < 2 ^ 64 ->
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.Load ST.PageTableEntry) ST.Supervisor)
      (s, ram)
      (if pmp_check st PrivS pa W8 AccLoad then None else Some (ST.E_Load_Access_Fault tt))
      (s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intros Hprofile Hnowrap.
  destruct (sv39_pte_pmp_plain_run base size st s ram pa Hprofile Hnowrap) as [tr Hrun].
  exists tr. exact (plain_read_run_no_pte _ _ _ _ _ _ _ _ Hrun).
Qed.
