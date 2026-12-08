(** * Slot 16 event safety for a typed physical PMP check *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord Instances.
From Riscv Require Import sail_riscv_types.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import PMP CSR.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn RamReadAdapter
  PmpEquiv PmpEquivTor PmpEquivTorRun PmpEquivTorComplete
  ScalarAccessPmpScan ScalarAccessPmpTable Sv39EquivPmpScan HartStateEquiv SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessPmpSlot16Trace.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_pmp_read_addr_safe base size s ram i :
  exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.pmpReadAddrReg i) (s, ram) (sail_pmpaddr s i) (s, ram) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  unfold Sail.pmpReadAddrReg, sail_pmpaddr. eexists. split.
  - econstructor; [reflexivity |]. econstructor; [reflexivity |]. constructor.
  - repeat constructor.
Qed.

Local Lemma slot16_pmp_none_default_runs base size s ram :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (ST.Defs.returnR (option ST.ExceptionType) None))
      (s, ram) None (s, ram) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  exists []. split; [constructor|constructor].
Qed.

Local Lemma slot16_pmp_fault_default_runs base size s ram acc :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (ST.Defs.bind
          (ST.Defs.liftR
            (Sail.accessFaultFromAccessType (pmp_sail_access acc)))
          (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e))))
      (s, ram) (Some (pmp_sail_fault acc)) (s, ram) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  exists []. split; [|constructor].
  rewrite sail_access_fault_pmp, mr_lift_return.
  cbn [ST.Defs.catch_early_return ST.Defs.try_catch].
  change (ST.Defs.bind (ST.Defs.returnR (option ST.ExceptionType)
      (pmp_sail_fault acc))
    (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e))) with
    (ST.Defs.returnR (E := ST.exception) (option ST.ExceptionType)
      (Some (pmp_sail_fault acc))).
  constructor.
Qed.

Local Lemma slot16_pmp_default_runs base size s ram (priv : PrivilegeMode) acc :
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
      (s, ram) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  destruct priv; cbn [pmp_sail_priv].
  - (* PrivU *) apply slot16_pmp_fault_default_runs.
  - (* PrivS *) apply slot16_pmp_fault_default_runs.
  - (* PrivM *) apply slot16_pmp_none_default_runs.
Qed.

Local Ltac scalar_pmp_follow_match Hmatch Hcfg Hrest priv acc :=
  rewrite Hmatch, mr_lift_return, mr_bind_return;
  cbn [pmp_match_to_sail];
  cbn beta iota;
  first
    [ rewrite mr_bind_return; exact Hrest
    | rewrite sail_access_fault_pmp, mr_lift_return, mr_bind_return;
      destruct acc; apply SailRunRet
    | rewrite ScalarAccessPmpScan.scalar_sail_full_permission, Hcfg, mr_bind_return;
      lazymatch type of Hcfg with
      | _ = ?cfg =>
          lazymatch goal with
          | |- sail_run _ _ _ (scalar_pmp_result acc ?decision) _ _ =>
              change decision with (ScalarAccessPmpScan.scalar_pmp_full_permission cfg priv acc)
          end;
          destruct (ScalarAccessPmpScan.scalar_pmp_full_permission cfg priv acc)
      end;
      repeat (cbn beta iota; rewrite ?mr_bind_return, ?sail_access_fault_pmp, ?mr_lift_return);
      destruct acc; apply SailRunRet ].

Local Lemma scalar_pmp_scan_safe_run base size st s ram pa bytes priv acc
    (d : ST.MR (option ST.ExceptionType) (option ST.ExceptionType)) td :
  R_scalar_pmp_matches st s pa bytes ->
  sail_run (registers_and_ram_reads base size)
    (ST.Defs.catch_early_return d) (s, ram)
    (scalar_pmp_result acc (pmp_check_loop st priv (bv_unsigned pa) bytes acc []))
    (s, ram) td ->
  Forall scalar_pmp_slot16_event_safe td ->
  forall indices from,
    map scalar_pmp_index indices = map Z.of_nat (seq from (length indices)) ->
    (from + length indices = 16)%nat ->
    exists tr, sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return
        (ST.Defs.bind0
          (ST.Defs.foreach_ZM_up' (Z.of_nat from) 15 1 (length indices) tt
            (pmp_loop_body (ST.Physaddr pa) bytes
              (pmp_sail_access acc) (pmp_sail_priv priv))) d))
      (s, ram)
      (scalar_pmp_result acc (pmp_check_loop st priv (bv_unsigned pa) bytes acc indices))
      (s, ram) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intros [Hcfg Hmatch] Hd Hsafe_d indices.
  induction indices as [|i rest IH]; intros from Hindices Hbound.
  - cbn [length] in Hbound. assert (Hfrom : from = 16%nat) by lia. subst from.
    exact (ex_intro _ td (conj Hd Hsafe_d)).
  - cbn [length map seq] in Hindices, Hbound.
    injection Hindices as Hindex Hrest_indices.
    destruct (IH (S from) Hrest_indices ltac:(lia)) as (trest & Hrest & Hsafe_rest).
    replace (Z.of_nat (S from)) with (Z.of_nat from + 1) in Hrest by lia.
    specialize (Hmatch i) as Hcurmatch.
    specialize (Hcfg i) as Hcurcfg.
    rewrite Hindex in Hcurmatch, Hcurcfg.
    destruct (scalar_pmp_read_addr_safe base size s ram (Z.of_nat from - 1))
      as (tprev & Hprev & Hsafe_prev).
    destruct (scalar_pmp_read_addr_safe base size s ram (Z.of_nat from))
      as (tcur & Hcur & Hsafe_cur).
    cbn [length ST.Defs.foreach_ZM_up' pmp_check_loop].
    assert (Hguard : (Z.of_nat from <=? 15) = true) by (apply Z.leb_le; lia).
    rewrite Hguard. clear Hguard.
    unfold ST.Defs.bind0, pmp_loop_body at 1.
    cbn beta iota.
    unfold scalar_sail_prev_pmpaddr in Hcurmatch.
    unfold sail_pmpcfg in Hcurmatch, Hcurcfg.
    destruct (Z.of_nat from >? 0).
    + destruct (pmp_match_range (pmp_entry_range st i) (bv_unsigned pa) bytes).
      all: eexists; split; [|shelve].
      all: eapply run_lift_then_catch3; [intros; reflexivity | exact Hprev |].
      all: cbn beta iota.
      all: eapply run_lift_then_catch3;
        [intros; reflexivity | econstructor; [reflexivity | constructor] |].
      all: cbn beta iota.
      all: eapply run_lift_then_catch3; [intros; reflexivity | exact Hcur |].
      all: cbn beta iota; scalar_pmp_follow_match Hcurmatch Hcurcfg Hrest priv acc.
    + destruct (pmp_match_range (pmp_entry_range st i) (bv_unsigned pa) bytes).
      all: eexists; split; [|shelve].
      all: rewrite mr_bind_return; cbn beta iota.
      all: eapply run_lift_then_catch3;
        [intros; reflexivity | econstructor; [reflexivity | constructor] |].
      all: cbn beta iota.
      all: eapply run_lift_then_catch3; [intros; reflexivity | exact Hcur |].
      all: cbn beta iota; scalar_pmp_follow_match Hcurmatch Hcurcfg Hrest priv acc.
  Unshelve.
  all: repeat first [apply Forall_app; split | assumption | constructor].
Qed.

Local Lemma sail_scalar_pmp_scan_safe_run base size st s ram pa bytes priv acc :
  R_scalar_pmp_matches st s pa bytes ->
  exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.pmpCheck (ST.Physaddr pa) bytes (pmp_sail_access acc) (pmp_sail_priv priv))
    (s, ram)
    (scalar_pmp_result acc (pmp_check_loop st priv (bv_unsigned pa) bytes acc all_pmp_indices))
    (s, ram) tr /\ Forall scalar_pmp_slot16_event_safe tr.
Proof.
  intro Hmatch.
  pose (d :=
    if Instances.generic_eq (pmp_sail_priv priv) ST.Machine
    then ST.Defs.returnR (E := ST.exception) (option ST.ExceptionType) None
    else ST.Defs.bind (ST.Defs.liftR (Sail.accessFaultFromAccessType (pmp_sail_access acc)))
      (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e))).
  destruct (slot16_pmp_default_runs base size s ram priv acc) as (td & Hd & Hsafe_d).
  assert (Hdefault :
    (match priv with PrivM => None | PrivS | PrivU => Some (pmp_sail_fault acc) end) =
    scalar_pmp_result acc (pmp_check_loop st priv (bv_unsigned pa) bytes acc []))
    by (destruct priv; reflexivity).
  rewrite Hdefault in Hd.
  destruct (scalar_pmp_scan_safe_run base size st s ram pa bytes priv acc d td Hmatch Hd Hsafe_d
    all_pmp_indices 0 ltac:(reflexivity) ltac:(reflexivity)) as (tr & Hrun & Hsafe).
  exists tr. split; [|exact Hsafe].
  unfold Sail.pmpCheck.
  change Sail.sys_pmp_count with 16.
  change (Z.eqb 16 0) with false.
  cbn beta iota.
  change (16 - 1) with 15.
  unfold ST.Defs.foreach_ZM_up.
  change (S (Z.abs_nat (0 - 15))) with (length all_pmp_indices).
  exact Hrun.
Qed.

Theorem sail_scalar_pmp_check_slot16_safe_trace board rom cs s ram pa bytes priv acc result final trace :
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  0 <= bytes < bv_modulus 64 ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.pmpCheck (ST.Physaddr pa) bytes (pmp_sail_access acc) (pmp_sail_priv priv))
    (s, mkSailPhysicalMemory rom ram) result final trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intros Hpmp Hlegal Hbytes Hrun.
  pose proof (scalar_pmp_matches_from_table (csr_pmp cs) s pa bytes
    (scalar_pmp_table_from_r_pmp cs s Hpmp) (fun i _ => Hlegal i) Hbytes) as Htable.
  destruct (sail_scalar_pmp_scan_safe_run (vb_ram_base board) (vb_ram_size board)
    (csr_pmp cs) s ram pa bytes priv acc Htable) as (expected & Hexpected & Hsafe).
  pose proof (ram_read_run_embeds_into_scalar_board board rom _ _ _ _ _ _ Hexpected) as Hphysical.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hphysical) as (_ & _ & ->).
  exact Hsafe.
Qed.
