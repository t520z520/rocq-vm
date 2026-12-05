(** * Generated PMP scan for a scalar byte range *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord Instances.
From Riscv Require Import sail_riscv_types.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn RamReadAdapter
  PmpEquiv PmpEquivTor PmpEquivTorRun PmpEquivTorComplete.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_pmp_index (i : Fin.t 16) : Z := Z.of_nat (proj1_sig (Fin.to_nat i)).

Definition scalar_sail_prev_pmpaddr (s : ST.regstate) (i : Z) : mword 64 :=
  if i >? 0 then sail_pmpaddr s (i - 1) else Sail.zeros' 64.

Local Lemma scalar_pmp_read_addr_exact base size s ram i :
  exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.pmpReadAddrReg i) (s, ram) (sail_pmpaddr s i) (s, ram) tr.
Proof.
  unfold Sail.pmpReadAddrReg, sail_pmpaddr. eexists.
  econstructor; [reflexivity |]. econstructor; [reflexivity |]. constructor.
Qed.

(** The address comparison is supplied entry by entry at the requested
    byte count. The scan itself accounts for priority, partial matches,
    and the M-mode lock bypass. *)
Record R_scalar_pmp_matches (st : PmpState) (s : ST.regstate)
    (pa : paddr) (bytes : Z) : Prop := {
  scalar_pmp_match_cfg : forall i,
    sail_pmpcfg s (scalar_pmp_index i) = pmp_cfg st i;
  scalar_pmp_match_addr : forall i,
    Sail.pmpMatchAddr (ST.Physaddr pa) (Sail.to_bits 64 bytes)
      (sail_pmpcfg s (scalar_pmp_index i)) (sail_pmpaddr s (scalar_pmp_index i))
      (scalar_sail_prev_pmpaddr s (scalar_pmp_index i)) =
    ST.returnM (pmp_match_to_sail
      (pmp_match_range (pmp_entry_range st i) (bv_unsigned pa) bytes))
}.

Definition scalar_pmp_result (acc : AccessType) (allow : bool) :
    option ST.ExceptionType :=
  if allow then None else Some (pmp_sail_fault acc).

Local Lemma scalar_pmp_locked_eq (cfg : mword 8) :
  Sail.pmpLocked cfg = pmpcfg_L cfg.
Proof.
  assert (Hslice : @subrange_vec_dec 8 cfg 7 7 = bv_extract 7 1 cfg).
  { unfold subrange_vec_dec; rewrite autocast_refl;
    unfold to_word_idx; rewrite MachineWord.cast_idx_refl; reflexivity. }
  unfold Sail.pmpLocked, Sail._get_Pmpcfg_ent_L, pmpcfg_L.
  now rewrite Hslice, eq_vec_one_eq_bit, bv_bit_extract.
Qed.

Local Definition scalar_pmp_full_permission (cfg : mword 8)
    (priv : PrivilegeMode) (acc : AccessType) : bool :=
  match priv with
  | PrivM => if pmpcfg_L cfg then pmp_perm_ok cfg acc else true
  | PrivS | PrivU => pmp_perm_ok cfg acc
  end.

Local Lemma scalar_sail_full_permission (cfg : mword 8) priv acc :
  ST.Defs.or_boolM
    (ST.Defs.liftR (Sail.pmpCheckRWX cfg (pmp_sail_access acc)))
    (ST.Defs.returnR (option ST.ExceptionType)
      (Instances.generic_eq (pmp_sail_priv priv) ST.Machine &&
       ST.not (Sail.pmpLocked cfg))) =
  ST.Defs.returnR (option ST.ExceptionType)
    (scalar_pmp_full_permission cfg priv acc).
Proof.
  rewrite sail_perm_eq, scalar_pmp_locked_eq.
  unfold ST.Defs.or_boolM.
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota.
  destruct priv; cbn [pmp_sail_priv scalar_pmp_full_permission];
    rewrite ?generic_eq_user_machine_false, ?generic_eq_supervisor_machine_false,
      ?generic_eq_machine_machine_true;
    destruct (pmp_perm_ok cfg acc), (pmpcfg_L cfg); reflexivity.
Qed.

Local Ltac scalar_pmp_follow_match Hmatch Hcfg Hrest priv acc :=
  rewrite Hmatch, mr_lift_return, mr_bind_return;
  cbn [pmp_match_to_sail];
  cbn beta iota;
  first
    [ rewrite mr_bind_return; exact Hrest
    | rewrite sail_access_fault_pmp, mr_lift_return, mr_bind_return;
      destruct acc; apply SailRunRet
    | rewrite scalar_sail_full_permission, Hcfg, mr_bind_return;
      lazymatch type of Hcfg with
      | _ = ?cfg =>
          lazymatch goal with
          | |- sail_run _ _ _ (scalar_pmp_result acc ?decision) _ _ =>
              change decision with (scalar_pmp_full_permission cfg priv acc)
          end;
          destruct (scalar_pmp_full_permission cfg priv acc)
      end;
      repeat (cbn beta iota; rewrite ?mr_bind_return, ?sail_access_fault_pmp, ?mr_lift_return);
      destruct acc; apply SailRunRet ].

Local Lemma scalar_pmp_scan_run base size st s ram pa bytes priv acc
    (d : ST.MR (option ST.ExceptionType) (option ST.ExceptionType)) td :
  R_scalar_pmp_matches st s pa bytes ->
  sail_run (registers_and_ram_reads base size)
    (ST.Defs.catch_early_return d) (s, ram)
    (scalar_pmp_result acc (pmp_check_loop st priv (bv_unsigned pa) bytes acc []))
    (s, ram) td ->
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
      (s, ram) tr.
Proof.
  intros [Hcfg Hmatch] Hd indices.
  induction indices as [|i rest IH]; intros from Hindices Hbound.
  - cbn [length] in Hbound. assert (Hfrom : from = 16%nat) by lia. subst from.
    exact (ex_intro _ td Hd).
  - cbn [length map seq] in Hindices, Hbound.
    injection Hindices as Hindex Hrest_indices.
    destruct (IH (S from) Hrest_indices ltac:(lia)) as [trest Hrest].
    replace (Z.of_nat (S from)) with (Z.of_nat from + 1) in Hrest by lia.
    specialize (Hmatch i) as Hcurmatch.
    specialize (Hcfg i) as Hcurcfg.
    rewrite Hindex in Hcurmatch, Hcurcfg.
    destruct (scalar_pmp_read_addr_exact base size s ram (Z.of_nat from - 1))
      as [tprev Hprev].
    destruct (scalar_pmp_read_addr_exact base size s ram (Z.of_nat from))
      as [tcur Hcur].
    cbn [length ST.Defs.foreach_ZM_up' pmp_check_loop].
    assert (Hguard : (Z.of_nat from <=? 15) = true) by (apply Z.leb_le; lia).
    rewrite Hguard. clear Hguard.
    unfold ST.Defs.bind0, pmp_loop_body at 1.
    cbn beta iota.
    unfold scalar_sail_prev_pmpaddr in Hcurmatch.
    unfold sail_pmpcfg in Hcurmatch, Hcurcfg.
    destruct (Z.of_nat from >? 0).
    + destruct (pmp_match_range (pmp_entry_range st i) (bv_unsigned pa) bytes);
        eexists.
      all: eapply run_lift_then_catch3; [intros; reflexivity | exact Hprev |].
      all: cbn beta iota.
      all: eapply run_lift_then_catch3;
        [intros; reflexivity | econstructor; [reflexivity | constructor] |].
      all: cbn beta iota.
      all: eapply run_lift_then_catch3; [intros; reflexivity | exact Hcur |].
      all: cbn beta iota; scalar_pmp_follow_match Hcurmatch Hcurcfg Hrest priv acc.
    + destruct (pmp_match_range (pmp_entry_range st i) (bv_unsigned pa) bytes);
        eexists; rewrite mr_bind_return; cbn beta iota.
      all: eapply run_lift_then_catch3;
        [intros; reflexivity | econstructor; [reflexivity | constructor] |].
      all: cbn beta iota.
      all: eapply run_lift_then_catch3; [intros; reflexivity | exact Hcur |].
      all: cbn beta iota; scalar_pmp_follow_match Hcurmatch Hcurcfg Hrest priv acc.
Qed.

Theorem sail_scalar_pmp_scan_agrees base size st s ram pa bytes priv acc :
  R_scalar_pmp_matches st s pa bytes ->
  exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.pmpCheck (ST.Physaddr pa) bytes (pmp_sail_access acc) (pmp_sail_priv priv))
    (s, ram)
    (scalar_pmp_result acc (pmp_check_loop st priv (bv_unsigned pa) bytes acc all_pmp_indices))
    (s, ram) tr.
Proof.
  intro Hmatch.
  pose (d :=
    if Instances.generic_eq (pmp_sail_priv priv) ST.Machine
    then ST.Defs.returnR (E := ST.exception) (option ST.ExceptionType) None
    else ST.Defs.bind (ST.Defs.liftR (Sail.accessFaultFromAccessType (pmp_sail_access acc)))
      (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e))).
  destruct (pmp_default_runs base size s ram priv acc) as [td Hd].
  assert (Hdefault :
    (match priv with PrivM => None | PrivS | PrivU => Some (pmp_sail_fault acc) end) =
    scalar_pmp_result acc (pmp_check_loop st priv (bv_unsigned pa) bytes acc []))
    by (destruct priv; reflexivity).
  rewrite Hdefault in Hd.
  destruct (scalar_pmp_scan_run base size st s ram pa bytes priv acc d td Hmatch Hd
    all_pmp_indices 0 ltac:(reflexivity) ltac:(reflexivity)) as [tr Hrun].
  exists tr.
  unfold Sail.pmpCheck.
  change Sail.sys_pmp_count with 16.
  change (Z.eqb 16 0) with false.
  cbn beta iota.
  change (16 - 1) with 15.
  unfold ST.Defs.foreach_ZM_up.
  change (S (Z.abs_nat (0 - 15))) with (length all_pmp_indices).
  exact Hrun.
Qed.
