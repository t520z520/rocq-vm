From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord Instances.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  RamReadAdapter.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Part 1: Handwritten all-OFF PMP check                                     *)
(* ========================================================================= *)

Lemma pmp_entry_range_off (st : PmpState) (i : Fin.t 16) :
  pmpcfg_mode (pmp_cfg st i) = PmpOFF ->
  pmp_entry_range st i = None.
Proof.
  intro H. unfold pmp_entry_range. rewrite H. reflexivity.
Qed.

Lemma pmp_check_loop_all_off (st : PmpState) (priv : PrivilegeMode)
    (addr len : Z) (acc : AccessType) (indices : list (Fin.t 16)) :
  (forall i, In i indices -> pmpcfg_mode (pmp_cfg st i) = PmpOFF) ->
  pmp_check_loop st priv addr len acc indices =
    match priv with PrivM => true | PrivS | PrivU => false end.
Proof.
  induction indices as [|i rest IH]; intros Hoff.
  - reflexivity.
  - cbn [pmp_check_loop].
    rewrite (pmp_entry_range_off st i (Hoff i (or_introl eq_refl))).
    cbn [pmp_match_range].
    apply IH. intros j Hj. apply Hoff. now right.
Qed.

Theorem pmp_check_all_off (st : PmpState) (priv : PrivilegeMode)
    (pa : paddr) (w : AccessWidth) (acc : AccessType) :
  (forall i, pmpcfg_mode (pmp_cfg st i) = PmpOFF) ->
  pmp_check st priv pa w acc =
    match priv with PrivM => true | PrivS | PrivU => false end.
Proof.
  intro Hoff. unfold pmp_check.
  apply pmp_check_loop_all_off. intros i _. apply Hoff.
Qed.

(* ========================================================================= *)
(* Part 2: Sail access/privilege encodings                                   *)
(* ========================================================================= *)

Definition pmp_sail_priv (p : PrivilegeMode) : ST.Privilege :=
  match p with
  | PrivU => ST.User
  | PrivS => ST.Supervisor
  | PrivM => ST.Machine
  end.

Definition pmp_sail_access (acc : AccessType) :
    ST.MemoryAccessType ST.mem_payload :=
  match acc with
  | AccFetch => ST.InstructionFetch tt
  | AccLoad => ST.Load ST.Data
  | AccStore => ST.Store ST.Data
  | AccAMO => ST.Atomic (ST.AMOSWAP, false, false, ST.Data, ST.Data)
  end.

Definition pmp_sail_fault (acc : AccessType) : ST.ExceptionType :=
  match acc with
  | AccFetch => ST.E_Fetch_Access_Fault tt
  | AccLoad => ST.E_Load_Access_Fault tt
  | AccStore | AccAMO => ST.E_SAMO_Access_Fault tt
  end.

Lemma sail_access_fault_pmp (acc : AccessType) :
  Sail.accessFaultFromAccessType (pmp_sail_access acc) =
    ST.returnM (pmp_sail_fault acc).
Proof. destruct acc; reflexivity. Qed.

(* The Sail [A] field is the same two bits as [pmpcfg_mode].  This slice
   lemma is the reusable encoding bridge for later single-entry proofs. *)
Lemma sail_slice_pmp_a (cfg : mword 8) :
  @subrange_vec_dec 8 cfg 4 3 = bv_extract 3 2 cfg.
Proof.
  unfold subrange_vec_dec; rewrite autocast_refl;
  unfold to_word_idx; rewrite MachineWord.cast_idx_refl; reflexivity.
Qed.

(* ========================================================================= *)
(* Part 3: Actual Sail pmpCheck for the all-OFF state                        *)
(* ========================================================================= *)

Local Lemma pmpMatchAddr_off pa w cfg pmpaddr prev_pmpaddr :
  Sail._get_Pmpcfg_ent_A cfg = Z_to_bv 2 0 ->
  Sail.pmpMatchAddr pa w cfg pmpaddr prev_pmpaddr = ST.returnM ST.PMP_NoMatch.
Proof.
  intro Hoff. destruct pa as [pa]. unfold Sail.pmpMatchAddr. cbn zeta.
  rewrite Hoff. reflexivity.
Qed.

Local Lemma pmpReadAddrReg_runs base size s ram i :
  exists v tr,
    sail_run (registers_and_ram_reads base size) (Sail.pmpReadAddrReg i)
      (s, ram) v (s, ram) tr.
Proof.
  unfold Sail.pmpReadAddrReg.
  eexists. eexists.
  econstructor; [reflexivity |].
  econstructor; [reflexivity |].
  constructor.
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

(* A generic runner for the generated PMP loop when every entry is OFF.
   The continuation [d] is the generated default ("M bypass" or an access
   fault).  It runs unchanged after the loop because no entry early-returns. *)
Local Lemma foreach_pmp_off_loop base size s ram (pa : ST.physaddr) width0 access priv
    (d : ST.Defs.monadR (option ST.ExceptionType) ST.exception
      (option ST.ExceptionType)) r0 td :
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  sail_run (registers_and_ram_reads base size)
    (ST.Defs.catch_early_return d) (s, ram) r0 (s, ram) td ->
  forall n from,
    0 <= from ->
    from + Z.of_nat n = 16 ->
    exists tr,
      sail_run (registers_and_ram_reads base size)
        (ST.Defs.catch_early_return
          (ST.Defs.bind0
            (ST.Defs.foreach_ZM_up' from 15 1 n tt
              (fun i (_ : unit) =>
                ST.Defs.bind
                  (if i >? 0
                   then ST.Defs.liftR (Sail.pmpReadAddrReg (i - 1))
                   else ST.Defs.returnR (option ST.ExceptionType)
                          (Sail.zeros' 64))
                  (fun prev_pmpaddr =>
                    ST.Defs.bind
                      (ST.Defs.liftR
                        (ST.Defs.read_reg
                          (ST.R_vector_64_bitvector_8 ST.pmpcfg_n)))
                      (fun w__1 =>
                        let cfg := Values.vec_access_dec w__1 i in
                        ST.Defs.bind
                          (ST.Defs.liftR (Sail.pmpReadAddrReg i))
                          (fun w__2 =>
                            ST.Defs.bind
                              (ST.Defs.liftR
                                (Sail.pmpMatchAddr pa
                                  (Sail.to_bits 64 width0) cfg w__2
                                  prev_pmpaddr))
                              (fun w__3 =>
                                match w__3 with
                                | ST.PMP_NoMatch =>
                                    ST.Defs.returnR
                                      (option ST.ExceptionType) tt
                                | ST.PMP_PartialMatch =>
                                    ST.Defs.bind
                                      (ST.Defs.liftR
                                        (Sail.accessFaultFromAccessType access))
                                      (fun w__4 =>
                                        ST.Defs.early_return (Some w__4))
                                | ST.PMP_Match =>
                                    ST.Defs.bind
                                      (ST.Defs.or_boolM
                                        (ST.Defs.liftR
                                          (Sail.pmpCheckRWX cfg access))
                                        (ST.Defs.returnR
                                          (option ST.ExceptionType)
                                          (Instances.generic_eq priv ST.Machine &&
                                           ST.not (Sail.pmpLocked cfg))))
                                      (fun w__6 =>
                                        ST.Defs.bind
                                          (if w__6
                                           then ST.Defs.returnR
                                                  (option ST.ExceptionType) None
                                           else ST.Defs.bind
                                                  (ST.Defs.liftR
                                                    (Sail.accessFaultFromAccessType
                                                      access))
                                                  (fun w__7 =>
                                                    ST.Defs.returnR
                                                      (option ST.ExceptionType)
                                                      (Some w__7)))
                                          (fun w__8 =>
                                            ST.Defs.early_return w__8))
                                end))))))
            d))
        (s, ram) r0 (s, ram) tr.
Proof.
  intros Hoff Hd n. induction n as [|n IH]; intros from Hlo Hhi.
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
      destruct (IH (from + 1) ltac:(lia) ltac:(lia)) as [trest Hrest].
      destruct (from >? 0).
      * eexists.
        unfold ST.Defs.bind0 in *.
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
           rewrite pmpMatchAddr_off by (now apply Hoff); constructor |].
        cbn beta iota.
        rewrite mr_bind_return.
        exact Hrest.
      * eexists.
        unfold ST.Defs.bind0 in *.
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
           rewrite pmpMatchAddr_off by (now apply Hoff); constructor |].
        cbn beta iota.
        rewrite mr_bind_return.
        exact Hrest.
    + cbn [ST.Defs.bind0 ST.Defs.bind ST.Interface.iMon_bind
        ST.Defs.returnm].
      exact (ex_intro _ td Hd).
Qed.

Local Definition pmp_none_default :
    ST.Defs.monadR (option ST.ExceptionType) ST.exception
      (option ST.ExceptionType) :=
  ST.Defs.returnR (option ST.ExceptionType) None.

Local Definition pmp_fault_default (acc : AccessType) :
    ST.Defs.monadR (option ST.ExceptionType) ST.exception
      (option ST.ExceptionType) :=
  ST.Defs.bind
    (ST.Defs.liftR (Sail.accessFaultFromAccessType (pmp_sail_access acc)))
    (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e)).

Local Definition pmp_default (priv : ST.Privilege) (acc : AccessType) :
    ST.Defs.monadR (option ST.ExceptionType) ST.exception
      (option ST.ExceptionType) :=
  if Instances.generic_eq priv ST.Machine then pmp_none_default
  else pmp_fault_default acc.

Local Lemma pmp_default_machine acc :
  pmp_default ST.Machine acc = pmp_none_default.
Proof. unfold pmp_default. cbn. reflexivity. Qed.

Local Lemma pmp_default_supervisor acc :
  pmp_default ST.Supervisor acc = pmp_fault_default acc.
Proof. unfold pmp_default. cbn. reflexivity. Qed.

Local Lemma pmp_default_user acc :
  pmp_default ST.User acc = pmp_fault_default acc.
Proof. unfold pmp_default. cbn. reflexivity. Qed.

Local Lemma pmp_none_default_runs base size s ram :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return pmp_none_default)
      (s, ram) None (s, ram) tr.
Proof.
  eexists. unfold pmp_none_default.
  cbn [ST.Defs.catch_early_return ST.Defs.try_catch]. constructor.
Qed.

Local Lemma pmp_fault_default_runs base size s ram acc :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return (pmp_fault_default acc))
      (s, ram) (Some (pmp_sail_fault acc)) (s, ram) tr.
Proof.
  eexists. unfold pmp_fault_default.
  rewrite sail_access_fault_pmp, mr_lift_return.
  cbn [ST.Defs.catch_early_return ST.Defs.try_catch].
  change (ST.Defs.bind (ST.Defs.returnR (option ST.ExceptionType)
      (pmp_sail_fault acc))
    (fun e => ST.Defs.returnR (option ST.ExceptionType) (Some e))) with
    (ST.Defs.returnR (E := ST.exception) (option ST.ExceptionType)
      (Some (pmp_sail_fault acc))).
  constructor.
Qed.

Local Lemma pmp_default_runs base size s ram p acc :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (ST.Defs.catch_early_return (pmp_default (pmp_sail_priv p) acc))
      (s, ram)
      (match p with
       | PrivM => None
       | PrivS | PrivU => Some (pmp_sail_fault acc)
       end)
      (s, ram) tr.
Proof.
  destruct p; cbn [pmp_sail_priv].
  - rewrite pmp_default_user.
    destruct (pmp_fault_default_runs base size s ram acc) as [td Hd].
    eexists. exact Hd.
  - rewrite pmp_default_supervisor.
    destruct (pmp_fault_default_runs base size s ram acc) as [td Hd].
    eexists. exact Hd.
  - rewrite pmp_default_machine.
    destruct (pmp_none_default_runs base size s ram) as [td Hd].
    eexists. exact Hd.
Qed.

Theorem sail_pmpCheck_all_off base size s ram pa width0 priv acc :
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) width0 (pmp_sail_access acc)
        (pmp_sail_priv priv))
      (s, ram)
      (match priv with
       | PrivM => None
       | PrivS | PrivU => Some (pmp_sail_fault acc)
       end)
      (s, ram) tr.
Proof.
  intro Hoff.
  unfold Sail.pmpCheck.
  change Sail.sys_pmp_count with 16.
  change (Z.eqb 16 0) with false.
  cbn beta iota.
  change (16 - 1) with 15.
  unfold ST.Defs.foreach_ZM_up.
  change (S (Z.abs_nat (0 - 15))) with 16%nat.
  destruct (pmp_default_runs base size s ram priv acc) as [td Hd].
  exact (foreach_pmp_off_loop base size s ram (ST.Physaddr pa) width0
    (pmp_sail_access acc) (pmp_sail_priv priv)
    (pmp_default (pmp_sail_priv priv) acc)
    (match priv with
     | PrivM => None
     | PrivS | PrivU => Some (pmp_sail_fault acc)
     end) td Hoff Hd 16 0 ltac:(lia) ltac:(reflexivity)).
Qed.

(* Combined form: the actual Sail [pmpCheck] and the handwritten
   [pmp_check] agree on the all-OFF decision for every privilege, access
   kind, and width.  M-mode bypasses an all-OFF table; S/U mode faults. *)
Theorem pmp_all_off_agrees (st : PmpState) (base size : Z)
    (s : ST.regstate) (ram : RamState) (pa : paddr) (w : AccessWidth)
    (priv : PrivilegeMode) (acc : AccessType) :
  (forall i, pmpcfg_mode (pmp_cfg st i) = PmpOFF) ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0) ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) (width_bytes_Z w)
        (pmp_sail_access acc) (pmp_sail_priv priv))
      (s, ram)
      (match priv with
       | PrivM => None
       | PrivS | PrivU => Some (pmp_sail_fault acc)
       end)
      (s, ram) tr /\
    ((match priv with
      | PrivM => None
      | PrivS | PrivU => Some (pmp_sail_fault acc)
      end = None) <->
     pmp_check st priv pa w acc = true).
Proof.
  intros Hoff_st Hoff_sail.
  destruct (sail_pmpCheck_all_off base size s ram pa (width_bytes_Z w) priv acc
    Hoff_sail) as [tr Hrun].
  exists tr. split; [exact Hrun|].
  rewrite pmp_check_all_off by exact Hoff_st.
  destruct priv; cbn; split; intro H; try discriminate; reflexivity.
Qed.
