(** * Delegated supervisor interrupt handler wrapper and frame *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn PCBridge
  ScalarAccessSupervisorTrap IrqEquivTrapBoundary FloatEquiv_Dirty EcallEbreakEquiv
  TrapEquivMtiRun IrqEquivTimerProfile TrapEquivSupervisor TrapEquivRegisters MachineRegisterEquiv TrapEquivProjection.

Open Scope Z_scope.
Local Notation "m >>= k" := (ST.Defs.bind m k) (at level 50, left associativity).

Definition supervisor_interrupt_scause_reg : ST.register := ST.R_bitvector_64 ST.scause.

Definition supervisor_interrupt_cause (intr : ST.InterruptType) : mword 64 :=
  bv_concat 64 (Z_to_bv 1 1) (Sail.zero_extend' 63 (Sail.interruptType_bits_forwards intr)).

Definition supervisor_interrupt_store_state s pm pc (cause : mword 6) : ST.regstate :=
  let c := ST.register_lookup supervisor_interrupt_scause_reg s in
  let c1 := MachineWord.update_slice c 63 (Z_to_bv 1 1) in
  let c2 := MachineWord.update_slice c1 0 (Sail.zero_extend' 63 cause) in
  let ms := ST.register_lookup sail_mstatus_reg s in
  let ms1 := MachineWord.update_slice ms 5 (Sail._get_Mstatus_SIE ms) in
  let ms2 := MachineWord.update_slice ms1 1 (Z_to_bv 1 0) in
  let ms3 := ScalarAccessSupervisorTrap.supervisor_sync_mstatus ms pm in
  let hs := ST.register_lookup (ST.R_bitvector_64 ST.hstatus) s in
  let hs1 := MachineWord.update_slice hs 7 (Z_to_bv 1 0) in
  let hs2 := MachineWord.update_slice hs1 8 (Sail._get_Hstatus_SPVP hs1) in
  let hs3 := MachineWord.update_slice hs2 6 (Z_to_bv 1 0) in
  ST.register_set sail_priv_reg_eb ST.Supervisor
    (ST.register_set (ST.R_bitvector_64 ST.sepc) pc
      (ST.register_set (ST.R_bitvector_64 ST.htinst) (MachineWord.zeros 64)
        (ST.register_set (ST.R_bitvector_64 ST.htval) (MachineWord.zeros 64)
          (ST.register_set (ST.R_bitvector_64 ST.stval) (MachineWord.zeros 64)
            (ST.register_set (ST.R_bitvector_64 ST.hstatus) hs3
              (ST.register_set (ST.R_bitvector_64 ST.hstatus) hs2
                (ST.register_set (ST.R_bitvector_64 ST.hstatus) hs1
                  (ST.register_set sail_mstatus_reg ms3
                    (ST.register_set sail_mstatus_reg ms2
                      (ST.register_set sail_mstatus_reg ms1
                        (ST.register_set supervisor_interrupt_scause_reg c2
                          (ST.register_set supervisor_interrupt_scause_reg c1 s)))))))))))).

Local Definition supervisor_interrupt_spp_action (priv : ST.Privilege) : ST.M (mword 1) :=
  match priv with
  | ST.User | ST.VirtualUser => ST.returnM (Z_to_bv 1 0)
  | ST.Supervisor | ST.VirtualSupervisor => ST.returnM (Z_to_bv 1 1)
  | ST.Machine => Sail.internal_error "sys/sys_control.sail" 338
      "invalid privilege for s-mode trap"
  end.

Local Definition supervisor_interrupt_write {A} (cause : mword 6) (pc : word64)
    (tail : ST.M A) : ST.M A :=
  ST.Defs.read_reg supervisor_interrupt_scause_reg >>= fun c =>
  ST.Defs.write_reg supervisor_interrupt_scause_reg
    (MachineWord.update_slice c 63 (Z_to_bv 1 1)) >>= fun _ =>
  ST.Defs.read_reg supervisor_interrupt_scause_reg >>= fun c1 =>
  ST.Defs.write_reg supervisor_interrupt_scause_reg
    (MachineWord.update_slice c1 0 (Sail.zero_extend' 63 cause)) >>= fun _ =>
  ST.Defs.read_reg sail_mstatus_reg >>= fun ms =>
  ST.Defs.read_reg sail_mstatus_reg >>= fun ms0 =>
  ST.Defs.write_reg sail_mstatus_reg
    (MachineWord.update_slice ms 5 (Sail._get_Mstatus_SIE ms0)) >>= fun _ =>
  ST.Defs.read_reg sail_mstatus_reg >>= fun ms1 =>
  ST.Defs.write_reg sail_mstatus_reg
    (MachineWord.update_slice ms1 1 (Z_to_bv 1 0)) >>= fun _ =>
  ST.Defs.read_reg sail_mstatus_reg >>= fun ms2 =>
  ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege) >>= fun prev =>
  supervisor_interrupt_spp_action prev >>= fun spp =>
  ST.Defs.write_reg sail_mstatus_reg (MachineWord.update_slice ms2 8 spp) >>= fun _ =>
  ST.Defs.read_reg (ST.R_bitvector_64 ST.hstatus) >>= fun hs =>
  Sail.inVirtualPrivilege tt >>= fun virtual =>
  ST.Defs.write_reg (ST.R_bitvector_64 ST.hstatus)
    (MachineWord.update_slice hs 7 (Sail.bool_to_bit virtual)) >>= fun _ =>
  ST.Defs.read_reg (ST.R_bitvector_64 ST.hstatus) >>= fun hs1 =>
  (Sail.inVirtualPrivilege tt >>= fun virtual =>
   if virtual then ST.Defs.read_reg sail_mstatus_reg >>= fun ms3 =>
      ST.returnM (Sail._get_Mstatus_SPP ms3)
   else ST.Defs.read_reg (ST.R_bitvector_64 ST.hstatus) >>= fun hs1' =>
      ST.returnM (Sail._get_Hstatus_SPVP hs1')) >>= fun spvp =>
  ST.Defs.write_reg (ST.R_bitvector_64 ST.hstatus)
    (MachineWord.update_slice hs1 8 spvp) >>= fun _ =>
  ST.Defs.read_reg (ST.R_bitvector_64 ST.hstatus) >>= fun hs2 =>
  ST.Defs.write_reg (ST.R_bitvector_64 ST.hstatus)
    (MachineWord.update_slice hs2 6 (Z_to_bv 1 0)) >>= fun _ =>
  ST.Defs.write_reg (ST.R_bitvector_64 ST.stval) (MachineWord.zeros 64) >>= fun _ =>
  ST.Defs.write_reg (ST.R_bitvector_64 ST.htval) (MachineWord.zeros 64) >>= fun _ =>
  ST.Defs.write_reg (ST.R_bitvector_64 ST.htinst) (MachineWord.zeros 64) >>= fun _ =>
  ST.Defs.write_reg (ST.R_bitvector_64 ST.sepc) pc >>= fun _ =>
  ST.Defs.write_reg (ST.R_Privilege ST.cur_privilege) ST.Supervisor >>= fun _ => tail.

Definition gen_supervisor_interrupt_core (intr : ST.InterruptType) (pc : word64) : ST.M word64 :=
  (if orb (Sail.get_config_print_exception tt) (Sail.get_config_print_interrupt tt)
   then ST.returnM tt else ST.returnM tt) >>= fun _ =>
  Sail.hartSupports ST.Ext_Zicfilp >>= fun zicfilp =>
  (if zicfilp then Sail.zicfilp_preserve_elp_on_trap ST.Supervisor
   else ST.returnM tt) >>= fun _ =>
  Sail.generate_trap_event (ST.Interrupt intr) >>= fun _ =>
  ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege) >>= fun prev =>
  Sail.prevent_reentrance ST.TA_Breakpoint prev >>= fun breakpoint =>
  Sail.match_icount_triggers prev breakpoint >>= fun _ =>
  (Sail.currentlyEnabled ST.Ext_S >>= fun enabled =>
   ST.Defs.assert_exp' enabled "no supervisor mode present for delegation" >>= fun _ =>
   supervisor_interrupt_write (Sail.interruptType_bits_forwards intr) pc
     (Sail.track_trap ST.Supervisor true (Sail.interruptType_bits_forwards intr) >>= fun _ =>
      ST.Defs.read_reg supervisor_interrupt_scause_reg >>= fun scause =>
      Sail.prepare_trap_vector ST.Supervisor scause)) >>= fun dest =>
  Sail.match_itrigger_triggers intr prev ST.Supervisor >>= fun _ =>
  ST.returnM dest.

Lemma supervisor_interrupt_inner_eq intr pc :
  Sail.trap_handler_inner ST.Supervisor (ST.Interrupt intr) pc =
  gen_supervisor_interrupt_core intr pc.
Proof.
  unfold Sail.trap_handler_inner, gen_supervisor_interrupt_core,
    supervisor_interrupt_write, supervisor_interrupt_spp_action.
  rewrite TrapEquivMtiRun.hs_zicfilp.
  unfold ST.Defs.bind0.
  cbn [Sail.get_config_print_exception Sail.get_config_print_interrupt
    Sail.hartSupports Sail.currentlyEnabled Sail.prevent_reentrance
    Sail.generate_trap_event Sail.generate_event Sail.handle_trap_extension
    Sail.zicfilp_preserve_elp_on_trap Sail.reset_elp Sail.xtval_exception_value
    Sail.xtval_is_gva Sail.samo_access_fault_writes_xtval
    Sail.samo_page_fault_writes_xtval Sail.load_access_fault_writes_xtval
    Sail.load_page_fault_writes_xtval Sail.trapCause_bits Sail.trapCause_is_interrupt
    Sail.inVirtualPrivilege Instances.generic_neq Instances.generic_eq
    bool_decide decide_rel orb andb ST.Defs.bind0].
  cbn [ST.Defs.bind ST.Defs.returnm ST.Interface.iMon_bind ST.returnM].
  reflexivity.
Qed.

Local Ltac supervisor_interrupt_lookups :=
  repeat first [rewrite register_lookup_set_same
               | rewrite register_lookup_set_other by reflexivity].

Local Lemma supervisor_assert_true_runs s msg :
  exists tr, sail_run (with_registers reject_effects)
    (ST.Defs.assert_exp' (E := ST.exception) true msg) s eq_refl s tr.
Proof. exists []. cbn. constructor. Qed.

Local Lemma supervisor_interrupt_write_runs s pm pc cause
    A (tail : ST.M A) (answer : A) finish :
  pm <> PrivM ->
  ST.register_lookup sail_priv_reg_eb s = sail_privilege_of pm ->
  (exists tr, sail_run (with_registers reject_effects) tail
    (supervisor_interrupt_store_state s pm pc cause) answer finish tr) ->
  exists tr, sail_run (with_registers reject_effects)
    (supervisor_interrupt_write cause pc tail) s answer finish tr.
Proof.
  intros Hnotm Hpriv [tr Htail].
  assert (Hpriv_raw : ST.register_lookup (ST.R_Privilege ST.cur_privilege) s =
      sail_privilege_of pm) by exact Hpriv.
  destruct pm; [| |contradiction].
  all: eexists; unfold supervisor_interrupt_write, supervisor_interrupt_store_state,
    supervisor_interrupt_spp_action, ScalarAccessSupervisorTrap.supervisor_sync_store_state,
    ScalarAccessSupervisorTrap.supervisor_sync_mstatus.
  all: repeat first [lazymatch goal with
                      | |- sail_run _ ?action _ _ _ _ =>
                          tryif constr_eq action tail then fail else frag_step
                      end
                    | progress supervisor_interrupt_lookups
                    | rewrite Hpriv
                    | rewrite Hpriv_raw
                    | progress cbn [ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm
                        Sail.inVirtualPrivilege sail_privilege_of
                        Sail.privLevel_is_virtual Sail.bool_to_bit]];
       try rewrite Hpriv in Htail; try rewrite Hpriv_raw in Htail.
  all: exact Htail.
Qed.

Lemma supervisor_interrupt_store_state_frame s pm pc cause q :
  q <> supervisor_interrupt_scause_reg ->
  q <> sail_mstatus_reg -> q <> ST.R_bitvector_64 ST.hstatus ->
  q <> ST.R_bitvector_64 ST.stval -> q <> ST.R_bitvector_64 ST.htval ->
  q <> ST.R_bitvector_64 ST.htinst -> q <> ST.R_bitvector_64 ST.sepc ->
  q <> ST.R_Privilege ST.cur_privilege ->
  ST.register_lookup q (supervisor_interrupt_store_state s pm pc cause) =
    ST.register_lookup q s.
Proof.
  intros Hcause Hstatus Hhstatus Hstval Hhtval Hhtinst Hsepc Hpriv.
  unfold supervisor_interrupt_store_state. cbn beta zeta.
  repeat rewrite register_lookup_set_other by
    (apply EcallEbreakEquiv.register_beq_false_of_neq; assumption).
  reflexivity.
Qed.

Lemma supervisor_interrupt_store_state_scause s pm pc cause :
  ST.register_lookup supervisor_interrupt_scause_reg
    (supervisor_interrupt_store_state s pm pc cause) =
  bv_concat 64 (Z_to_bv 1 1) (Sail.zero_extend' 63 cause).
Proof.
  unfold supervisor_interrupt_store_state. cbn beta zeta.
  repeat rewrite register_lookup_set_other by reflexivity.
  rewrite register_lookup_set_same, TrapEquivProjection.update_zero_63.
  erewrite TrapEquivProjection.extract_update_slice_same by lia.
  reflexivity.
Qed.

Theorem gen_supervisor_interrupt_core_runs intr s pm pc dest :
  pm <> PrivM ->
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup IrqEquivTimerProfile.sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  Sail.tvec_addr (ST.register_lookup TrapEquivSupervisor.sail_stvec_reg s)
    (supervisor_interrupt_cause intr) = Some dest ->
  exists tr, sail_run (with_registers reject_effects)
    (gen_supervisor_interrupt_core intr pc) s dest
    (supervisor_interrupt_store_state s pm pc (Sail.interruptType_bits_forwards intr)) tr.
Proof.
  intros Hnotm Hpriv HS Htvec.
  set (cause := Sail.interruptType_bits_forwards intr).
  set (post := supervisor_interrupt_store_state s pm pc cause).
  assert (Htvec' : Sail.tvec_addr (ST.register_lookup TrapEquivSupervisor.sail_stvec_reg post)
      (supervisor_interrupt_cause intr) = Some dest).
  { unfold post. rewrite supervisor_interrupt_store_state_frame by discriminate. exact Htvec. }
  destruct (read_reg_runs reject_effects s (ST.R_Privilege ST.cur_privilege)) as [t0 H0].
  destruct (match_icount_eb_runs reject_effects s (ST.register_lookup
      (ST.R_Privilege ST.cur_privilege) s) false) as [t1 H1].
  destruct (IrqEquivTimerProfile.Ext_S_true_runs reject_effects s
      (ST.register_lookup IrqEquivTimerProfile.sail_r_misa s) eq_refl HS) as [t2 H2].
  destruct (TrapEquivSupervisor.track_trap_supervisor_runs reject_effects post
      true cause) as [t3 H3].
  destruct (read_reg_runs reject_effects post supervisor_interrupt_scause_reg) as [t4 H4].
  destruct (TrapEquivSupervisor.prepare_trap_vector_supervisor_runs reject_effects post
      (supervisor_interrupt_cause intr) dest Htvec') as [t5 H5].
  destruct (TrapEquivMtiRun.match_itrigger_runs reject_effects post intr
      (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s) ST.Supervisor) as [t6 H6].
  assert (Hscause : ST.register_lookup supervisor_interrupt_scause_reg post =
      supervisor_interrupt_cause intr).
  { unfold post, cause, supervisor_interrupt_cause.
    rewrite supervisor_interrupt_store_state_scause. reflexivity. }
  set (tail := ST.Defs.bind (Sail.track_trap ST.Supervisor true cause) (fun _ =>
    ST.Defs.bind (ST.Defs.read_reg supervisor_interrupt_scause_reg) (fun scause =>
      Sail.prepare_trap_vector ST.Supervisor scause))).
  assert (Htail : sail_run (with_registers reject_effects) tail post dest post
      (t3 ++ (t4 ++ t5))).
  { unfold tail. eapply sail_run_bind; [exact H3|]. cbn beta.
    eapply sail_run_bind; [exact H4|]. cbn beta. rewrite Hscause. exact H5. }
  destruct (supervisor_interrupt_write_runs s pm pc cause (mword 64) tail dest post
      Hnotm Hpriv ltac:(now exists (t3 ++ (t4 ++ t5))))
    as [tw Hw].
  destruct (supervisor_assert_true_runs s "no supervisor mode present for delegation") as [ta Ha].
  unfold gen_supervisor_interrupt_core. rewrite TrapEquivMtiRun.hs_zicfilp.
  cbn [Sail.get_config_print_exception Sail.get_config_print_interrupt orb
    Sail.generate_trap_event Sail.generate_event ST.Defs.bind ST.Defs.returnm ST.Interface.iMon_bind
    ST.returnM].
  repeat rewrite TrapEquivRegisters.bind_returnM_frag.
  eexists. eapply sail_run_bind; [exact H0|]. cbn beta.
  rewrite TrapEquivMtiRun.prev_break, TrapEquivRegisters.bind_returnM_frag.
  eapply sail_run_bind; [exact H1|]. cbn beta.
  eapply sail_run_bind with (v := dest) (s1 := post).
  - eapply sail_run_bind; [exact H2 |]. cbn beta.
    eapply sail_run_bind; [exact Ha|]. cbn beta. exact Hw.
  - eapply sail_run_bind; [exact H6|constructor].
Qed.

Theorem sail_supervisor_interrupt_inner_runs intr s pm pc dest :
  pm <> PrivM ->
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup IrqEquivTimerProfile.sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  Sail.tvec_addr (ST.register_lookup TrapEquivSupervisor.sail_stvec_reg s)
    (supervisor_interrupt_cause intr) = Some dest ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Supervisor (ST.Interrupt intr) pc) s dest
    (supervisor_interrupt_store_state s pm pc
      (Sail.interruptType_bits_forwards intr)) tr.
Proof.
  intros Hpm Hpriv HS Hvec.
  destruct (gen_supervisor_interrupt_core_runs intr s pm pc dest Hpm Hpriv HS Hvec)
    as [tr Hrun].
  exists tr. rewrite supervisor_interrupt_inner_eq. exact Hrun.
Qed.

Lemma sail_supervisor_trap_handler_from_interrupt_inner s intr pc dest s' tr :
  sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Supervisor (ST.Interrupt intr) pc) s dest s' tr ->
  sail_run (with_registers reject_effects)
    (Sail.trap_handler ST.Supervisor (ST.Interrupt intr) pc) s dest s' tr.
Proof.
  intro Hinner. unfold Sail.trap_handler. cbn beta iota zeta.
  rewrite FloatEquiv_Dirty.curSdbl, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. rewrite mr_seq_return.
  apply IrqEquivTrapBoundary.catch_lift_run; [intros; reflexivity | exact Hinner].
Qed.

(** Turn an actual delegated supervisor inner-run into the complete generated
    [handle_interrupt] run, retaining the exact state needed by the CSR frame. *)
Theorem sail_supervisor_interrupt_handle_from_inner s intr dest s_trap ti :
  sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Supervisor (ST.Interrupt intr) (sail_pc s))
    s dest s_trap ti ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.handle_interrupt intr ST.Supervisor) s tt
    (put_sail_nextpc s_trap dest) tr.
Proof.
  intro Hinner.
  destruct (SailPostlude.sail_read_reg_runs reject_effects s sail_pc_reg) as [tp Hp].
  unfold Sail.handle_interrupt. eexists.
  eapply sail_run_bind; [exact Hp |].
  eapply sail_run_bind.
  - exact (sail_supervisor_trap_handler_from_interrupt_inner s intr (sail_pc s)
      dest s_trap ti Hinner).
  - econstructor; [reflexivity | constructor].
Qed.

(** Complete generated delegated-interrupt run for the nonvirtual S target,
    including exact supervisor trap CSR state, unrelated-register frame, and
    the outer Sail [handle_interrupt] state. *)
Theorem sail_supervisor_interrupt_generated_state intr s pm pc dest q :
  pm <> PrivM ->
  sail_pc s = pc ->
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup IrqEquivTimerProfile.sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  Sail.tvec_addr (ST.register_lookup TrapEquivSupervisor.sail_stvec_reg s)
    (supervisor_interrupt_cause intr) = Some dest ->
  q <> supervisor_interrupt_scause_reg ->
  q <> sail_mstatus_reg -> q <> ST.R_bitvector_64 ST.hstatus ->
  q <> ST.R_bitvector_64 ST.stval -> q <> ST.R_bitvector_64 ST.htval ->
  q <> ST.R_bitvector_64 ST.htinst -> q <> ST.R_bitvector_64 ST.sepc ->
  q <> ST.R_Privilege ST.cur_privilege ->
  exists ti th,
    sail_run (with_registers reject_effects)
      (Sail.trap_handler_inner ST.Supervisor (ST.Interrupt intr) pc)
      s dest (supervisor_interrupt_store_state s pm pc
        (Sail.interruptType_bits_forwards intr)) ti /\
    sail_run (with_registers reject_effects)
      (Sail.handle_interrupt intr ST.Supervisor) s tt
      (put_sail_nextpc (supervisor_interrupt_store_state s pm pc
        (Sail.interruptType_bits_forwards intr)) dest) th /\
    ST.register_lookup q (supervisor_interrupt_store_state s pm pc
      (Sail.interruptType_bits_forwards intr)) = ST.register_lookup q s.
Proof.
  intros Hpm Hpc Hpriv HS Hvec Hcause Hstatus Hhstatus Hstval Hhtval Hhtinst Hsepc Hprivreg.
  subst pc.
  destruct (sail_supervisor_interrupt_inner_runs intr s pm (sail_pc s) dest Hpm Hpriv HS Hvec)
    as [ti Hinner].
  destruct (sail_supervisor_interrupt_handle_from_inner s intr dest
      (supervisor_interrupt_store_state s pm (sail_pc s) (Sail.interruptType_bits_forwards intr))
      ti Hinner) as [th Hhandle].
  exists ti, th. split; [exact Hinner|]. split; [exact Hhandle|].
  apply supervisor_interrupt_store_state_frame; assumption.
Qed.
