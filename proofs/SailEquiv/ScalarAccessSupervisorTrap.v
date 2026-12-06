(** * Supervisor delivery of synchronous scalar memory faults *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate
  SailEarlyReturn PCBridge HartStateEquiv MachineRegisterEquiv TrapEquivEntry
  TrapEquivRegisters TrapEquivSupervisor EcallEbreakEquiv IrqEquivTimerProfile
  IrqEquivTrapBoundary PrivEquiv_MretSret SailScalarPhysicalBus
  ScalarAccessPmaRangeComposition ScalarAccessTrapHandler.
From RocqVMProofs.SailEquiv Require FloatEquiv_Dirty Sv39Equiv.

Import ListNotations.
Open Scope Z_scope.
Local Notation "m >>= k" := (ST.Defs.bind m k) (at level 50, left associativity).

Local Definition sync_scause_reg : ST.register := ST.R_bitvector_64 ST.scause.
Local Definition sync_sepc_reg : ST.register := ST.R_bitvector_64 ST.sepc.
Local Definition sync_stval_reg : ST.register := ST.R_bitvector_64 ST.stval.
Local Definition sync_hstatus_reg : ST.register := ST.R_bitvector_64 ST.hstatus.
Local Definition sync_htval_reg : ST.register := ST.R_bitvector_64 ST.htval.
Local Definition sync_htinst_reg : ST.register := ST.R_bitvector_64 ST.htinst.

Local Definition supervisor_spp_action (priv : ST.Privilege) : ST.M (mword 1) :=
  match priv with
  | ST.User | ST.VirtualUser => ST.returnM (Z_to_bv 1 0)
  | ST.Supervisor | ST.VirtualSupervisor => ST.returnM (Z_to_bv 1 1)
  | ST.Machine =>
      Sail.internal_error "sys/sys_control.sail" 338 "invalid privilege for s-mode trap"
  end.

Local Definition supervisor_sync_write {A} (cause : mword 6) (tv pc : word64)
    (tail : ST.M A) : ST.M A :=
  ST.Defs.read_reg sync_scause_reg >>= fun c =>
  ST.Defs.write_reg sync_scause_reg
    (MachineWord.update_slice c 63 (Z_to_bv 1 0)) >>= fun _ =>
  ST.Defs.read_reg sync_scause_reg >>= fun c1 =>
  ST.Defs.write_reg sync_scause_reg
    (MachineWord.update_slice c1 0 (Sail.zero_extend' 63 cause)) >>= fun _ =>
  ST.Defs.read_reg sail_mstatus_reg >>= fun ms =>
  ST.Defs.read_reg sail_mstatus_reg >>= fun ms0 =>
  ST.Defs.write_reg sail_mstatus_reg
    (MachineWord.update_slice ms 5 (Sail._get_Mstatus_SIE ms0)) >>= fun _ =>
  ST.Defs.read_reg sail_mstatus_reg >>= fun ms1 =>
  ST.Defs.write_reg sail_mstatus_reg
    (MachineWord.update_slice ms1 1 (Z_to_bv 1 0)) >>= fun _ =>
  ST.Defs.read_reg sail_mstatus_reg >>= fun ms2 =>
  ST.Defs.read_reg sail_priv_reg_eb >>= fun prev =>
  supervisor_spp_action prev >>= fun spp =>
  ST.Defs.write_reg sail_mstatus_reg (MachineWord.update_slice ms2 8 spp) >>= fun _ =>
  ST.Defs.read_reg sync_hstatus_reg >>= fun hs =>
  Sail.inVirtualPrivilege tt >>= fun virtual =>
  ST.Defs.write_reg sync_hstatus_reg
    (MachineWord.update_slice hs 7 (Sail.bool_to_bit virtual)) >>= fun _ =>
  ST.Defs.read_reg sync_hstatus_reg >>= fun hs1 =>
  (Sail.inVirtualPrivilege tt >>= fun virtual =>
   if virtual then ST.Defs.read_reg sail_mstatus_reg >>= fun ms3 =>
      ST.returnM (Sail._get_Mstatus_SPP ms3)
   else ST.Defs.read_reg sync_hstatus_reg >>= fun hs1' =>
      ST.returnM (Sail._get_Hstatus_SPVP hs1')) >>= fun spvp =>
  ST.Defs.write_reg sync_hstatus_reg (MachineWord.update_slice hs1 8 spvp) >>= fun _ =>
  ST.Defs.read_reg sync_hstatus_reg >>= fun hs2 =>
  ST.Defs.write_reg sync_hstatus_reg
    (MachineWord.update_slice hs2 6 (Z_to_bv 1 0)) >>= fun _ =>
  ST.Defs.write_reg sync_stval_reg tv >>= fun _ =>
  ST.Defs.write_reg sync_htval_reg (MachineWord.zeros 64) >>= fun _ =>
  ST.Defs.write_reg sync_htinst_reg (MachineWord.zeros 64) >>= fun _ =>
  ST.Defs.write_reg sync_sepc_reg pc >>= fun _ =>
  ST.Defs.write_reg sail_priv_reg_eb ST.Supervisor >>= fun _ => tail.

Local Definition supervisor_sync_mstatus ms pm : word64 :=
  let ms1 := MachineWord.update_slice ms 5 (Sail._get_Mstatus_SIE ms) in
  let ms2 := MachineWord.update_slice ms1 1 (Z_to_bv 1 0) in
  MachineWord.update_slice ms2 8 (Sail.bool_to_bit (bool_decide (pm = PrivS))).

Definition supervisor_sync_store_state s pm pc (cause : mword 6) tv : ST.regstate :=
  let c := ST.register_lookup sync_scause_reg s in
  let c1 := MachineWord.update_slice c 63 (Z_to_bv 1 0) in
  let c2 := MachineWord.update_slice c1 0 (Sail.zero_extend' 63 cause) in
  let ms := ST.register_lookup sail_mstatus_reg s in
  let ms1 := MachineWord.update_slice ms 5 (Sail._get_Mstatus_SIE ms) in
  let ms2 := MachineWord.update_slice ms1 1 (Z_to_bv 1 0) in
  let ms3 := supervisor_sync_mstatus ms pm in
  let hs := ST.register_lookup sync_hstatus_reg s in
  let hs1 := MachineWord.update_slice hs 7 (Z_to_bv 1 0) in
  let hs2 := MachineWord.update_slice hs1 8 (Sail._get_Hstatus_SPVP hs1) in
  let hs3 := MachineWord.update_slice hs2 6 (Z_to_bv 1 0) in
  ST.register_set sail_priv_reg_eb ST.Supervisor
    (ST.register_set sync_sepc_reg pc
      (ST.register_set sync_htinst_reg (MachineWord.zeros 64)
        (ST.register_set sync_htval_reg (MachineWord.zeros 64)
          (ST.register_set sync_stval_reg tv
            (ST.register_set sync_hstatus_reg hs3
              (ST.register_set sync_hstatus_reg hs2
                (ST.register_set sync_hstatus_reg hs1
                  (ST.register_set sail_mstatus_reg ms3
                    (ST.register_set sail_mstatus_reg ms2
                      (ST.register_set sail_mstatus_reg ms1
                        (ST.register_set sync_scause_reg c2
                          (ST.register_set sync_scause_reg c1 s)))))))))))).

Local Ltac scalar_supervisor_lookups :=
  repeat first [rewrite register_lookup_set_same
               | rewrite register_lookup_set_other by reflexivity].

Local Lemma supervisor_sync_write_runs s pm pc (cause : mword 6) tv
    A (tail : ST.M A) (answer : A) finish :
  pm <> PrivM ->
  ST.register_lookup sail_priv_reg_eb s = sail_privilege_of pm ->
  (exists tr, sail_run (with_registers reject_effects) tail
    (supervisor_sync_store_state s pm pc cause tv) answer finish tr) ->
  exists tr, sail_run (with_registers reject_effects) (supervisor_sync_write cause tv pc tail)
    s answer finish tr.
Proof.
  intros Hnotm Hpriv [tr Htail].
  assert (Hpriv_raw : ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = sail_privilege_of pm)
    by exact Hpriv.
  destruct pm; [| |contradiction].
  all: eexists; unfold supervisor_sync_write, supervisor_sync_store_state,
    supervisor_sync_mstatus, Sail.inVirtualPrivilege.
  all: repeat first [lazymatch goal with
                      | |- sail_run _ ?action _ _ _ _ =>
                          tryif constr_eq action tail then fail else frag_step
                      end
                    | progress scalar_supervisor_lookups
                    | rewrite Hpriv
                    | rewrite Hpriv_raw
                    | progress cbn [ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm
                        supervisor_spp_action sail_privilege_of
                        Sail.privLevel_is_virtual Sail.bool_to_bit]].
  all: exact Htail.
Qed.

Lemma supervisor_sync_store_state_frame s pm pc cause tv q :
  q <> sync_scause_reg -> q <> sail_mstatus_reg -> q <> sync_hstatus_reg ->
  q <> sync_stval_reg -> q <> sync_htval_reg -> q <> sync_htinst_reg ->
  q <> sync_sepc_reg -> q <> sail_priv_reg_eb ->
  ST.register_lookup q (supervisor_sync_store_state s pm pc cause tv) =
  ST.register_lookup q s.
Proof.
  intros. unfold supervisor_sync_store_state. cbn beta zeta.
  repeat rewrite register_lookup_set_other by (apply EcallEbreakEquiv.register_beq_false_of_neq; assumption).
  reflexivity.
Qed.

Local Ltac scalar_supervisor_project :=
  unfold supervisor_sync_store_state; cbn beta zeta; scalar_supervisor_lookups.

Local Lemma supervisor_sync_scause s pm pc cause tv :
  ST.register_lookup sync_scause_reg (supervisor_sync_store_state s pm pc cause tv) =
  Sail.zero_extend' 64 cause.
Proof.
  scalar_supervisor_project. apply update_mcause_sync.
Qed.

Local Lemma supervisor_sync_sie ms :
  eq_vec (Sail._get_Mstatus_SIE ms) (Z_to_bv 1 1) = bv_bit ms mstatus_SIE_bit.
Proof.
  unfold Sail._get_Mstatus_SIE, subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx. rewrite !MachineWord.cast_idx_refl.
  apply Sv39Equiv.Sv39Equiv.sail_one_test_bit.
Qed.

Local Lemma supervisor_sync_status_agrees ms pm :
  supervisor_sync_mstatus ms pm = supervisor_trap_mstatus_pre ms pm.
Proof.
  unfold supervisor_sync_mstatus, supervisor_trap_mstatus_pre, mstatus_SPIE_bit,
    mstatus_SIE_bit, mstatus_SPP_bit.
  rewrite !update_slice_1_eq_bv_set_bit by lia.
  rewrite supervisor_sync_sie.
  destruct pm; reflexivity.
Qed.

Local Definition gen_supervisor_sync_trap (cause : mword 6) (addr pc : word64)
    (exc : ST.ExceptionType) : ST.M (mword 64) :=
  ST.Defs.read_reg sail_priv_reg_eb >>= fun prev =>
  Sail.match_icount_triggers prev false >>= fun _ =>
  (Sail.currentlyEnabled ST.Ext_S >>= fun enabled =>
   ST.Defs.assert_exp' enabled "no supervisor mode present for delegation" >>= fun _ =>
   supervisor_sync_write cause addr pc
     (Sail.track_trap ST.Supervisor false cause >>= fun _ =>
      ST.Defs.read_reg sync_scause_reg >>= fun scause =>
      Sail.prepare_trap_vector ST.Supervisor scause)) >>= fun dest =>
  Sail.match_etrigger_triggers exc prev ST.Supervisor >>= fun _ =>
  ST.returnM dest.

Local Lemma supervisor_sync_inner_eq is_load page addr offset pc :
  Sail.trap_handler_inner ST.Supervisor
    (ST.Exception (scalar_fault_context is_load page addr offset)) pc =
  gen_supervisor_sync_trap (Z_to_bv 6 (scalar_fault_code is_load page)) addr pc
    (scalar_fault_type is_load page).
Proof.
  destruct is_load, page; unfold Sail.trap_handler_inner, gen_supervisor_sync_trap,
    supervisor_sync_write, supervisor_spp_action,
    scalar_fault_context, scalar_fault_type, scalar_fault_code.
  all: cbn [Sail.get_config_print_exception Sail.get_config_print_interrupt
       Sail.hartSupports Sail.currentlyEnabled Sail.prevent_reentrance
       Sail.generate_trap_event Sail.generate_event Sail.handle_trap_extension
       Sail.zicfilp_preserve_elp_on_trap Sail.reset_elp Sail.xtval_exception_value
       Sail.xtval_is_gva Sail.samo_access_fault_writes_xtval
       Sail.samo_page_fault_writes_xtval Sail.load_access_fault_writes_xtval
       Sail.load_page_fault_writes_xtval Instances.generic_neq Instances.generic_eq
       bool_decide decide_rel orb andb ST.Defs.bind0].
  all: reflexivity.
Qed.

Local Lemma gen_supervisor_sync_trap_runs s pm pc dest cause addr exc :
  pm <> PrivM ->
  ST.register_lookup sail_priv_reg_eb s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  Sail.tvec_addr (ST.register_lookup sail_stvec_reg s) (Sail.zero_extend' 64 cause) = Some dest ->
  exists tr, sail_run (with_registers reject_effects)
    (gen_supervisor_sync_trap cause addr pc exc) s dest
    (supervisor_sync_store_state s pm pc cause addr) tr.
Proof.
  intros Hnotm Hpriv HS Htvec.
  set (post := supervisor_sync_store_state s pm pc cause addr).
  assert (Htvec' : Sail.tvec_addr (ST.register_lookup sail_stvec_reg post)
    (Sail.zero_extend' 64 cause) = Some dest).
  { unfold post. rewrite supervisor_sync_store_state_frame by discriminate. exact Htvec. }
  destruct (Ext_S_true_runs reject_effects s _ eq_refl HS) as [ts Hs].
  destruct (track_trap_supervisor_runs reject_effects post false cause) as [ttk Htk].
  destruct (prepare_trap_vector_supervisor_runs reject_effects post _ dest Htvec') as [tv Hv].
  unfold gen_supervisor_sync_trap. eapply bind_exists.
  { apply read_reg_runs. }
  cbn beta iota. eapply bind_exists.
  { apply match_icount_eb_runs. }
  cbn beta iota. eapply bind_exists with (v := dest) (s1 := post).
  - eapply bind_exists with (v := true) (s1 := s); [now exists ts |].
    cbn beta iota. eapply bind_exists with (s1 := s).
    + exists []; constructor.
    + cbn beta iota. eapply supervisor_sync_write_runs; [exact Hnotm | exact Hpriv |].
      fold post. eapply bind_exists with (v := tt) (s1 := post); [now exists ttk |].
      cbn beta iota. eapply bind_exists.
      * apply read_reg_runs.
      * cbn beta iota. unfold post at 1. rewrite supervisor_sync_scause. now exists tv.
  - cbn beta iota. eapply bind_exists.
    + apply match_etrigger_eb_runs.
    + cbn beta iota. apply return_runs.
Qed.

Local Lemma sail_supervisor_trap_handler_from_inner s ctx pc dest s' tr :
  sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Supervisor (ST.Exception ctx) pc) s dest s' tr ->
  sail_run (with_registers reject_effects)
    (Sail.trap_handler ST.Supervisor (ST.Exception ctx) pc) s dest s' tr.
Proof.
  intro Hinner. unfold Sail.trap_handler. cbn beta iota zeta.
  rewrite FloatEquiv_Dirty.curSdbl, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. rewrite mr_seq_return.
  apply IrqEquivTrapBoundary.catch_lift_run; [intros; reflexivity | exact Hinner].
Qed.

Lemma scalar_exception_delegatee_supervisor_runs is_load s pm med page :
  pm <> PrivM ->
  ST.register_lookup sail_priv_reg_eb s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s = med ->
  bv_bit med (Z.to_N (scalar_fault_code is_load page)) = true ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.exception_delegatee (scalar_fault_type is_load page) (sail_privilege_of pm))
    s ST.Supervisor s tr.
Proof.
  intros Hnotm Hpriv HS Hmed Hdeleg.
  assert (Hmed_set : Sail.bit_to_bool (@access_vec_dec 64 med
    (uint (Sail.exceptionType_bits_forwards (scalar_fault_type is_load page)))) = true).
  { rewrite ScalarAccessTrapHandler.scalar_fault_delegate_bit. exact Hdeleg. }
  destruct (Ext_S_true_runs reject_effects s _ eq_refl HS) as [ts Hs].
  unfold Sail.exception_delegatee.
  eapply bind_exists with (v := med) (s1 := s).
  - rewrite <- Hmed. apply read_reg_runs.
  - cbn beta zeta. eapply bind_exists with (v := false) (s1 := s).
    + now apply ScalarAccessTrapHandler.scalar_exception_virtual_false_runs with (pm := pm).
    + cbn beta zeta. rewrite Hmed_set.
      eapply bind_exists with (v := true) (s1 := s).
      * unfold ST.Defs.and_boolM.
        eapply bind_exists with (v := true) (s1 := s).
        -- now exists ts.
        -- cbn beta zeta. apply return_runs.
      * cbn beta zeta. rewrite H_false.
        destruct pm; [apply return_runs | apply return_runs | contradiction].
Qed.

Lemma sail_scalar_exception_supervisor_runs is_load s pm med page addr offset pc dest :
  pm <> PrivM ->
  ST.register_lookup sail_priv_reg_eb s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s = med ->
  bv_bit med (Z.to_N (scalar_fault_code is_load page)) = true ->
  Sail.tvec_addr (ST.register_lookup sail_stvec_reg s)
    (Z_to_bv 64 (scalar_fault_code is_load page)) = Some dest ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.exception_handler (sail_privilege_of pm) (scalar_fault_context is_load page addr offset) pc)
    s dest (supervisor_sync_store_state s pm pc (Z_to_bv 6 (scalar_fault_code is_load page)) addr) tr.
Proof.
  intros Hnotm Hpriv HS Hmed Hdeleg Htvec.
  set (code := scalar_fault_code is_load page) in *.
  set (ctx := scalar_fault_context is_load page addr offset).
  assert (Hcode : 0 <= code < 64) by (destruct is_load, page; cbv [code scalar_fault_code exception_code]; lia).
  rewrite <- (zero_extend6_64 code Hcode) in Htvec.
  destruct (gen_supervisor_sync_trap_runs s pm pc dest (Z_to_bv 6 code) addr
    (scalar_fault_type is_load page) Hnotm Hpriv HS Htvec) as [ti Hinner].
  unfold Sail.exception_handler.
  eapply bind_exists with (v := ST.Supervisor) (s1 := s).
  - exact (scalar_exception_delegatee_supervisor_runs is_load s pm med page Hnotm Hpriv HS Hmed Hdeleg).
  - cbn beta zeta. cbn [Sail.get_config_print_exception].
    exists ti. apply sail_supervisor_trap_handler_from_inner.
    unfold ctx. rewrite supervisor_sync_inner_eq. exact Hinner.
Qed.

(** HSTATUS, HTVAL and HTINST writes occur in Sail even with H disabled.
    None of those registers is represented by the source architectural relation. *)
Theorem scalar_exception_supervisor_agrees is_load bcfg mem h s page addr offset :
  let cs := hart_csr h in
  let code := scalar_fault_code is_load page in
  let htrap := apply_trap h false code addr in
  R_hart h s ->
  hart_priv h <> PrivM ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  bv_bit (csr_medeleg cs) (Z.to_N code) = true ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 1) ->
  exists s' tr,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.exception_handler (sail_privilege_of (hart_priv h))
        (scalar_fault_context is_load page addr offset) (sail_pc s))
      (s, mem) (hart_pc htrap) (s', mem) tr /\
    s' = supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) addr /\
    R_privilege htrap s' /\
    ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s' = csr_mstatus (hart_csr htrap) /\
    ST.register_lookup (ST.R_bitvector_64 ST.scause) s' = csr_scause (hart_csr htrap) /\
    ST.register_lookup (ST.R_bitvector_64 ST.sepc) s' = csr_sepc (hart_csr htrap) /\
    ST.register_lookup (ST.R_bitvector_64 ST.stval) s' = csr_stval (hart_csr htrap).
Proof.
  intros cs code htrap Hrelation Hnotm HS Hdeleg Hlegal Hsd Hmode.
  pose proof (R_hart_machine_csrs h s Hrelation) as Hcs.
  pose proof (R_hart_supervisor_csrs h s Hrelation) as Hsc.
  pose proof (R_hart_privilege h s Hrelation) as Hpriv.
  pose proof (R_hart_pc h s Hrelation) as Hpc.
  assert (Hselected : (negb (bool_decide (hart_priv h = PrivM)) &&
      bv_bit (csr_medeleg cs) (Z.to_N code))%bool = true).
  { rewrite bool_decide_eq_false_2 by exact Hnotm. exact Hdeleg. }
  assert (Htarget : hart_pc htrap = trap_vector_pc (csr_stvec cs) false code).
  { unfold htrap, apply_trap, take_trap. fold cs. cbn beta zeta.
    now rewrite Hselected. }
  assert (Htvec : Sail.tvec_addr (ST.register_lookup sail_stvec_reg s)
      (Z_to_bv 64 code) = Some (hart_pc htrap)).
  { unfold sail_stvec_reg. rewrite (R_sc_stvec _ _ Hsc), Htarget. fold cs.
    destruct Hmode as [Hd | Hv].
    - apply tvec_addr_sync_direct_agrees. now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
    - apply tvec_addr_sync_vectored_agrees.
      + now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
      + destruct is_load, page; reflexivity. }
  destruct (sail_scalar_exception_supervisor_runs is_load s (hart_priv h) (csr_medeleg cs)
    page addr offset (sail_pc s) (hart_pc htrap) Hnotm Hpriv HS
    (R_mc_medeleg _ _ Hcs) Hdeleg Htvec) as [tr Hrun].
  exists (supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) addr), tr.
  split.
  { now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical. }
  split; [reflexivity |].
  assert (Hsd' := supervisor_trap_mstatus_preserves_sd (csr_mstatus cs) (hart_priv h) Hsd).
  assert (Hcode : 0 <= code < 64) by (destruct is_load, page; cbv [code scalar_fault_code exception_code]; lia).
  unfold htrap, apply_trap, take_trap. fold cs. cbn beta zeta. rewrite Hselected.
  cbn [hart_priv hart_csr bump_counters bump_counters_with set_counters
    csr_mstatus csr_scause csr_sepc csr_stval].
  repeat match goal with |- _ /\ _ => split end.
  - unfold R_privilege, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg.
    change (ST.register_lookup sail_priv_reg_eb
      (supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) addr) = ST.Supervisor).
    scalar_supervisor_project. reflexivity.
  - change (ST.register_lookup sail_mstatus_reg
      (supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) addr) =
      mstatus_sync_sd (supervisor_trap_mstatus_pre (csr_mstatus cs) (hart_priv h))).
    scalar_supervisor_project.
    unfold sail_mstatus_reg. rewrite (R_mc_mstatus _ _ Hcs).
    now rewrite supervisor_sync_status_agrees, Hsd'.
  - change (ST.register_lookup sync_scause_reg
      (supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) addr) =
      Z_to_bv 64 code).
    now rewrite supervisor_sync_scause, (zero_extend6_64 code Hcode).
  - change (ST.register_lookup sync_sepc_reg
      (supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) addr) =
      legalize_epc (hart_pc h)).
    scalar_supervisor_project. rewrite Hlegal. symmetry. exact Hpc.
  - change (ST.register_lookup sync_stval_reg
      (supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) addr) = addr).
    scalar_supervisor_project. reflexivity.
Qed.

Definition scalar_store_exception_delegatee_supervisor_runs :=
  scalar_exception_delegatee_supervisor_runs false.
Definition sail_scalar_store_exception_supervisor_runs :=
  sail_scalar_exception_supervisor_runs false.
Definition scalar_store_exception_supervisor_agrees :=
  scalar_exception_supervisor_agrees false.

Definition scalar_load_exception_delegatee_supervisor_runs :=
  scalar_exception_delegatee_supervisor_runs true.
Definition sail_scalar_load_exception_supervisor_runs :=
  sail_scalar_exception_supervisor_runs true.
Definition scalar_load_exception_supervisor_agrees :=
  scalar_exception_supervisor_agrees true.
