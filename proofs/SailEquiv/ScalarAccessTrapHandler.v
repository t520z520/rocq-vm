(** * Machine delivery of synchronous scalar memory faults *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate PCBridge
  HartStateEquiv MachineRegisterEquiv TrapEquivEntry EcallEbreakEquiv
  EcallEbreakEquiv_TrapDispatch IrqEquivTimerProfile IrqEquivTrapBoundary
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition.
From RocqVMProofs.SailEquiv Require FloatEquiv_CmpClass Sv39Equiv.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_fault_type (is_load page : bool) : ST.ExceptionType :=
  if is_load then (if page then ST.E_Load_Page_Fault tt else ST.E_Load_Access_Fault tt)
  else (if page then ST.E_SAMO_Page_Fault tt else ST.E_SAMO_Access_Fault tt).

Definition scalar_fault_code (is_load page : bool) : Z :=
  exception_code (if is_load then (if page then ExcLoadPageFault else ExcLoadAccessFault)
    else (if page then ExcStorePageFault else ExcStoreAccessFault)).

(** The transform and handler do not use the offset in the no-H profile.
    Keep it as a parameter so a fault from either virtual fragment can supply it. *)
Definition scalar_fault_context is_load page (addr : word64) (offset : mword 5) :
    ST.ExceptionContext :=
  {| ST.ExceptionContext_trap := scalar_fault_type is_load page;
     ST.ExceptionContext_excinfo_is_gva := false;
     ST.ExceptionContext_excinfo := addr;
     ST.ExceptionContext_excinfo2 := None;
     ST.ExceptionContext_excinst := None;
     ST.ExceptionContext_excinst_offset := offset;
     ST.ExceptionContext_ext := None |}.

Definition scalar_store_fault_type := scalar_fault_type false.
Definition scalar_store_fault_code := scalar_fault_code false.
Definition scalar_store_fault_context := scalar_fault_context false.

Lemma scalar_fault_mem_context is_load page addr ai :
  Sail.access_is_gva ai = false ->
  Sail.mem_exception_context (scalar_fault_type is_load page) addr ai =
    scalar_fault_context is_load page addr (MachineWord.zeros 5).
Proof.
  intro H. unfold Sail.mem_exception_context, Sail.make_exception_context.
  now rewrite H.
Qed.

Definition scalar_store_fault_mem_context := scalar_fault_mem_context false.

Local Lemma scalar_exception_virtual_false_runs s pm idx :
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = sail_privilege_of pm ->
  exists tr, sail_run (with_registers reject_effects)
    (ST.Defs.and_boolM
      (ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.hedeleg))
        (fun v => ST.returnM (Sail.bit_to_bool (access_vec_dec v idx))))
      (Sail.inVirtualPrivilege tt))
    s false s tr.
Proof.
  intro Hpriv. unfold ST.Defs.and_boolM.
  eapply bind_exists with
    (v := Sail.bit_to_bool (access_vec_dec
      (ST.register_lookup (ST.R_bitvector_64 ST.hedeleg) s) idx)) (s1 := s).
  - eapply bind_exists; [apply read_reg_runs |].
    cbn beta zeta. apply return_runs.
  - cbn beta zeta.
    destruct (Sail.bit_to_bool (access_vec_dec
      (ST.register_lookup (ST.R_bitvector_64 ST.hedeleg) s) idx)).
    + unfold Sail.inVirtualPrivilege. eexists.
      eapply SailRunNext; [reflexivity |].
      cbn beta zeta. rewrite Hpriv. destruct pm; constructor.
    + apply return_runs.
Qed.

Local Lemma scalar_fault_delegate_bit (is_load page : bool) (med : word64) :
  Sail.bit_to_bool (@access_vec_dec 64 med
    (uint (Sail.exceptionType_bits_forwards (scalar_fault_type is_load page)))) =
  bv_bit med (Z.to_N (scalar_fault_code is_load page)).
Proof.
  assert (Hidx : uint (Sail.exceptionType_bits_forwards (scalar_fault_type is_load page)) =
    Z.of_N (Z.to_N (scalar_fault_code is_load page))) by (destruct is_load, page; reflexivity).
  rewrite Hidx, FloatEquiv_CmpClass.access_extract.
  unfold Sail.bit_to_bool, Sail.bool_bit_backwards.
  rewrite Sv39Equiv.Sv39Equiv.sail_one_test_bit.
  match goal with
  | |- (if ?b then true else false) = _ =>
      change ((if b then true else false) = b); destruct b; reflexivity
  end.
Qed.

Lemma scalar_exception_delegatee_machine_runs is_load s pm med page :
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s = med ->
  (negb (bool_decide (pm = PrivM)) && bv_bit med (Z.to_N (scalar_fault_code is_load page)))%bool = false ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.exception_delegatee (scalar_fault_type is_load page) (sail_privilege_of pm))
    s ST.Machine s tr.
Proof.
  intros Hpriv HS Hmed Hnondeleg.
  destruct (decide (pm = PrivM)) as [-> | Hnotm].
  - now apply exception_delegatee_machine_runs.
  - rewrite bool_decide_eq_false_2 in Hnondeleg by exact Hnotm.
    cbn [negb andb] in Hnondeleg.
    assert (Hmed_clear : Sail.bit_to_bool (@access_vec_dec 64 med
      (uint (Sail.exceptionType_bits_forwards (scalar_fault_type is_load page)))) = false).
    { rewrite scalar_fault_delegate_bit. exact Hnondeleg. }
    destruct (Ext_S_true_runs reject_effects s _ eq_refl HS) as [ts Hs].
    unfold Sail.exception_delegatee.
    eapply bind_exists with (v := med) (s1 := s).
    + rewrite <- Hmed. apply read_reg_runs.
    + cbn beta zeta. eapply bind_exists with (v := false) (s1 := s).
      * now apply scalar_exception_virtual_false_runs with (pm := pm).
      * cbn beta zeta. rewrite Hmed_clear.
        eapply bind_exists with (v := false) (s1 := s).
        -- unfold ST.Defs.and_boolM.
           eapply bind_exists with (v := true) (s1 := s).
           ++ now exists ts.
           ++ cbn beta zeta. apply return_runs.
        -- cbn beta zeta. destruct pm; apply return_runs.
Qed.

Local Lemma scalar_machine_trap_inner_eq is_load page addr offset pc :
  Sail.trap_handler_inner ST.Machine (ST.Exception (scalar_fault_context is_load page addr offset)) pc =
  gen_sync_core (Z_to_bv 6 (scalar_fault_code is_load page)) addr pc (scalar_fault_type is_load page).
Proof.
  destruct is_load, page; unfold Sail.trap_handler_inner, gen_sync_core, sync_write_fragment,
    scalar_fault_context, scalar_fault_type, scalar_fault_code.
  all: cbn [Sail.get_config_print_exception Sail.get_config_print_interrupt
       Sail.hartSupports Sail.currentlyEnabled Sail.prevent_reentrance
       Sail.generate_trap_event Sail.generate_event
       Sail.zicfilp_preserve_elp_on_trap Sail.reset_elp Sail.inVirtualPrivilege
       Sail.privLevel_is_virtual Sail.xtval_exception_value Sail.xtval_is_gva
       Sail.samo_access_fault_writes_xtval Sail.samo_page_fault_writes_xtval
       Sail.load_access_fault_writes_xtval Sail.load_page_fault_writes_xtval
       Instances.generic_neq Instances.generic_eq bool_decide decide_rel ST.Defs.bind0].
  all: reflexivity.
Qed.

Lemma sail_scalar_exception_machine_runs is_load s pm med page addr offset pc dest :
  ST.register_lookup (ST.R_Privilege ST.cur_privilege) s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s = med ->
  (negb (bool_decide (pm = PrivM)) && bv_bit med (Z.to_N (scalar_fault_code is_load page)))%bool = false ->
  Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s)
    (Z_to_bv 64 (scalar_fault_code is_load page)) = Some dest ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.exception_handler (sail_privilege_of pm) (scalar_fault_context is_load page addr offset) pc)
    s dest (sync_write_state s pc (Z_to_bv 6 (scalar_fault_code is_load page)) addr) tr.
Proof.
  intros Hpriv HS Hmed Hnondeleg Htvec.
  set (code := scalar_fault_code is_load page) in *.
  set (ctx := scalar_fault_context is_load page addr offset).
  set (post := sync_write_state s pc (Z_to_bv 6 code) addr).
  assert (Hcode : 0 <= code < 64) by (destruct is_load, page; cbv [code scalar_fault_code exception_code]; lia).
  pose proof (zero_extend6_64 code Hcode) as Hextend.
  rewrite <- Hextend in Htvec.
  destruct (gen_sync_core_run s pc dest (Z_to_bv 6 code) addr
    (scalar_fault_type is_load page) Htvec) as [ti Hinner].
  change (sail_run (with_registers reject_effects)
    (gen_sync_core (Z_to_bv 6 code) addr pc (scalar_fault_type is_load page))
    s dest post ti) in Hinner.
  unfold Sail.exception_handler.
  eapply bind_exists with (v := ST.Machine) (s1 := s).
  - exact (scalar_exception_delegatee_machine_runs is_load s pm med page Hpriv HS Hmed Hnondeleg).
  - cbn beta zeta. cbn [Sail.get_config_print_exception].
    exists ti. apply sail_machine_trap_handler_from_inner.
    unfold ctx. rewrite scalar_machine_trap_inner_eq. exact Hinner.
Qed.

(** The handler's result is the trap PC. Its architectural writes agree
    with the fields of the actual [apply_trap], including for U/S accesses
    whose fault routes to M. The handler itself leaves physical memory as is. *)
Theorem scalar_exception_machine_agrees is_load bcfg mem h s page addr offset :
  let cs := hart_csr h in
  let code := scalar_fault_code is_load page in
  let htrap := apply_trap h false code addr in
  R_hart h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  (negb (bool_decide (hart_priv h = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool = false ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  bv_bit (csr_mstatus cs) 39 = false ->
  bv_bit (csr_mstatus cs) 38 = false ->
  (bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 1) ->
  exists s' tr,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.exception_handler (sail_privilege_of (hart_priv h))
        (scalar_fault_context is_load page addr offset) (sail_pc s))
      (s, mem) (hart_pc htrap) (s', mem) tr /\
    s' = sync_write_state s (sail_pc s) (Z_to_bv 6 code) addr /\
    R_privilege htrap s' /\
    ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s' = csr_mstatus (hart_csr htrap) /\
    ST.register_lookup (ST.R_bitvector_64 ST.mcause) s' = csr_mcause (hart_csr htrap) /\
    ST.register_lookup (ST.R_bitvector_64 ST.mepc) s' = csr_mepc (hart_csr htrap) /\
    ST.register_lookup (ST.R_bitvector_64 ST.mtval) s' = csr_mtval (hart_csr htrap).
Proof.
  intros cs code htrap Hrelation HS Hnondeleg Hlegal Hsd H39 H38 Hmode.
  pose proof (R_hart_machine_csrs h s Hrelation) as Hcs.
  pose proof (R_hart_privilege h s Hrelation) as Hpriv.
  pose proof (R_hart_pc h s Hrelation) as Hpc.
  assert (Htarget : hart_pc htrap = trap_vector_pc (csr_mtvec cs) false code).
  { unfold htrap, apply_trap, take_trap. fold cs. cbn beta zeta.
    now rewrite Hnondeleg. }
  assert (Htvec : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s)
      (Z_to_bv 64 code) = Some (hart_pc htrap)).
  { unfold sail_mtvec_reg. rewrite (R_mc_mtvec _ _ Hcs), Htarget. fold cs.
    destruct Hmode as [Hd | Hv].
    - apply tvec_addr_sync_direct_agrees. now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
    - apply tvec_addr_sync_vectored_agrees.
      + now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
      + destruct is_load, page; reflexivity. }
  destruct (sail_scalar_exception_machine_runs is_load s (hart_priv h) (csr_medeleg cs)
    page addr offset (sail_pc s) (hart_pc htrap) Hpriv HS
    (R_mc_medeleg _ _ Hcs) Hnondeleg Htvec) as [tr Hrun].
  exists (sync_write_state s (sail_pc s) (Z_to_bv 6 code) addr), tr.
  split.
  { now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical. }
  split; [reflexivity |].
  assert (Hpriv_bits : Sail.privLevel_to_bits (sail_privilege_of (hart_priv h)) =
    priv_to_bv (hart_priv h)) by (destruct (hart_priv h); reflexivity).
  assert (Hvirt : Sail.privLevel_is_virtual (sail_privilege_of (hart_priv h)) = false)
    by (destruct (hart_priv h); reflexivity).
  assert (Hsd' := take_trap_mstatus_pre_preserves_sd (csr_mstatus cs) (hart_priv h) Hsd).
  assert (Hcode : 0 <= code < 64) by (destruct is_load, page; cbv [code scalar_fault_code exception_code]; lia).
  unfold htrap, apply_trap, take_trap. fold cs. cbn beta zeta. rewrite Hnondeleg.
  cbn [hart_priv hart_csr bump_counters bump_counters_with set_counters
    csr_mstatus csr_mcause csr_mepc csr_mtval].
  repeat match goal with |- _ /\ _ => split end.
  - unfold R_privilege. rewrite sync_write_state_priv. reflexivity.
  - rewrite sync_write_state_mstatus.
    unfold sync_post_mstatus, sail_mstatus_reg, sail_priv_reg_eb.
    unfold R_privilege, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg in Hpriv.
    rewrite (R_mc_mstatus _ _ Hcs), Hpriv.
    change (sync_post_mstatus_word (csr_mstatus cs) (sail_privilege_of (hart_priv h)) =
      mstatus_sync_sd (take_trap_mstatus_pre (csr_mstatus cs) (hart_priv h))).
    now rewrite (sync_mstatus_word_eq _ _ _ Hpriv_bits Hvirt H39 H38), Hsd'.
  - rewrite sync_write_state_mcause, sync_post_mcause_eq, (zero_extend6_64 code Hcode). reflexivity.
  - rewrite sync_write_state_mepc, Hlegal. symmetry. exact Hpc.
  - apply sync_write_state_mtval.
Qed.

Definition scalar_store_exception_delegatee_machine_runs := scalar_exception_delegatee_machine_runs false.
Definition sail_scalar_store_exception_machine_runs := sail_scalar_exception_machine_runs false.
Definition scalar_store_exception_machine_agrees := scalar_exception_machine_agrees false.
