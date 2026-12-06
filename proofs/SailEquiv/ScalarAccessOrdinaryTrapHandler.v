(** * Synchronous exception delivery with architectural trap values *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate PCBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv TrapEquivEntry TrapEquivSupervisor EcallEbreakEquiv
  EcallEbreakEquiv_TrapDispatch IrqEquivTimerProfile IrqEquivTrapBoundary
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition ScalarAccessTrapHandler
  ScalarAccessSupervisorTrap BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require FloatEquiv_CmpClass Sv39Equiv.

Import ListNotations.
Open Scope Z_scope.

Inductive scalar_address_exception : Exception -> ST.ExceptionType -> Prop :=
| ScalarAddressMisalignedFetch : scalar_address_exception ExcInstrAddrMisaligned (ST.E_Fetch_Addr_Align tt)
| ScalarAccessFetch : scalar_address_exception ExcInstrAccessFault (ST.E_Fetch_Access_Fault tt)
| ScalarPageFetch : scalar_address_exception ExcInstrPageFault (ST.E_Fetch_Page_Fault tt)
| ScalarAccessLoad : scalar_address_exception ExcLoadAccessFault (ST.E_Load_Access_Fault tt)
| ScalarPageLoad : scalar_address_exception ExcLoadPageFault (ST.E_Load_Page_Fault tt)
| ScalarAccessStore : scalar_address_exception ExcStoreAccessFault (ST.E_SAMO_Access_Fault tt)
| ScalarPageStore : scalar_address_exception ExcStorePageFault (ST.E_SAMO_Page_Fault tt)
| ScalarIllegalInstr : scalar_address_exception ExcIllegalInstr (ST.E_Illegal_Instr tt)
| ScalarSoftwareBreakpoint : scalar_address_exception ExcBreakpoint (ST.E_Breakpoint ST.Brk_Software).

Definition scalar_address_exception_context (exception : ST.ExceptionType) (addr : word64) :
    ST.ExceptionContext :=
  Sail.make_exception_context exception addr false None.

Lemma scalar_illegal_instr_exception_context (raw : word32) :
  Sail.make_instr_exception_context (ST.E_Illegal_Instr tt) (@Sail.zero_extend' 32 64 raw) =
  scalar_address_exception_context (ST.E_Illegal_Instr tt) (zext64 raw).
Proof. reflexivity. Qed.

Lemma scalar_illegal_instr_writes_xtval (raw : word64) :
  Sail.xtval_exception_value (ST.E_Illegal_Instr tt) raw = Some raw.
Proof. reflexivity. Qed.

Lemma scalar_address_exception_code exc exception :
  scalar_address_exception exc exception ->
  Sail.exceptionType_bits_forwards exception = Z_to_bv 6 (exception_code exc).
Proof. destruct 1; reflexivity. Qed.

Lemma scalar_address_exception_code_range exc exception :
  scalar_address_exception exc exception -> 0 <= exception_code exc < 64.
Proof. destruct 1; cbn [exception_code]; lia. Qed.

Lemma scalar_address_exception_outcome exc exception addr :
  scalar_address_exception exc exception ->
  sail_exception_outcome (scalar_address_exception_context exception addr) =
    HTrap false (exception_code exc) addr.
Proof. destruct 1; reflexivity. Qed.

Local Lemma scalar_address_exception_delegate_bit exc exception med :
  scalar_address_exception exc exception ->
  Sail.bit_to_bool (@access_vec_dec 64 med (uint (Sail.exceptionType_bits_forwards exception))) =
    bv_bit med (Z.to_N (exception_code exc)).
Proof.
  intro Htype.
  assert (Hidx : uint (Sail.exceptionType_bits_forwards exception) =
    Z.of_N (Z.to_N (exception_code exc))) by (destruct Htype; reflexivity).
  rewrite Hidx, FloatEquiv_CmpClass.access_extract.
  unfold Sail.bit_to_bool, Sail.bool_bit_backwards.
  rewrite Sv39Equiv.Sv39Equiv.sail_one_test_bit.
  match goal with
  | |- (if ?b then true else false) = _ =>
      change ((if b then true else false) = b); destruct b; reflexivity
  end.
Qed.

Lemma scalar_address_delegatee_runs s pm med exc exception :
  let delegated := (negb (bool_decide (pm = PrivM)) && bv_bit med (Z.to_N (exception_code exc)))%bool in
  scalar_address_exception exc exception ->
  ST.register_lookup sail_priv_reg s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s = med ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.exception_delegatee exception (sail_privilege_of pm))
    s (if delegated then ST.Supervisor else ST.Machine) s tr.
Proof.
  intros delegated Hkind Hpriv HS Hmed.
  unfold delegated. destruct (decide (pm = PrivM)) as [->|Hnotm].
  - now apply exception_delegatee_machine_runs.
  - rewrite bool_decide_eq_false_2 by exact Hnotm. cbn [negb andb].
    rewrite <- (scalar_address_exception_delegate_bit _ _ med Hkind).
    destruct (Ext_S_true_runs reject_effects s _ eq_refl HS) as [ts Hs].
    unfold Sail.exception_delegatee at 1.
    eapply bind_exists with (v := med) (s1 := s).
    + rewrite <- Hmed. eexists. econstructor; [reflexivity|constructor].
    + cbn beta zeta. eapply bind_exists with (v := false) (s1 := s).
      * now apply ScalarAccessTrapHandler.scalar_exception_virtual_false_runs with (pm := pm).
      * cbn beta zeta.
        destruct (Sail.bit_to_bool (@access_vec_dec 64 med
          (uint (Sail.exceptionType_bits_forwards exception)))).
        -- eapply bind_exists with (v := true) (s1 := s).
           ++ unfold ST.Defs.and_boolM. eapply bind_exists with (v := true) (s1 := s).
              ** now exists ts.
              ** cbn beta zeta. apply return_runs.
           ++ cbn beta zeta. rewrite SailIrqUpdate.H_false.
              destruct pm; [apply return_runs | apply return_runs | contradiction].
        -- eapply bind_exists with (v := false) (s1 := s).
           ++ unfold ST.Defs.and_boolM. eapply bind_exists with (v := true) (s1 := s).
              ** now exists ts.
              ** cbn beta zeta. apply return_runs.
           ++ cbn beta zeta. destruct pm; apply return_runs.
Qed.

Local Lemma scalar_address_machine_trap_inner exc exception addr pc :
  scalar_address_exception exc exception ->
  Sail.trap_handler_inner ST.Machine (ST.Exception (scalar_address_exception_context exception addr)) pc =
    gen_sync_core (Z_to_bv 6 (exception_code exc)) addr pc exception.
Proof.
  destruct 1; unfold Sail.trap_handler_inner, gen_sync_core, sync_write_fragment,
    scalar_address_exception_context, Sail.make_exception_context.
  all: cbn [Sail.get_config_print_exception Sail.get_config_print_interrupt
       Sail.hartSupports Sail.currentlyEnabled Sail.prevent_reentrance
       Sail.generate_trap_event Sail.generate_event
       Sail.zicfilp_preserve_elp_on_trap Sail.reset_elp Sail.inVirtualPrivilege
       Sail.privLevel_is_virtual Sail.xtval_exception_value Sail.xtval_is_gva
       Sail.misaligned_fetch_writes_xtval Sail.fetch_access_fault_writes_xtval
       Sail.fetch_page_fault_writes_xtval Sail.samo_access_fault_writes_xtval
       Sail.samo_page_fault_writes_xtval Sail.load_access_fault_writes_xtval
       Sail.load_page_fault_writes_xtval Sail.illegal_instruction_writes_xtval
       Sail.software_breakpoint_writes_xtval
       Instances.generic_neq Instances.generic_eq
       bool_decide decide_rel ST.Defs.bind0].
  all: reflexivity.
Qed.

Local Lemma scalar_address_supervisor_trap_inner exc exception addr pc :
  scalar_address_exception exc exception ->
  Sail.trap_handler_inner ST.Supervisor (ST.Exception (scalar_address_exception_context exception addr)) pc =
    ScalarAccessSupervisorTrap.gen_supervisor_sync_trap (Z_to_bv 6 (exception_code exc)) addr pc exception.
Proof.
  destruct 1; unfold Sail.trap_handler_inner, ScalarAccessSupervisorTrap.gen_supervisor_sync_trap,
    ScalarAccessSupervisorTrap.supervisor_sync_write, ScalarAccessSupervisorTrap.supervisor_spp_action,
    scalar_address_exception_context, Sail.make_exception_context.
  all: cbn [Sail.get_config_print_exception Sail.get_config_print_interrupt
       Sail.hartSupports Sail.currentlyEnabled Sail.prevent_reentrance
       Sail.generate_trap_event Sail.generate_event Sail.handle_trap_extension
       Sail.zicfilp_preserve_elp_on_trap Sail.reset_elp Sail.xtval_exception_value
       Sail.xtval_is_gva Sail.misaligned_fetch_writes_xtval Sail.fetch_access_fault_writes_xtval
       Sail.fetch_page_fault_writes_xtval Sail.samo_access_fault_writes_xtval
       Sail.samo_page_fault_writes_xtval Sail.load_access_fault_writes_xtval
       Sail.load_page_fault_writes_xtval Sail.illegal_instruction_writes_xtval
       Sail.software_breakpoint_writes_xtval
       Instances.generic_neq Instances.generic_eq
       bool_decide decide_rel orb andb ST.Defs.bind0].
  all: reflexivity.
Qed.

Lemma scalar_address_exception_handler_runs s pm med exc exception addr pc dest :
  let code := exception_code exc in
  let delegated := (negb (bool_decide (pm = PrivM)) && bv_bit med (Z.to_N code))%bool in
  let vec := if delegated then ST.register_lookup sail_stvec_reg s
    else ST.register_lookup sail_mtvec_reg s in
  let post := if delegated
    then ScalarAccessSupervisorTrap.supervisor_sync_store_state s pm pc (Z_to_bv 6 code) addr
    else sync_write_state s pc (Z_to_bv 6 code) addr in
  scalar_address_exception exc exception ->
  ST.register_lookup sail_priv_reg s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s = med ->
  Sail.tvec_addr vec (Z_to_bv 64 code) = Some dest ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.exception_handler (sail_privilege_of pm) (scalar_address_exception_context exception addr) pc)
    s dest post tr.
Proof.
  intros code delegated vec post Hkind Hpriv HS Hmed Hvec.
  pose proof (scalar_address_exception_code_range _ _ Hkind) as Hrange.
  rewrite <- (zero_extend6_64 code Hrange) in Hvec.
  destruct (scalar_address_delegatee_runs s pm med exc exception Hkind Hpriv HS Hmed) as (td & Hdelegate).
  fold delegated in Hdelegate. unfold Sail.exception_handler.
  eapply bind_exists with (v := if delegated then ST.Supervisor else ST.Machine) (s1 := s).
  - exact (ex_intro _ td Hdelegate).
  - cbn beta zeta. cbn [Sail.get_config_print_exception].
    unfold vec, post in *. destruct delegated eqn:Hselected.
    + assert (Hnotm : pm <> PrivM).
      { intro Hmachine. unfold delegated in Hselected. now rewrite Hmachine in Hselected. }
      destruct (ScalarAccessSupervisorTrap.gen_supervisor_sync_trap_runs s pm pc dest
        (Z_to_bv 6 code) addr exception Hnotm Hpriv HS Hvec) as (ti & Hinner).
      exists ti. apply ScalarAccessSupervisorTrap.sail_supervisor_trap_handler_from_inner.
      now rewrite (scalar_address_supervisor_trap_inner _ _ _ _ Hkind).
    + destruct (gen_sync_core_run s pc dest (Z_to_bv 6 code) addr exception Hvec) as (ti & Hinner).
      exists ti. apply sail_machine_trap_handler_from_inner.
      now rewrite (scalar_address_machine_trap_inner _ _ _ _ Hkind).
Qed.

Lemma scalar_handle_exception_from_handler board mem s handler pm ctx dest trace :
  ST.register_lookup sail_priv_reg s = sail_privilege_of pm ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.exception_handler (sail_privilege_of pm) ctx (sail_pc s))
    (s, mem) dest (handler, mem) trace ->
  exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.handle_exception ctx) (s, mem) tt (put_sail_nextpc handler dest, mem) tr.
Proof.
  intros Hpriv Hhandler. unfold Sail.handle_exception.
  eexists. eapply SailRunNext with (v := sail_privilege_of pm).
  - rewrite <- Hpriv. reflexivity.
  - cbn beta. eapply SailRunNext with (v := sail_pc s); [reflexivity|]. cbn beta.
    eapply sail_run_bind; [exact Hhandler|].
    unfold Sail.set_next_pc. econstructor; [reflexivity|constructor].
Qed.
