(** * Clocked board dispatch of the base environment call (ECALL) *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv MachineRegisterEquiv MemComposition StoreBuffer
  ClockBridge PCBridge FenceEquiv PrivEquiv_MretSretMacro LrScEquiv WfiBoundary
  SeqMacroOutcome BoundaryOutcomeAgreement
  TrapEquivEntry TrapEquivSupervisor EcallEbreakEquiv EcallEbreakEquiv_TrapDispatch
  EcallEbreakEquiv_ActiveMacro IrqEquivTimerProfile IrqEquivUpdateFull SailIrqUpdate
  IrqEquivSourceMipBridge IrqEquivTrapBoundary SailBoardInputs SigEquiv
  BoardCurrentPcAlignment BoardTrapVectorModes BoardMstatusGvaPreservation
  BoardMstatusSdPreservation ScalarMstatusModePreservation ActualResetRHart
  ScalarAccessBoardInitialBare ScalarAccessBoardBoundary ScalarAccessBoardMisaProfile
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile
  ScalarAccessBoardFetchReplay ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessBoardSoftwareMip
  ScalarAccessBoardCachePostlude ScalarAccessBoardBoundaryComposition
  DirectTranslationBisim ScalarAccessDirectTranslationCache ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessMacroObservation ScalarAccessSampledNoIrq ScalarAccessUpdateMip
  ScalarAccessAlignedLoadFrameMacro ActiveOpImm ScalarAccessActiveLoad ScalarAccessRetiredMacro
  ScalarAccessTrappedMacro ScalarAccessTrapHandler ScalarAccessSupervisorTrap
  ScalarAccessMachineTrapState ScalarAccessSupervisorTrapState
  ScalarAccessOrdinaryTrapHandler ScalarAccessOrdinaryTrapBoardFrame
  ScalarAccessPmaRangeComposition.
From RocqVMProofs.SailEquiv Require FloatEquiv_CmpClass Sv39Equiv SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition ecall_exc (pm : PrivilegeMode) : Exception :=
  match pm with
  | PrivU => ExcECallU
  | PrivS => ExcECallS
  | PrivM => ExcECallM
  end.

Local Definition ecall_sail_type (pm : PrivilegeMode) : ST.ExceptionType :=
  ecall_type (sail_privilege_of pm).

Local Lemma ecall_code_range pm :
  0 <= exception_code (ecall_exc pm) < 64.
Proof. destruct pm; cbv [ecall_exc exception_code]; lia. Qed.

Local Lemma ecall_exception_code_bits pm :
  Sail.exceptionType_bits_forwards (ecall_sail_type pm) =
  Z_to_bv 6 (exception_code (ecall_exc pm)).
Proof. destruct pm; reflexivity. Qed.

Local Lemma ecall_delegate_bit pm med :
  Sail.bit_to_bool (@access_vec_dec 64 med
    (uint (Sail.exceptionType_bits_forwards (ecall_sail_type pm)))) =
  bv_bit med (Z.to_N (exception_code (ecall_exc pm))).
Proof.
  assert (Hidx : uint (Sail.exceptionType_bits_forwards (ecall_sail_type pm)) =
    Z.of_N (Z.to_N (exception_code (ecall_exc pm)))) by (destruct pm; reflexivity).
  rewrite Hidx, FloatEquiv_CmpClass.access_extract.
  unfold Sail.bit_to_bool, Sail.bool_bit_backwards.
  rewrite Sv39Equiv.Sv39Equiv.sail_one_test_bit.
  match goal with
  | |- (if ?b then true else false) = _ =>
      change ((if b then true else false) = b); destruct b; reflexivity
  end.
Qed.

Local Lemma ecall_delegatee_runs s pm med :
  let exc := ecall_exc pm in
  let delegated := (negb (bool_decide (pm = PrivM)) && bv_bit med (Z.to_N (exception_code exc)))%bool in
  ST.register_lookup sail_priv_reg s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s = med ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.exception_delegatee (ecall_sail_type pm) (sail_privilege_of pm))
    s (if delegated then ST.Supervisor else ST.Machine) s tr.
Proof.
  intros exc delegated Hpriv HS Hmed.
  unfold delegated, exc. destruct (decide (pm = PrivM)) as [->|Hnotm].
  - now apply exception_delegatee_machine_runs.
  - rewrite bool_decide_eq_false_2 by exact Hnotm. cbn [negb andb].
    rewrite <- (ecall_delegate_bit pm med).
    destruct (Ext_S_true_runs reject_effects s _ eq_refl HS) as [ts Hs].
    unfold Sail.exception_delegatee at 1.
    eapply bind_exists with (v := med) (s1 := s).
    + rewrite <- Hmed. eexists. econstructor; [reflexivity|constructor].
    + cbn beta zeta. eapply bind_exists with (v := false) (s1 := s).
      * now apply ScalarAccessTrapHandler.scalar_exception_virtual_false_runs with (pm := pm).
      * cbn beta zeta.
        destruct (Sail.bit_to_bool (@access_vec_dec 64 med
          (uint (Sail.exceptionType_bits_forwards (ecall_sail_type pm))))).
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

Local Lemma ecall_machine_trap_inner pm pc :
  Sail.trap_handler_inner ST.Machine (ST.Exception (ecall_ctx (sail_privilege_of pm))) pc =
  gen_sync_core (Z_to_bv 6 (exception_code (ecall_exc pm))) (MachineWord.zeros 64) pc (ecall_sail_type pm).
Proof.
  destruct pm; unfold Sail.trap_handler_inner, gen_sync_core, sync_write_fragment,
    ecall_ctx, ecall_sail_type, ecall_type;
  cbn [Sail.get_config_print_exception Sail.get_config_print_interrupt
       Sail.hartSupports Sail.currentlyEnabled Sail.prevent_reentrance
       Sail.generate_trap_event Sail.generate_event
       Sail.zicfilp_preserve_elp_on_trap Sail.reset_elp Sail.inVirtualPrivilege
       Sail.xtval_exception_value Sail.xtval_is_gva
       Instances.generic_neq Instances.generic_eq
       bool_decide decide_rel ST.Defs.bind0];
  reflexivity.
Qed.

Local Lemma ecall_supervisor_trap_inner pm pc :
  Sail.trap_handler_inner ST.Supervisor (ST.Exception (ecall_ctx (sail_privilege_of pm))) pc =
  ScalarAccessSupervisorTrap.gen_supervisor_sync_trap
    (Z_to_bv 6 (exception_code (ecall_exc pm))) (MachineWord.zeros 64) pc (ecall_sail_type pm).
Proof.
  destruct pm; unfold Sail.trap_handler_inner, ScalarAccessSupervisorTrap.gen_supervisor_sync_trap,
    ScalarAccessSupervisorTrap.supervisor_sync_write, ScalarAccessSupervisorTrap.supervisor_spp_action,
    ecall_ctx, ecall_sail_type, ecall_type;
  cbn [Sail.get_config_print_exception Sail.get_config_print_interrupt
       Sail.hartSupports Sail.currentlyEnabled Sail.prevent_reentrance
       Sail.generate_trap_event Sail.generate_event Sail.handle_trap_extension
       Sail.zicfilp_preserve_elp_on_trap Sail.reset_elp Sail.xtval_exception_value
       Sail.xtval_is_gva
       Instances.generic_neq Instances.generic_eq
       bool_decide decide_rel orb andb ST.Defs.bind0];
  reflexivity.
Qed.

Local Lemma ecall_exception_handler_runs s pm med pc dest :
  let exc := ecall_exc pm in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (pm = PrivM)) && bv_bit med (Z.to_N code))%bool in
  let vec := if delegated then ST.register_lookup sail_stvec_reg s
    else ST.register_lookup sail_mtvec_reg s in
  let post := if delegated
    then ScalarAccessSupervisorTrap.supervisor_sync_store_state s pm pc (Z_to_bv 6 code) (Z_to_bv 64 0)
    else sync_write_state s pc (Z_to_bv 6 code) (Z_to_bv 64 0) in
  ST.register_lookup sail_priv_reg s = sail_privilege_of pm ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s = med ->
  Sail.tvec_addr vec (Z_to_bv 64 code) = Some dest ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.exception_handler (sail_privilege_of pm) (ecall_ctx (sail_privilege_of pm)) pc)
    s dest post tr.
Proof.
  intros exc code delegated vec post Hpriv HS Hmed Hvec.
  assert (Hzero : MachineWord.zeros 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
  pose proof (ecall_code_range pm) as Hrange.
  rewrite <- (zero_extend6_64 code Hrange) in Hvec.
  destruct (ecall_delegatee_runs s pm med Hpriv HS Hmed) as (td & Hdelegate).
  fold exc code delegated in Hdelegate. unfold Sail.exception_handler.
  eapply bind_exists with (v := if delegated then ST.Supervisor else ST.Machine) (s1 := s).
  - exact (ex_intro _ td Hdelegate).
  - cbn beta zeta. cbn [Sail.get_config_print_exception].
    unfold vec, post in *. destruct delegated eqn:Hselected.
    + assert (Hnotm : pm <> PrivM).
      { intro Hmachine. unfold delegated in Hselected. now rewrite Hmachine in Hselected. }
      destruct (ScalarAccessSupervisorTrap.gen_supervisor_sync_trap_runs s pm pc dest
        (Z_to_bv 6 code) (MachineWord.zeros 64) (ecall_sail_type pm) Hnotm Hpriv HS Hvec) as (ti & Hinner).
      exists ti. rewrite <- Hzero. apply ScalarAccessSupervisorTrap.sail_supervisor_trap_handler_from_inner.
      now rewrite (ecall_supervisor_trap_inner pm pc).
    + destruct (gen_sync_core_run s pc dest (Z_to_bv 6 code) (MachineWord.zeros 64)
        (ecall_sail_type pm) Hvec) as (ti & Hinner).
      exists ti. rewrite <- Hzero. apply sail_machine_trap_handler_from_inner.
      now rewrite (ecall_machine_trap_inner pm pc).
Qed.

Local Lemma ecall_machine_trap_state h s code :
  let cs := hart_csr h in
  let htrap := apply_trap h false code (Z_to_bv 64 0) in
  R_hart h s ->
  0 <= code < 64 ->
  (negb (bool_decide (hart_priv h = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool = false ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  bv_bit (csr_mstatus cs) 39 = false ->
  bv_bit (csr_mstatus cs) 38 = false ->
  let s' := sync_write_state s (sail_pc s) (Z_to_bv 6 code) (Z_to_bv 64 0) in
  R_privilege htrap s' /\
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s' = csr_mstatus (hart_csr htrap) /\
  ST.register_lookup (ST.R_bitvector_64 ST.mcause) s' = csr_mcause (hart_csr htrap) /\
  ST.register_lookup (ST.R_bitvector_64 ST.mepc) s' = csr_mepc (hart_csr htrap) /\
  ST.register_lookup (ST.R_bitvector_64 ST.mtval) s' = csr_mtval (hart_csr htrap).
Proof.
  intros cs htrap Hrelation Hcode Hnondeleg Hlegal Hsd H39 H38 s'.
  pose proof (R_hart_machine_csrs h s Hrelation) as Hcs.
  pose proof (R_hart_privilege h s Hrelation) as Hpriv.
  pose proof (R_hart_pc h s Hrelation) as Hpc.
  assert (Hpriv_bits : Sail.privLevel_to_bits (sail_privilege_of (hart_priv h)) =
    priv_to_bv (hart_priv h)) by (destruct (hart_priv h); reflexivity).
  assert (Hvirt : Sail.privLevel_is_virtual (sail_privilege_of (hart_priv h)) = false)
    by (destruct (hart_priv h); reflexivity).
  assert (Hsd' := take_trap_mstatus_pre_preserves_sd (csr_mstatus cs) (hart_priv h) Hsd).
  unfold htrap, apply_trap, take_trap. fold cs. cbn beta zeta. rewrite Hnondeleg.
  cbn [hart_priv hart_csr bump_counters bump_counters_with set_counters
    csr_mstatus csr_mcause csr_mepc csr_mtval].
  unfold s'.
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

Local Lemma ecall_supervisor_trap_state h s code :
  let cs := hart_csr h in
  let htrap := apply_trap h false code (Z_to_bv 64 0) in
  R_hart h s ->
  0 <= code < 64 ->
  hart_priv h <> PrivM ->
  bv_bit (csr_medeleg cs) (Z.to_N code) = true ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  let s' := supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) (Z_to_bv 64 0) in
  R_privilege htrap s' /\
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s' = csr_mstatus (hart_csr htrap) /\
  ST.register_lookup (ST.R_bitvector_64 ST.scause) s' = csr_scause (hart_csr htrap) /\
  ST.register_lookup (ST.R_bitvector_64 ST.sepc) s' = csr_sepc (hart_csr htrap) /\
  ST.register_lookup (ST.R_bitvector_64 ST.stval) s' = csr_stval (hart_csr htrap).
Proof.
  intros cs htrap Hrelation Hcode Hnotm Hdeleg Hlegal Hsd s'.
  pose proof (R_hart_machine_csrs h s Hrelation) as Hcs.
  pose proof (R_hart_pc h s Hrelation) as Hpc.
  assert (Hselected : (negb (bool_decide (hart_priv h = PrivM)) &&
      bv_bit (csr_medeleg cs) (Z.to_N code))%bool = true).
  { rewrite bool_decide_eq_false_2 by exact Hnotm. exact Hdeleg. }
  assert (Hsd' := TrapEquivSupervisor.supervisor_trap_mstatus_preserves_sd (csr_mstatus cs) (hart_priv h) Hsd).
  unfold htrap, apply_trap, take_trap. fold cs. cbn beta zeta. rewrite Hselected.
  cbn [hart_priv hart_csr bump_counters bump_counters_with set_counters
    csr_mstatus csr_scause csr_sepc csr_stval].
  unfold s'.
  repeat match goal with |- _ /\ _ => split end.
  - unfold R_privilege, SailPostlude.sail_priv_reg, ClockBridge.sail_priv_reg.
    change (ST.register_lookup sail_priv_reg_eb
      (supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) (Z_to_bv 64 0)) = ST.Supervisor).
    unfold supervisor_sync_store_state; cbn beta zeta;
      repeat first [rewrite register_lookup_set_same
                   | rewrite register_lookup_set_other by reflexivity].
    reflexivity.
  - change (ST.register_lookup sail_mstatus_reg
      (supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) (Z_to_bv 64 0)) =
      mstatus_sync_sd (TrapEquivSupervisor.supervisor_trap_mstatus_pre (csr_mstatus cs) (hart_priv h))).
    unfold supervisor_sync_store_state; cbn beta zeta;
      repeat first [rewrite register_lookup_set_same
                   | rewrite register_lookup_set_other by reflexivity].
    unfold sail_mstatus_reg. rewrite (R_mc_mstatus _ _ Hcs).
    now rewrite ScalarAccessSupervisorTrap.supervisor_sync_status_agrees, Hsd'.
  - change (ST.register_lookup (ST.R_bitvector_64 ST.scause)
      (supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) (Z_to_bv 64 0)) =
      Z_to_bv 64 code).
    now rewrite ScalarAccessSupervisorTrap.supervisor_sync_scause, (zero_extend6_64 code Hcode).
  - change (ST.register_lookup (ST.R_bitvector_64 ST.sepc)
      (supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) (Z_to_bv 64 0)) =
      legalize_epc (hart_pc h)).
    unfold supervisor_sync_store_state; cbn beta zeta;
      repeat first [rewrite register_lookup_set_same
                   | rewrite register_lookup_set_other by reflexivity].
    rewrite Hlegal. symmetry. exact Hpc.
  - change (ST.register_lookup (ST.R_bitvector_64 ST.stval)
      (supervisor_sync_store_state s (hart_priv h) (sail_pc s) (Z_to_bv 6 code) (Z_to_bv 64 0)) =
      Z_to_bv 64 0).
    unfold supervisor_sync_store_state; cbn beta zeta;
      repeat first [rewrite register_lookup_set_same
                   | rewrite register_lookup_set_other by reflexivity].
    reflexivity.
Qed.

Local Lemma ecall_skip_register board mem s out r k trace :
  let handle := sail_scalar_physical_effects board in
  sail_run handle (SI.Next (SI.RegRead r None) k) (s, mem) tt (out, mem) trace ->
  exists tr, sail_run handle (k (ST.register_lookup r s)) (s, mem) tt (out, mem) tr.
Proof.
  intros handle Hrun.
  change (sail_run handle (SI.Next (SI.RegRead r None) k) (s, mem) tt (out, mem) trace) in Hrun.
  apply MemComposition.sail_run_inv in Hrun.
  cbn beta iota zeta in Hrun.
  destruct Hrun as (value & state & tr & _ & Hreg & Hrun).
  change (Some (ST.register_lookup r s, (s, mem)) = Some (value, state)) in Hreg.
  inversion Hreg; subst. now exists tr.
Qed.

Local Lemma ecall_fault_dispatch board mem s handler ctx info trace :
  let handle := sail_scalar_physical_effects board in
  sail_run handle (Sail.handle_exception ctx) (s, mem) tt (handler, mem) trace ->
  exists tdispatch, sail_run handle
    (ST.Defs.bind (Sail.transform_exception_context ctx info) (fun ctx' =>
      ST.Defs.bind (Sail.exception_handler (ST.register_lookup sail_priv_reg s) ctx' (sail_pc s))
        Sail.set_next_pc))
    (s, mem) tt (handler, mem) tdispatch.
Proof.
  intros handle Hrun.
  unfold Sail.handle_exception in Hrun.
  destruct (ecall_skip_register board mem s handler (ST.R_Privilege ST.cur_privilege) _ _ Hrun) as [tp Hnext].
  cbn beta in Hnext.
  destruct (ecall_skip_register board mem s handler (ST.R_bitvector_64 ST.PC) _ _ Hnext) as [tdispatch Hdispatch].
  exists tdispatch.
  rewrite transform_exception_context_no_h, MemComposition.bind_return.
  exact Hdispatch.
Qed.

Theorem scalar_sail_board_dispatch_reachable_ecall `{FloatOps}
    initial_ram disk sectors sys h s step_no txns raw tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  raw = sync_instruction_word MachineEcall ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hreach [[[Hboundary Hzero] Hmisa] Hreservation] Hwait Hnone -> Hreplay.
  pose proof (scalar_boundary_hart0 _ _ _ Hboundary) as Hlookup.
  unfold scalar_board_reset_sys in Hreach.
  pose proof (reachable_board_current_pc_legal board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys 0%nat h eq_refl Hreach Hlookup) as Hepc.
  pose proof (reachable_system_mstatus_sd_synced board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hsd.
  destruct (reachable_system_scalar_mstatus_mode_legal board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as [Hmpv _].
  pose proof (reachable_board_hart_gva_clear board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hgva.
  destruct (reachable_system_trap_vector_modes_supported board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as [HMvec HSvec].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { rewrite (scalar_board_misa_matches_platform sys h s Hboundary Hmisa). reflexivity. }
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware].
  set (cfg := board_to_platform_cfg board 0).
  set (irqs := derive_irqs board sys 0).
  set (mtime := clint_mtime (sys_clint sys)).
  set (ram := sys_ram sys).
  set (rom := sys_rom sys).
  set (s_irq := sail_mip_before_callback s).
  set (handle := sail_scalar_physical_effects board).
  set (mem := mkSailPhysicalMemory rom ram).
  set (bus := ram_bus_step (vb_ram_base board) (vb_ram_size board)).
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (exc := ecall_exc priv).
  set (code := exception_code exc).
  set (ctx := ecall_ctx (sail_privilege_of priv)).
  set (outcome := HTrap false code (Z_to_bv 64 0)).
  set (delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool).
  set (vec := if delegated then csr_stvec cs else csr_mtvec cs).
  set (target_priv := if delegated then ST.Supervisor else ST.Machine).
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (htrap := apply_trap h_read false code (Z_to_bv 64 0)).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram)).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  set (sampled := sample_retirement_state s_irq).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  pose proof (scalar_board_controls_through_irq_sample s) as Hsample_frame.
  assert (Hsample_cache : R_scalar_direct_translation_cache (hart_tlb h) sampled).
  { apply (scalar_direct_cache_lookup_frame (hart_tlb h) s); [|exact Hcache].
    unfold sampled. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  pose proof (scalar_board_fetch_replay_base_run sys h txns
    (sync_instruction_word MachineEcall) tlb ic Hreplay) as Hfetch_base.
  destruct Hreplay as [Htrace_success _].
  assert (Hsource_decode : decode32 (sync_instruction_word MachineEcall) = Some I_ECall) by reflexivity.
  rewrite Hsource_decode in Hfetch_base.
  destruct (Hfetch_base sampled Hsample Hsample_cache
    (scalar_board_sv39_controls_frame s sampled Hsample_frame Hcontrols))
    as (Hsource_fetch & Hbus & fetched & tf & Hfetch & Hfetched_cache & Hframe).
  assert (Hdecode : sail_run (with_registers reject_effects)
    (Sail.ext_decode (sync_instruction_word MachineEcall)) fetched (ST.ECALL tt) fetched []).
  { rewrite sail_decode_sync_instruction. constructor. }
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hdecode) as Hdecode_phys.
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  destruct (scalar_fetch_data_hart_frame h s_irq fetched body tlb ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & _ & Hbody_frame).
  assert (Hbody_lookup : forall r, r <> sail_tlb_reg -> r <> sail_nextpc_reg ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Htlb Hnext Hinc Hnot_mip. rewrite Hbody_frame by assumption.
    unfold s_irq. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
  { now rewrite Hbody_lookup by (reflexivity || discriminate). }
  assert (Hclock_body : Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) body) target_priv = ('b"0")).
  { rewrite Hbody_lookup by (reflexivity || discriminate).
    exact (proj1 (scalar_board_clock_filter_bits_clear s target_priv Hzero)). }
  assert (Hexec : exists texec, sail_run handle (Sail.execute (ST.ECALL tt))
    (body, mem) (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body)) (body, mem) texec).
  { pose proof (R_hart_privilege _ _ Hbody) as Hpriv.
    change (ST.register_lookup sail_priv_reg_eb body = sail_privilege_of priv) in Hpriv.
    destruct (sail_execute_ECALL_runs body (sail_privilege_of priv) Hpriv) as [te Hexec_reg].
    change (ST.register_lookup sail_pc_reg body) with (sail_pc body) in Hexec_reg.
    change (ST.register_lookup sail_priv_reg_eb body) with (ST.register_lookup sail_priv_reg body) in Hexec_reg.
    rewrite <- Hpriv in Hexec_reg at 1.
    unfold ctx.
    exists te. exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical _ _ _ _ _ _ _ _ Hexec_reg). }
  destruct Hexec as [texec Hexec].
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_base handle
    ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity)
    ltac:(intros; reflexivity)
    sampled mem fetched mem fetched mem body mem step_no (sync_instruction_word MachineEcall) (ST.ECALL tt)
    false td [] tf [] _ (outcome := ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body))
    Hdispatch Hreenter Hfetch Hdecode_phys Hlanding I Hexec)
    as (tb & Hactive).
  (* Now prove postlude for ECALL *)
  assert (Hpostlude : exists handler th,
    sail_run handle (Sail.handle_exception ctx) (body, mem) tt (handler, mem) th /\
    handler = put_sail_nextpc
      (if delegated then supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)
       else sync_write_state body (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0))
      (hart_pc htrap) /\
    ST.register_lookup SailPostlude.sail_hart_state_reg handler = ST.HART_ACTIVE tt /\
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg handler = None /\
    R_hart htrap (tick_clock_state (interrupt_try_step_state handler))).
  { assert (Hcode_range : 0 <= code < 64) by exact (ecall_code_range priv).
    pose proof (R_hart_machine_csrs h_read body Hbody) as Hmcsrs.
    pose proof (R_hart_supervisor_csrs h_read body Hbody) as Hscsrs.
    pose proof (R_hart_privilege h_read body Hbody) as Hpriv.
    change (ST.register_lookup sail_priv_reg body = sail_privilege_of priv) in Hpriv.
    pose proof (R_hart_active h_read body Hbody Hwait) as Hactive_body.
    pose proof (R_hart_no_trigger_index h_read body Hbody) as Htrigger_body.
    set (raw_handler := if delegated
      then supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)
      else sync_write_state body (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)).
    assert (Htvec : Sail.tvec_addr
      (if delegated then ST.register_lookup sail_stvec_reg body else ST.register_lookup sail_mtvec_reg body)
      (Z_to_bv 64 code) = Some (hart_pc htrap)).
    { assert (Htarget : hart_pc htrap = trap_vector_pc vec false code).
      { unfold htrap, apply_trap, take_trap, vec, delegated. cbn beta zeta.
        destruct (_ && _); reflexivity. }
      rewrite Htarget.
      assert (Hmode_vec : bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1).
      { unfold vec, delegated. destruct (_ && _);
        [now apply stvec_mode_supported_values | now apply mtvec_mode_supported_values]. }
      destruct delegated; unfold vec in *.
      - unfold sail_stvec_reg. rewrite (R_sc_stvec _ _ Hscsrs).
        destruct Hmode_vec as [Hd | Hv].
        + apply tvec_addr_sync_direct_agrees. now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
        + apply tvec_addr_sync_vectored_agrees.
          * now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
          * unfold code, exc. destruct priv; vm_compute; reflexivity.
      - unfold sail_mtvec_reg. rewrite (R_mc_mtvec _ _ Hmcsrs).
        destruct Hmode_vec as [Hd | Hv].
        + apply tvec_addr_sync_direct_agrees. now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
        + apply tvec_addr_sync_vectored_agrees.
          * now rewrite TrapEquivEntry.get_Mtvec_Mode_extract.
          * unfold code, exc. destruct priv; vm_compute; reflexivity. }
    destruct (ecall_exception_handler_runs body priv (csr_medeleg cs) (sail_pc body) (hart_pc htrap)
      Hpriv HS_body (R_mc_medeleg _ _ Hmcsrs) Htvec) as (th & Hhandler).
    pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ Hhandler) as Hphysical.
    destruct (scalar_handle_exception_from_handler board mem body raw_handler priv ctx
      (hart_pc htrap) th Hpriv Hphysical) as (trace & Hrun).
    exists (put_sail_nextpc raw_handler (hart_pc htrap)), trace.
    split; [exact Hrun|]. split; [reflexivity|].
    destruct delegated eqn:Hselection.
    - unfold raw_handler. unfold delegated in Hselection.
      apply andb_true_iff in Hselection as [Hnotm Hdeleg].
      apply negb_true_iff in Hnotm. apply bool_decide_eq_false_1 in Hnotm.
      destruct (ecall_supervisor_trap_state h_read body code Hbody Hcode_range Hnotm Hdeleg Hepc Hsd)
        as (HP & HMS & Hcause & Hepc' & Hval).
      split.
      { unfold put_sail_nextpc. rewrite register_lookup_set_other,
          supervisor_sync_store_state_frame by (reflexivity || discriminate). exact Hactive_body. }
      split.
      { unfold put_sail_nextpc. rewrite register_lookup_set_other,
          supervisor_sync_store_state_frame by (reflexivity || discriminate). exact Htrigger_body. }
      eapply (scalar_supervisor_trap_clock_R_hart h_read body _ code (Z_to_bv 64 0)
        Hbody Hwait Hnotm Hdeleg eq_refl HP HMS Hcause Hepc' Hval).
      unfold interrupt_try_step_state, put_sail_pc, put_sail_nextpc.
      rewrite !SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
      rewrite !register_lookup_set_other by reflexivity.
      assert (Hpriv_handler : ST.register_lookup sail_priv_reg
        (supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)) = ST.Supervisor).
      { unfold supervisor_sync_store_state, sail_priv_reg. cbn beta zeta. apply register_lookup_set_same. }
      change (Sail.counter_priv_filter_bit
        (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg)
          (supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)))
        (ST.register_lookup sail_priv_reg
          (supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0))) = ('b"0")).
      rewrite Hpriv_handler, supervisor_sync_store_state_frame by discriminate.
      exact Hclock_body.
    - unfold raw_handler.
      destruct (ecall_machine_trap_state h_read body code Hbody Hcode_range Hselection Hepc Hsd Hmpv Hgva)
        as (HP & HMS & Hcause & Hepc' & Hval).
      split.
      { unfold put_sail_nextpc. rewrite register_lookup_set_other, sync_write_state_frame
          by (reflexivity || discriminate). exact Hactive_body. }
      split.
      { unfold put_sail_nextpc. rewrite register_lookup_set_other, sync_write_state_frame
          by (reflexivity || discriminate). exact Htrigger_body. }
      eapply (scalar_machine_trap_clock_R_hart h_read body _ code (Z_to_bv 64 0)
        Hbody Hwait Hselection eq_refl HP HMS Hcause Hepc' Hval).
      unfold interrupt_try_step_state, put_sail_pc, put_sail_nextpc.
      rewrite !SailPostlude.sail_postlude_dispatch_lookup_other by reflexivity.
      rewrite !register_lookup_set_other by reflexivity.
      rewrite sync_write_state_frame by discriminate.
      change (Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) body)
        (ST.register_lookup sail_priv_reg_eb (sync_write_state body (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)))
        = ('b"0")).
      rewrite sync_write_state_priv. exact Hclock_body. }
  destruct Hpostlude as (handler & th & Hhandler & Hhandler_state & Hhandler_active & Htrigger & Hfinal).
  destruct (ecall_fault_dispatch board mem body handler ctx
    (active_base_instruction_info sampled (sync_instruction_word MachineEcall) (ST.ECALL tt) false) th Hhandler)
    as [thandler Hhandler_dispatch].
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hactive_irq.
  assert (Hmacro_and_trace : exists trace, sail_macro_step handle step_no false (fun _ => true)
    s mem false (tick_clock_state (interrupt_try_step_state handler)) mem trace).
  { destruct (sail_macro_active_trap_from_handler handle step_no false s mem s_irq mem
      body mem handler mem (ST.register_lookup sail_priv_reg body) ctx (sail_pc body)
      (active_base_instruction_info sampled (sync_instruction_word MachineEcall) (ST.ECALL tt) false) ti tb thandler
      (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hirq)
      Hactive_irq
      (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hactive)
      (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _) Hhandler_dispatch)
      Hhandler_active Htrigger) as [trace Hrun].
    exists trace. unfold sail_macro_step in *. now apply ScalarAccessRetiredMacro.scalar_run_register_handler. }
  destruct Hmacro_and_trace as [trace Hmacro].
  assert (Hsource_macro : hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation outcome txns) htrap ram).
  { assert (Htrap_empty : hart_sbuf htrap = []).
    { unfold htrap, apply_trap, take_trap. cbn beta zeta. destruct (negb _ && _); exact Hbuffer. }
    assert (Htrap_sbuf : set_sbuf htrap [] = htrap).
    { unfold set_sbuf. destruct htrap. cbn in Htrap_empty. subst. reflexivity. }
    rewrite <- Htrap_sbuf at 1.
    replace txns with (txns ++ map drain_txn (hart_sbuf htrap)) at 1
      by now rewrite Htrap_empty, app_nil_r.
    eapply LabeledMacro with (event := HBus txns) (h1 := htrap) (b1 := ram).
    - exact Hbuffer.
    - apply LabeledBoundaryBus.
      exact (@StepUsing_ECall _ translate_addr_direct (HartOutcome * HartEvent)%type
        (fun result event => (result, event)) cfg irqs mtime h txns 4
        (sync_instruction_word MachineEcall) tlb ic Hwait Hnone Hsource_fetch).
    - exact Hbus.
    - rewrite Htrap_empty. constructor. }
  set (final := tick_clock_state (interrupt_try_step_state handler)) in *.
  assert (Hbody_dev : R_sail_board_devices sys body).
  { destruct Hdev as [[Hmsip Hcmp Htime] Hsig]. constructor.
    - constructor; rewrite Hbody_lookup by (reflexivity || discriminate); assumption.
    - unfold R_sail_sig in *. now rewrite !Hbody_lookup by (reflexivity || discriminate). }
  destruct (scalar_address_trap_board_frame sys htrap ram body priv code (Z_to_bv 64 0) (hart_pc htrap)
    delegated Hbody_dev) as (Hdevices_final & Hcontrols_final' & Hcache_final' & Hmip_final').
  change (handler = put_sail_nextpc
    (if delegated then supervisor_sync_store_state body priv (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)
      else sync_write_state body (sail_pc body) (Z_to_bv 6 code) (Z_to_bv 64 0)) (hart_pc htrap))
    in Hhandler_state.
  rewrite <- Hhandler_state in Hdevices_final, Hcontrols_final', Hcache_final', Hmip_final'.
  fold final in Hdevices_final, Hcontrols_final', Hcache_final', Hmip_final'.
  assert (Hcontrols_final : scalar_board_controls_preserved s final).
  { intros r Hin. rewrite (Hcontrols_final' r Hin). unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hbody_lookup; (reflexivity || discriminate). }
  assert (Hrequests : scalar_ram_macro_requests board txns).
  { eapply scalar_successful_ram_transactions_routable; [exact Htrace_success | exact Hbus]. }
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final).
  { exact (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000
      (scalar_sail_board_ram_trace_routes _) sys h htrap
      (mkHartMacroObservation outcome txns) ram Hsingle Hhart0 Hrequests Hsource_macro). }
  assert (Hmip_final : scalar_mip_software_frame (hart_csr htrap) final).
  { apply (scalar_software_mip_frame_congr cs _ s_irq final); [| | |].
    - unfold htrap, apply_trap, take_trap, delegated. cbn beta zeta.
      destruct (_ && _); reflexivity.
    - unfold htrap, apply_trap, take_trap, delegated. cbn beta zeta.
      destruct (_ && _); reflexivity.
    - rewrite Hmip_final'. unfold sail_mip_raw.
      rewrite Hbody_frame by (reflexivity || discriminate).
      unfold s_irq. now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hcache_final : R_scalar_direct_translation_cache (hart_tlb htrap) final).
  { assert (Htlb_eq : hart_tlb htrap = tlb).
    { unfold htrap, apply_trap, take_trap. cbn beta zeta.
      destruct (_ && _); reflexivity. }
    rewrite Htlb_eq.
    apply (scalar_direct_cache_lookup_frame tlb body); [exact Hcache_final' |].
    apply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hround : scalar_board_macro_execution board step_no sys h s sys_final htrap final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s htrap final ram
      trace Hschedule Hmacro (R_hart_sbuf_nil _ _ Hfinal) Hfinal Hdevices_final Hcache_final
      Hcontrols_final Hmip_final). }
  assert (Hreserve : ST.register_lookup sail_reservation_addr_reg final =
    ST.register_lookup sail_reservation_addr_reg s).
  { unfold final. rewrite Hhandler_state, scalar_trap_macro_lookup_other by reflexivity.
    destruct delegated;
      first [rewrite supervisor_sync_store_state_frame by discriminate |
             rewrite sync_write_state_frame by discriminate];
      apply Hbody_lookup; reflexivity || discriminate. }
  eexists _, _, final. split.
  - exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hround Hcontrols_final).
  - split.
    + apply R_wfi_boundary_active. unfold htrap, apply_trap. destruct (take_trap _ _ _ _ _ _) as [[? ?] ?].
      reflexivity.
    + unfold R_sail_reservation in *. rewrite Hreserve, Hreservation.
      unfold htrap, apply_trap. destruct (take_trap _ _ _ _ _ _) as [[? ?] ?]. reflexivity.
Qed.
