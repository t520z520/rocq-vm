(** * Derive atomic address alignment from actual generated retirement *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  BoundaryOutcomeAgreement SailPhysicalBus SailScalarPhysicalBus ClockBridge
  HartStateEquiv MachineRegisterEquiv IrqEquivTimerProfile PmpEquiv
  ScalarAccessPointerMask ScalarAccessBoardControls ScalarAccessBoardTranslationProfile
  ScalarAccessOrdinaryTrapHandler ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaRetiredExecutionTrap
  ScalarAccessLrScRawDecode ScalarAccessAtomicDecodeOpcode ScalarAccessBoardLrScMisaligned
  ScalarAccessAmoEncoding ScalarAccessAmoDecodeComplete ScalarAccessAmoSailDecode ScalarAccessAmoMisaligned
  ScalarAccessBoardPagedAmoExecute AmoEquivRam.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_typed_base_retirement sys s step_no waiting final final_mem trace info :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace /\
  sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) waiting trace HRetired /\
  sail_macro_observation handle step_no false initial s (board_memory sys) waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) /\
  ST.instr_info_compressed info = false.

Local Lemma scalar_exact_board_typed_atomic_retirement_aligned `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info raw insn acc aw rs1 :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_typed_base_retirement sys s step_no waiting final final_mem trace info ->
  ST.instr_info_instbits info = raw ->
  Sail.ext_decode raw = ST.returnM insn ->
  (forall h' body,
    R_hart h' body ->
    hart_scalar_paging_profile h' ->
    hart_satp_mode_legal h' ->
    scalar_mstatus_mode_legal (csr_mstatus (hart_csr h')) ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true ->
    scalar_pmm_disabled body (effective_priv (hart_csr h') (hart_priv h') acc) ->
    is_aligned (read_xreg h' rs1) (atomic_width_to_access aw) = false ->
    exists privilege context pc trace_body,
      sail_run handle (Sail.execute insn) (body, board_memory sys)
        (ST.Trap (privilege, context, pc)) (body, board_memory sys) trace_body) ->
  is_aligned (read_xreg h rs1) (atomic_width_to_access aw) = true.
Proof.
  intros (Hinvariant & Hmachine) (Hrun & Hretired & Htyped & Hcompressed) Hbits Hdecode Hbody_trap.
  destruct (is_aligned (read_xreg h rs1) (atomic_width_to_access aw)) eqn:Halign; [reflexivity|].
  exfalso.
  pose proof Hinvariant as (Hreach & _ & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & _ & _ & _ & _ & _ & _ & Hpmm).
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa) in Hmisa.
  rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary))) in Hmisa.
  apply (scalar_exact_board_typed_base_retirement_excludes_execution_trap
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info raw insn
    Hinvariant Hrun Hretired Htyped Hcompressed Hbits Hdecode).
  intros tlb body Hbody Hcontrols.
  set (view := set_tlb h tlb) in Hbody.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg body)) ('b"1") = true).
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hbody)).
    change (@eq_vec 1 (Sail._get_Misa_S (csr_misa (hart_csr h))) ('b"1") = true).
    rewrite Hmisa. reflexivity. }
  set (eff := effective_priv (hart_csr h) (hart_priv h) acc).
  pose proof (scalar_board_controls_frame_pmm s body eff Hcontrols (Hpmm eff (fun _ => Hmachine))) as Hmask.
  destruct (Hbody_trap view body Hbody Hpaging Hsatp Hstatus HS Hmask Halign)
    as (privilege & context & pc & trace_body & Hfault).
  exists privilege, context, pc, (body, board_memory sys), trace_body. exact Hfault.
Qed.

Theorem scalar_exact_board_typed_lr_retirement_aligned `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info aw aq rl rd rs1 :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_typed_base_retirement sys s step_no waiting final final_mem trace info ->
  decode32 (ST.instr_info_instbits info) = Some (I_LR aw aq rl rd rs1) ->
  is_aligned (read_xreg h rs1) (atomic_width_to_access aw) = true.
Proof.
  intros Hboard Htyped Hdecoded.
  pose proof (scalar_decoded_lr_opcode _ _ _ _ _ _ Hdecoded) as Hop.
  pose proof (scalar_decoded_lr_sail_decode _ _ _ _ _ _ Hop Hdecoded) as Hdecode.
  apply (scalar_exact_board_typed_atomic_retirement_aligned initial_ram disk sectors sys h s
    step_no waiting final final_mem trace info (ST.instr_info_instbits info)
    _ AccLoad aw rs1 Hboard Htyped eq_refl Hdecode).
  intros view body Hbody Hpaging Hsatp Hstatus HS Hmask Halign.
  destruct (sail_board_lr_misaligned_body_from_profile board view body (board_memory sys)
    aw aq rl rs1 rd Hbody Hpaging Hsatp Hstatus HS Hmask Halign) as (t_trap & Htrap).
  do 4 eexists. exact Htrap.
Qed.

Theorem scalar_exact_board_typed_sc_retirement_aligned `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info aw aq rl rd rs1 rs2 :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_typed_base_retirement sys s step_no waiting final final_mem trace info ->
  decode32 (ST.instr_info_instbits info) = Some (I_SC aw aq rl rd rs1 rs2) ->
  is_aligned (read_xreg h rs1) (atomic_width_to_access aw) = true.
Proof.
  intros Hboard Htyped Hdecoded.
  pose proof (scalar_decoded_sc_opcode _ _ _ _ _ _ _ Hdecoded) as Hop.
  pose proof (scalar_decoded_sc_sail_decode _ _ _ _ _ _ _ Hop Hdecoded) as Hdecode.
  apply (scalar_exact_board_typed_atomic_retirement_aligned initial_ram disk sectors sys h s
    step_no waiting final final_mem trace info (ST.instr_info_instbits info)
    _ AccStore aw rs1 Hboard Htyped eq_refl Hdecode).
  intros view body Hbody Hpaging Hsatp Hstatus HS Hmask Halign.
  destruct (sail_board_sc_misaligned_body_from_profile board view body (board_memory sys)
    aw aq rl rs1 rs2 rd Hbody Hpaging Hsatp Hstatus HS Hmask Halign) as (t_trap & Htrap).
  do 4 eexists. exact Htrap.
Qed.

Theorem scalar_exact_board_typed_amo_retirement_aligned `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info aw op aq rl rd rs1 rs2 :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_typed_base_retirement sys s step_no waiting final final_mem trace info ->
  decode32 (ST.instr_info_instbits info) = Some (I_AMO aw op aq rl rd rs1 rs2) ->
  is_aligned (read_xreg h rs1) (atomic_width_to_access aw) = true.
Proof.
  intros Hboard Htyped Hdecoded.
  pose proof (scalar_decoded_amo_is_symbolic _ aw op aq rl rd rs1 rs2 Hdecoded) as Hraw.
  pose proof (sail_decode_amo_symbolic aw op aq rl rs1 rs2 rd) as Hdecode.
  apply (scalar_exact_board_typed_atomic_retirement_aligned initial_ram disk sectors sys h s
    step_no waiting final final_mem trace info (scalar_amo_word aw op aq rl rs1 rs2 rd)
    _ AccAMO aw rs1 Hboard Htyped Hraw Hdecode).
  intros view body Hbody Hpaging Hsatp Hstatus HS Hmask Halign.
  set (eff := effective_priv (hart_csr view) (hart_priv view) AccAMO).
  pose proof (scalar_paging_registers_from_hart view body eff Hbody Hpaging Hsatp) as Hpaging_body.
  destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as (Hmpv & Hmpp).
  pose (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (sail_board_amo_setup_from_profile board view body (board_memory sys)
    (sail_amoop_of_vm op) aq rl rs1 aw
    (rh_xregs _ _ Hbody) (R_mc_mstatus _ _ (rh_machine_csrs _ _ Hbody))
    (rh_privilege _ _ Hbody) Hmpv Hmpp HS Hmask Hpaging_body)
    as (tinfo & taddr & tpriv & Hinfo & Haddr & Hpriv_read).
  assert (Hgva : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. cbn beta iota zeta. destruct eff; reflexivity. }
  destruct (scalar_sail_board_execute_amo_misaligned board body (board_memory sys)
    op aq rl rs1 rs2 rd aw ai (read_xreg view rs1) tinfo taddr
    Halign Hgva Hinfo Haddr) as (t_priv & t_fault & Htrap).
  destruct aw; do 4 eexists; exact Htrap.
Qed.
