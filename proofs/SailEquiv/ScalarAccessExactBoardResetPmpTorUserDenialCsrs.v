(** * Cold reset reaches actual User PMP CSR denial *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  EcallEbreakEquiv SailRunDeterminism SailPhysicalBus SailScalarPhysicalBus MacroSchedule SailBoardInputs BareFetch PCBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv TrapEquivEntry TrapEquivSupervisor PrivEquiv_MretSret
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaUpperSchedule ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardResetAuipc ScalarAccessExactBoardResetPmpTorSetup
  ScalarAccessExactBoardPmpTorPreludePhases ScalarAccessExactBoardPmpTorPreludePath
  ScalarAccessExactBoardResetPmpTorPrelude ScalarAccessExactBoardPmpTorUserTail ScalarAccessExactBoardMretEndpointFrame
  ScalarAccessExactBoardPmpDenialCsrs
  ScalarAccessExactBoardPmpCsrWithMretReplay ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Ltac solve_tor_control := unfold scalar_tor_pre_mret_controls; simpl; tauto.

Theorem scalar_exact_board_reset_pmp_tor_user_denial_csrs ram disk sectors ia ic ie ir id :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let reset := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let iu := sail_board_macro_input 0x80000000 sys 0 false in
  input_tick ia = (fun _ => true) ->
  input_tick ic = (fun _ => true) ->
  input_tick ie = (fun _ => true) ->
  input_exit_wait ir = false ->
  input_tick ir = (fun _ => true) ->
  input_tick id = (fun _ => true) ->
  ram_word32 ram (hart_pc scalar_board_reset_hart) = scalar_reset_auipc_word_for true ->
  ram_word32 ram (Z_to_bv 64 0x80000004) = scalar_tor_prelude_word TorPreludeAddress ->
  ram_word32 ram (Z_to_bv 64 0x80000008) = scalar_tor_prelude_word TorPreludeConfig ->
  ram_word32 ram (Z_to_bv 64 0x8000000c) = scalar_tor_prelude_word TorPreludeTarget ->
  ram_word32 ram (Z_to_bv 64 0x80000010) = Z_to_bv 32 0x30200073 ->
  ram_word32 ram scalar_reset_pmp_user_entry = scalar_reset_pmp_denied_word ->
  exists after_u after_a after_c machine user trapped tu tr td,
    sail_macro_step handle (input_step_no iu) (input_exit_wait iu) (input_tick iu)
      reset mem false after_u mem tu /\
    scalar_exact_board_observed_upper_input iu reset mem /\
    scalar_pmp_slot16_round_safe 0x80000000 iu reset mem /\
    scalar_tor_exact_prelude_round TorPreludeAddress ia after_u mem after_a /\
    scalar_tor_exact_prelude_round TorPreludeConfig ic after_a mem after_c /\
    scalar_tor_exact_prelude_round TorPreludeTarget ie after_c mem machine /\
    scalar_exact_board_mret_round_phases ir machine mem /\
    sail_macro_step handle (input_step_no ir) (input_exit_wait ir) (input_tick ir)
      machine mem false user mem tr /\
    ST.register_lookup sail_priv_reg user = ST.User /\
    sail_pc user = scalar_reset_pmp_user_entry /\
    scalar_exact_board_privilege_denied_pmp_bare_round_phases id user mem /\
    sail_macro_step handle (input_step_no id) (input_exit_wait id) (input_tick id)
      user mem false trapped mem td /\
    sail_pc trapped = Z_to_bv 64 0 /\
    ST.register_lookup sail_minstret_reg trapped = ST.register_lookup sail_minstret_reg user /\
    ST.register_lookup (ST.R_Privilege ST.cur_privilege) trapped = ST.Machine /\
    ST.register_lookup EcallEbreakEquiv.sail_mepc_reg trapped = scalar_reset_pmp_user_entry /\
    ST.register_lookup EcallEbreakEquiv.sail_mcause_reg trapped = Z_to_bv 64 (exception_code ExcIllegalInstr) /\
    ST.register_lookup EcallEbreakEquiv.sail_mtval_reg trapped = zext64 scalar_reset_pmp_denied_word.
Proof.
  intros board handle sys reset mem iu Hta Htc Hte Her Htr Htd Hwu Hwa Hwc Hwe Hwr Hwd.
  destruct (scalar_exact_board_reset_pmp_tor_prelude ram disk sectors ia ic ie
    Hta Htc Hte Hwu Hwa Hwc Hwe)
    as (after_u & after_a & after_c & machine & tu & csf & Hu & Hob & Hsafe & Ha & Hc & He
      & Hready & Hpc & Hepc & Hframe & Hsatp_eq & Hsatpm & Hpmpm & Hpmpu).
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors ltac:(lia))
    as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys scalar_board_reset_hart reset) in Hboundary.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (R_hart_machine_csrs _ _ Hhart) as Hmc.
  pose proof (R_hart_supervisor_csrs _ _ Hhart) as Hsc.
  assert (Hstatus : ST.register_lookup mstatus_reg machine = csr_mstatus init_csr_state).
  { change (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) machine =
      csr_mstatus init_csr_state).
    rewrite Hframe by solve_tor_control. exact (R_mc_mstatus _ _ Hmc). }
  assert (Hmisa : ST.register_lookup SailPostlude.sail_misa_reg machine = csr_misa init_csr_state).
  { change (ST.register_lookup (ST.R_bitvector_64 ST.misa) machine = csr_misa init_csr_state).
    rewrite Hframe by solve_tor_control. exact (R_mc_misa _ _ Hmc). }
  assert (Hsatp : ST.register_lookup (ST.R_bitvector_64 ST.satp) machine = csr_satp csf).
  { rewrite Hframe by solve_tor_control. rewrite Hsatp_eq. exact (R_sc_satp _ _ Hsc). }
  assert (Hmed : ST.register_lookup (ST.R_bitvector_64 ST.medeleg) machine = csr_medeleg init_csr_state).
  { rewrite Hframe by solve_tor_control. exact (R_mc_medeleg _ _ Hmc). }
  assert (Hmtvec : ST.register_lookup sail_mtvec_reg machine = csr_mtvec init_csr_state).
  { change (ST.register_lookup (ST.R_bitvector_64 ST.mtvec) machine = csr_mtvec init_csr_state).
    rewrite Hframe by solve_tor_control. exact (R_mc_mtvec _ _ Hmc). }
  assert (Hvec : Sail.tvec_addr
    (if bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) machine)
      (Z.to_N (exception_code ExcIllegalInstr))
     then ST.register_lookup sail_stvec_reg machine else ST.register_lookup sail_mtvec_reg machine)
    (Z_to_bv 64 (exception_code ExcIllegalInstr)) = Some (Z_to_bv 64 0)).
  { rewrite Hmed, Hmtvec. reflexivity. }
  destruct (scalar_exact_board_tor_mret_user_denial_with_pc_and_vector csf ir id machine (sys_rom sys) ram
    (Z_to_bv 64 0) Her Htr Htd Hready Hpc Hepc
    ltac:(rewrite Hstatus; apply bv_eq; vm_compute; reflexivity)
    ltac:(rewrite Hstatus; reflexivity)
    ltac:(rewrite Hmisa; reflexivity)
    ltac:(rewrite Hstatus; apply bv_eq; vm_compute; reflexivity)
    Hsatp Hsatpm Hwr Hwd Hpmpm Hpmpu Hvec) as (user & trapped & tr & td & Hmr & Hmrun & Huser & Huserpc & Hd & Hdrun & Hzero & Hcount).
  destruct (scalar_exact_board_mret_endpoint_frame ir machine mem false user mem tr Hmr Hmrun)
    as (_ & _ & _ & Huser_frame).
  assert (Huser_med : ST.register_lookup (ST.R_bitvector_64 ST.medeleg) user = csr_medeleg init_csr_state).
  { rewrite Huser_frame by (cbn [scalar_mret_preserved_user_entry_registers List.In]; tauto).
    exact Hmed. }
  destruct (scalar_exact_board_privilege_denied_pmp_trap_details id user mem Htd Hd)
    as (other & other_trace & Hother & _ & pm & raw & _ & _ & Hraw & Hcsrs).
  destruct (sail_macro_step_deterministic handle (input_step_no id) (input_exit_wait id) (input_tick id)
    user mem false other mem other_trace false trapped mem td Hother Hdrun) as (_ & Hstate & _ & _).
  subst other.
  assert (Hraw_eq : raw = scalar_reset_pmp_denied_word).
  { specialize (Hraw ltac:(rewrite Huserpc; reflexivity)).
    change (ram_word32 ram (sail_pc user) = raw) in Hraw.
    rewrite Huserpc in Hraw. exact (eq_trans (eq_sym Hraw) Hwd). }
  specialize (Hcsrs ltac:(cbn zeta; rewrite Huser_med; destruct pm; reflexivity)).
  destruct Hcsrs as (Hmode & Hsaved & Hcause & Hval).
  rewrite Huserpc in Hsaved. rewrite Hraw_eq in Hval.
  exists after_u, after_a, after_c, machine, user, trapped, tu, tr, td.
  split; [exact Hu|]. split; [exact Hob|]. split; [exact Hsafe|].
  split; [exact Ha|]. split; [exact Hc|]. split; [exact He|].
  split; [exact Hmr|]. split; [exact Hmrun|]. split; [exact Huser|].
  split; [exact Huserpc|]. split; [exact Hd|]. split; [exact Hdrun|].
  split; [exact Hzero|]. split; [exact Hcount|]. split; [exact Hmode|].
  exact (conj Hsaved (conj Hcause Hval)).
Qed.

