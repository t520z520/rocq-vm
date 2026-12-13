(** * MRET and actual User CSR denial after the Machine TOR prelude *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule BareFetch PCBridge ClockBridge HartStateEquiv
  SailIrqUpdate IrqEquivTimerProfile TrapEquivEntry TrapEquivSupervisor PrivEquiv_MretSret MachineRegisterEquiv
  ScalarAccessEpcWrite ScalarAccessPrivPmpDenied ScalarAccessExactBoardResetPmpTorSetup
  ScalarAccessExactBoardBareFetchSlot16Trace ScalarAccessExactBoardPmpTorPreludeReady
  ScalarAccessExactBoardAlignedMretWitness ScalarAccessExactBoardMretUserPrefix
  ScalarAccessExactBoardMretEndpointFrame
  ScalarAccessExactBoardMretUserBareDomain ScalarAccessExactBoardAlignedMretDenialEntry
  ScalarAccessExactBoardPmpDenialEndpoint ScalarAccessExactBoardPmpCsrWithMretReplay
  ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Definition scalar_reset_pmp_denied_word :=
  scalar_priv_pmp_word (PrivPmpCfg false) (Z_to_bv 5 0) (Z_to_bv 5 0) false ST.CSRRS.

Theorem scalar_exact_board_tor_mret_user_denial_with_pc_and_vector cs iret icsr s rom ram dest :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let cause := exception_code ExcIllegalInstr in
  let delegated := bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s) (Z.to_N cause) in
  input_exit_wait iret = false ->
  input_tick iret = (fun _ => true) ->
  input_tick icsr = (fun _ => true) ->
  scalar_tor_machine_ready cs s ->
  sail_pc s = Z_to_bv 64 0x80000010 ->
  scalar_epc_lookup s false = scalar_reset_pmp_user_entry ->
  bv_extract 11 2 (ST.register_lookup mstatus_reg s) = Z_to_bv 2 0 ->
  bv_bit (ST.register_lookup mstatus_reg s) 39 = false ->
  bv_bit (ST.register_lookup SailPostlude.sail_misa_reg s) 20 = true ->
  Sail._get_Mstatus_SXL (ST.register_lookup mstatus_reg s) = MachineWord.N_to_word 2 2 ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  satp_mode (csr_satp cs) = 0 ->
  ram_word32 ram (Z_to_bv 64 0x80000010) = Z_to_bv 32 0x30200073 ->
  ram_word32 ram scalar_reset_pmp_user_entry = scalar_reset_pmp_denied_word ->
  pmp_check (csr_pmp cs) PrivM (Z_to_bv 64 0x80000010) W4 AccFetch = true ->
  pmp_check (csr_pmp cs) PrivU scalar_reset_pmp_user_entry W4 AccFetch = true ->
  Sail.tvec_addr
    (if delegated then ST.register_lookup sail_stvec_reg s else ST.register_lookup sail_mtvec_reg s)
    (Z_to_bv 64 cause) = Some dest ->
  exists user trapped t_ret t_csr,
    scalar_exact_board_mret_round_phases iret s mem /\
    sail_macro_step handle (input_step_no iret) (input_exit_wait iret) (input_tick iret)
      s mem false user mem t_ret /\
    ST.register_lookup sail_priv_reg user = ST.User /\
    sail_pc user = scalar_reset_pmp_user_entry /\
    scalar_exact_board_privilege_denied_pmp_bare_round_phases icsr user mem /\
    sail_macro_step handle (input_step_no icsr) (input_exit_wait icsr) (input_tick icsr)
      user mem false trapped mem t_csr /\ sail_pc trapped = dest /\
    ST.register_lookup sail_minstret_reg trapped = ST.register_lookup sail_minstret_reg user.
Proof.
  intros board handle mem cause delegated Hexit Htick Hticku Hready Hpc Hepc Hmpp Hmpv Hu Hsxl
    Hsatp Hsatpm Hwm Hwu Hpm Hpu Hvec.
  assert (Halign : Z.rem (bv_unsigned (sail_pc s)) 4 = 0) by (rewrite Hpc; reflexivity).
  assert (Hdomain : scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs PrivM s ram).
  { apply (scalar_tor_ready_aligned_domain cs s ram Hready Halign).
    - rewrite Hpc, Hwm. reflexivity.
    - rewrite Hpc. reflexivity.
    - now rewrite Hpc. }
  assert (Hmpp_valid : bv_extract 11 2 (ST.register_lookup mstatus_reg s) <> Z_to_bv 2 2)
    by (rewrite Hmpp; discriminate).
  assert (Hepc_aligned :
    epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg s) (ST.register_lookup mepc_reg s)).
  { change (epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg s) (scalar_epc_lookup s false)).
    rewrite Hepc. unfold epc_aligned. split; [reflexivity|intros; reflexivity]. }
  destruct Hready as [HS Hpriv Hactive Htrigger Hmie Help Hrel Hlegal Htable Hhtif].
  pose proof (scalar_exact_board_aligned_mret_phases_from_configured_state iret s rom ram cs
    Hexit Htick HS Hactive Htrigger Hpriv Hmpp_valid Hmpv Hu Hepc_aligned Help Hmie
    Halign ltac:(now rewrite Hpc) Hdomain) as Hret.
  destruct (scalar_exact_board_mret_phase_executes_to_user iret s mem Hmpp Hret)
    as (user & t_ret & Hrun & Huser).
  change (ST.register_lookup mepc_reg s = scalar_reset_pmp_user_entry) in Hepc.
  pose proof (scalar_exact_board_mret_prepares_user_bare_fetch_domain iret s rom ram cs user t_ret
    Hret Hrun Hrel Hlegal Hsatp Hsatpm Hsxl Htable Hhtif
    ltac:(rewrite Hepc; reflexivity) ltac:(rewrite Hepc, Hwu; reflexivity)
    ltac:(rewrite Hepc; reflexivity) ltac:(now rewrite Hepc)) as Hdomainu.
  assert (Hdenied : scalar_priv_pmp_denied (PrivPmpCfg false) PrivU) by (split; [discriminate|exact I]).
  pose proof (scalar_exact_board_aligned_mret_prepares_user_pmp_denial iret icsr s rom ram cs
    (PrivPmpCfg false) (Z_to_bv 5 0) (Z_to_bv 5 0) false ST.CSRRS dest user t_ret
    Hret Hrun Huser Hmie ltac:(rewrite Hepc; reflexivity)
    ltac:(now rewrite Hepc) Hdenied Hvec Hdomainu) as Hdeny.
  destruct (scalar_exact_board_privilege_denied_pmp_executes_to_selected_trap_vector icsr user mem Hticku Hdeny)
    as (trapped & t_csr & Htrap & Hcount & pm & Hpm_user & HcsrVec).
  destruct (scalar_exact_board_mret_endpoint_frame iret s mem false user mem t_ret Hret Hrun)
    as (_ & _ & Hreturn & Hframe).
  change (sail_pc user = ST.register_lookup mepc_reg s) in Hreturn.
  rewrite Hepc in Hreturn.
  cbn zeta in Hpm_user, HcsrVec.
  assert (Hpriv_value : ST.User = MachineRegisterEquiv.sail_privilege_of pm).
  { exact (eq_trans (eq_sym Huser) Hpm_user). }
  assert (Huser_mode : pm = PrivU).
  { destruct pm; cbn [MachineRegisterEquiv.sail_privilege_of] in Hpriv_value; congruence. }
  subst pm.
  assert (Huser_decision : bool_decide (PrivU = PrivM) = false).
  { apply bool_decide_false. discriminate. }
  change (Sail.tvec_addr
    (if (negb (bool_decide (PrivU = PrivM)) &&
         bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) user) (Z.to_N cause))%bool
     then ST.register_lookup sail_stvec_reg user else ST.register_lookup sail_mtvec_reg user)
    (Z_to_bv 64 cause) = Some (sail_pc trapped)) in HcsrVec.
  rewrite Huser_decision in HcsrVec. cbn [negb andb] in HcsrVec.
  rewrite (Hframe (ST.R_bitvector_64 ST.medeleg)), (Hframe sail_stvec_reg), (Hframe sail_mtvec_reg)
    in HcsrVec by (cbn [scalar_mret_preserved_user_entry_registers List.In]; tauto).
  assert (Htrap_vector :
    Sail.tvec_addr
      (if delegated then ST.register_lookup sail_stvec_reg s else ST.register_lookup sail_mtvec_reg s)
      (Z_to_bv 64 cause) = Some (sail_pc trapped)).
  { exact HcsrVec. }
  assert (Htrapped_pc : sail_pc trapped = dest).
  { rewrite Hvec in Htrap_vector. now inversion Htrap_vector. }
  exists user, trapped, t_ret, t_csr.
  exact (conj Hret (conj Hrun (conj Huser (conj Hreturn (conj Hdeny (conj Htrap (conj Htrapped_pc Hcount))))))).
Qed.

Theorem scalar_exact_board_tor_mret_user_denial_with_pc cs iret icsr s rom ram dest :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let cause := exception_code ExcIllegalInstr in
  let delegated := bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s) (Z.to_N cause) in
  input_exit_wait iret = false ->
  input_tick iret = (fun _ => true) ->
  input_tick icsr = (fun _ => true) ->
  scalar_tor_machine_ready cs s ->
  sail_pc s = Z_to_bv 64 0x80000010 ->
  scalar_epc_lookup s false = scalar_reset_pmp_user_entry ->
  bv_extract 11 2 (ST.register_lookup mstatus_reg s) = Z_to_bv 2 0 ->
  bv_bit (ST.register_lookup mstatus_reg s) 39 = false ->
  bv_bit (ST.register_lookup SailPostlude.sail_misa_reg s) 20 = true ->
  Sail._get_Mstatus_SXL (ST.register_lookup mstatus_reg s) = MachineWord.N_to_word 2 2 ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  satp_mode (csr_satp cs) = 0 ->
  ram_word32 ram (Z_to_bv 64 0x80000010) = Z_to_bv 32 0x30200073 ->
  ram_word32 ram scalar_reset_pmp_user_entry = scalar_reset_pmp_denied_word ->
  pmp_check (csr_pmp cs) PrivM (Z_to_bv 64 0x80000010) W4 AccFetch = true ->
  pmp_check (csr_pmp cs) PrivU scalar_reset_pmp_user_entry W4 AccFetch = true ->
  Sail.tvec_addr
    (if delegated then ST.register_lookup sail_stvec_reg s else ST.register_lookup sail_mtvec_reg s)
    (Z_to_bv 64 cause) = Some dest ->
  exists user trapped t_ret t_csr,
    scalar_exact_board_mret_round_phases iret s mem /\
    sail_macro_step handle (input_step_no iret) (input_exit_wait iret) (input_tick iret)
      s mem false user mem t_ret /\
    ST.register_lookup sail_priv_reg user = ST.User /\
    sail_pc user = scalar_reset_pmp_user_entry /\
    scalar_exact_board_privilege_denied_pmp_bare_round_phases icsr user mem /\
    sail_macro_step handle (input_step_no icsr) (input_exit_wait icsr) (input_tick icsr)
      user mem false trapped mem t_csr.
Proof.
  intros board handle mem cause delegated Hexit Htick Hticku Hready Hpc Hepc Hmpp Hmpv Hu Hsxl
    Hsatp Hsatpm Hwm Hwu Hpm Hpu Hvec.
  destruct (scalar_exact_board_tor_mret_user_denial_with_pc_and_vector cs iret icsr s rom ram dest
    Hexit Htick Hticku Hready Hpc Hepc Hmpp Hmpv Hu Hsxl Hsatp Hsatpm Hwm Hwu Hpm Hpu Hvec)
    as (user & trapped & t_ret & t_csr & Hret & Hrun & Huser & Hreturn & Hdeny & Htrap & _).
  exists user, trapped, t_ret, t_csr.
  exact (conj Hret (conj Hrun (conj Huser (conj Hreturn (conj Hdeny Htrap))))).
Qed.

Theorem scalar_exact_board_tor_mret_user_denial cs iret icsr s rom ram dest :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let cause := exception_code ExcIllegalInstr in
  let delegated := bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s) (Z.to_N cause) in
  input_exit_wait iret = false ->
  input_tick iret = (fun _ => true) ->
  input_tick icsr = (fun _ => true) ->
  scalar_tor_machine_ready cs s ->
  sail_pc s = Z_to_bv 64 0x80000010 ->
  scalar_epc_lookup s false = scalar_reset_pmp_user_entry ->
  bv_extract 11 2 (ST.register_lookup mstatus_reg s) = Z_to_bv 2 0 ->
  bv_bit (ST.register_lookup mstatus_reg s) 39 = false ->
  bv_bit (ST.register_lookup SailPostlude.sail_misa_reg s) 20 = true ->
  Sail._get_Mstatus_SXL (ST.register_lookup mstatus_reg s) = MachineWord.N_to_word 2 2 ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  satp_mode (csr_satp cs) = 0 ->
  ram_word32 ram (Z_to_bv 64 0x80000010) = Z_to_bv 32 0x30200073 ->
  ram_word32 ram scalar_reset_pmp_user_entry = scalar_reset_pmp_denied_word ->
  pmp_check (csr_pmp cs) PrivM (Z_to_bv 64 0x80000010) W4 AccFetch = true ->
  pmp_check (csr_pmp cs) PrivU scalar_reset_pmp_user_entry W4 AccFetch = true ->
  Sail.tvec_addr
    (if delegated then ST.register_lookup sail_stvec_reg s else ST.register_lookup sail_mtvec_reg s)
    (Z_to_bv 64 cause) = Some dest ->
  exists user trapped t_ret t_csr,
    scalar_exact_board_mret_round_phases iret s mem /\
    sail_macro_step handle (input_step_no iret) (input_exit_wait iret) (input_tick iret)
      s mem false user mem t_ret /\
    ST.register_lookup sail_priv_reg user = ST.User /\
    scalar_exact_board_privilege_denied_pmp_bare_round_phases icsr user mem /\
    sail_macro_step handle (input_step_no icsr) (input_exit_wait icsr) (input_tick icsr)
      user mem false trapped mem t_csr.
Proof.
  cbn zeta.
  intros Hexit Htick Hticku Hready Hpc Hepc Hmpp Hmpv Hu Hsxl Hsatp Hsatpm Hwm Hwu Hpm Hpu Hvec.
  destruct (scalar_exact_board_tor_mret_user_denial_with_pc cs iret icsr s rom ram dest
    Hexit Htick Hticku Hready Hpc Hepc Hmpp Hmpv Hu Hsxl Hsatp Hsatpm Hwm Hwu Hpm Hpu Hvec)
    as (user & trapped & tr & td & Hret & Hrun & Huser & _ & Hdeny & Htrap).
  exists user, trapped, tr, td.
  exact (conj Hret (conj Hrun (conj Huser (conj Hdeny Htrap)))).
Qed.
