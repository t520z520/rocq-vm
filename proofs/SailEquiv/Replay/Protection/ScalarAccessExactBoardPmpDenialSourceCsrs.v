(** * Relate the source and Sail trap CSRs at a certified PMP denial boundary *)
From Stdlib Require Import ZArith.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro MacroSchedule
  SailPhysicalBus PCBridge ClockBridge HartStateEquiv BareFetch MachineRegisterEquiv
  EcallEbreakEquiv ScalarAccessSupervisorTrap ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchOnlyReplay ScalarAccessExactBoardPmpDenialFullCsrs
  ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase.

Open Scope Z_scope.

Theorem scalar_exact_board_related_pmp_denial_trap_csrs
    i sys h s sysf hf final waiting trace :
  let mem := ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory sys in
  let memf := ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory sysf in
  let cause := exception_code ExcIllegalInstr in
  let delegated := (negb (bool_decide (hart_priv h = PrivM)) &&
    bv_bit (csr_medeleg (hart_csr h)) (Z.to_N cause))%bool in
  input_tick i = (fun _ => true) ->
  scalar_exact_board_privilege_denied_pmp_bare_round_phases i s mem ->
  sail_macro_step ScalarAccessExactBoardPmpDenialFullCsrs.handle
    (input_step_no i) (input_exit_wait i) (input_tick i) s mem waiting final memf trace ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  R_scalar_exact_board_boundary 0x80000000 sysf hf final ->
  waiting = false /\ sys_ram sysf = sys_ram sys /\
  csr_minstret (hart_csr hf) = csr_minstret (hart_csr h) /\
  hart_pc hf = sail_pc final /\
  exists raw,
    ram_word32 (sys_ram sys) (hart_pc h) = raw /\
    (delegated = false ->
      hart_priv hf = PrivM /\ csr_mepc (hart_csr hf) = hart_pc h /\
      csr_mcause (hart_csr hf) = Z_to_bv 64 cause /\ csr_mtval (hart_csr hf) = zext64 raw) /\
    (delegated = true ->
      hart_priv hf = PrivS /\ csr_sepc (hart_csr hf) = hart_pc h /\
      csr_scause (hart_csr hf) = Z_to_bv 64 cause /\ csr_stval (hart_csr hf) = zext64 raw).
Proof.
  intros mem memf cause delegated Htick Hphases Hactual Hboundary Hboundaryf.
  destruct (scalar_exact_board_privilege_denied_pmp_actual_trap_details
    i s mem waiting final memf trace Htick Hphases Hactual) as (Hwait & Hmem & Hcount & Hdetails).
  unfold scalar_exact_board_pmp_denial_trap_csrs in Hdetails.
  destruct Hdetails as (pm & raw & Hspriv & _ & Hword & Hmachine & Hsupervisor).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundaryf) as Hhartf.
  pose proof (R_hart_machine_csrs _ _ Hhart) as Hcsr.
  pose proof (R_hart_machine_csrs _ _ Hhartf) as Hmcsrf.
  pose proof (R_hart_supervisor_csrs _ _ Hhartf) as Hscsrf.
  pose proof (R_hart_privilege _ _ Hhart) as Hpriv.
  pose proof (R_hart_privilege _ _ Hhartf) as Hprivf.
  unfold R_privilege in Hpriv, Hprivf.
  assert (Hpm : pm = hart_priv h).
  { pose proof (eq_trans (eq_sym Hspriv) Hpriv) as Heq.
    destruct pm, (hart_priv h); cbn [sail_privilege_of] in Heq; congruence. }
  subst pm.
  assert (Hdeleg : (negb (bool_decide (hart_priv h = PrivM)) &&
      bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s) (Z.to_N cause))%bool = delegated).
  { unfold delegated. now rewrite (R_mc_medeleg _ _ Hcsr). }
  pose proof (R_hart_pc _ _ Hhart) as Hpc.
  split; [exact Hwait|]. split.
  { exact (f_equal sail_main_ram Hmem). }
  split.
  { rewrite (R_hart_minstret _ _ Hhartf), (R_hart_minstret _ _ Hhart). exact Hcount. }
  split; [exact (R_hart_pc _ _ Hhartf)|].
  exists raw. split.
  { rewrite Hpc. exact Hword. }
  split.
  - intro Hnondelegated.
    destruct (Hmachine (eq_trans Hdeleg Hnondelegated)) as (Hmode & Hepc & Hcause & Hval).
    split.
    { pose proof (eq_trans (eq_sym Hprivf) Hmode) as Heq.
      destruct (hart_priv hf); cbn [sail_privilege_of] in Heq; congruence. }
    split; [exact (eq_trans (eq_sym (R_mc_mepc _ _ Hmcsrf)) (eq_trans Hepc (eq_sym Hpc)))|].
    exact (conj (eq_trans (eq_sym (R_mc_mcause _ _ Hmcsrf)) Hcause)
      (eq_trans (eq_sym (R_mc_mtval _ _ Hmcsrf)) Hval)).
  - intro Hdelegated.
    destruct (Hsupervisor (eq_trans Hdeleg Hdelegated)) as (Hmode & Hepc & Hcause & Hval).
    split.
    { pose proof (eq_trans (eq_sym Hprivf) Hmode) as Heq.
      destruct (hart_priv hf); cbn [sail_privilege_of] in Heq; congruence. }
    split; [exact (eq_trans (eq_sym (R_sc_sepc _ _ Hscsrf)) (eq_trans Hepc (eq_sym Hpc)))|].
    exact (conj (eq_trans (eq_sym (R_sc_scause _ _ Hscsrf)) Hcause)
      (eq_trans (eq_sym (R_sc_stval _ _ Hscsrf)) Hval)).
Qed.
