(** * Construct the exact clocked endpoint of an ordinary privilege-denied PMP access *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailRunDeterminism SailPhysicalBus SailScalarPhysicalBus MacroSchedule ClockBridge PCBridge ActiveOpImm
  BareFetch EcallEbreakEquiv MachineRegisterEquiv IrqEquivTimerProfile IrqEquivTrapBoundary TrapEquivEntry TryStepIllegal TrapEquivSupervisor
  ScalarAccessPrivPmpDenied ScalarAccessRetiredMacro ScalarAccessPmpcfgFetchRegisterFrame
  ScalarAccessExactBoardBareFetchSlot16Trace ScalarAccessUpdateMipRegisterFrame ScalarAccessOrdinaryIllegalSlot16Trace ScalarAccessOrdinaryIllegalEndpoint ScalarAccessOrdinaryIllegalCounter ScalarAccessOrdinaryIllegalMachineCsrs
  ScalarAccessExactBoardBareFetchWord
  ScalarAccessOrdinaryIllegalSupervisorCsrs ScalarAccessSupervisorTrap
  ScalarAccessExactBoardPmpDenialEndpoint ScalarAccessExactBoardPrivilegeDeniedPmpRoundCertificate
  ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.
Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_exact_board_pmp_denial_trap_csrs s mem trapped : Prop :=
  exists pm raw,
    let cause := exception_code ExcIllegalInstr in
    let delegation := ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s in
    let delegated := (negb (bool_decide (pm = PrivM)) && bv_bit delegation (Z.to_N cause))%bool in
    let vector := if delegated then ST.register_lookup sail_stvec_reg s
      else ST.register_lookup sail_mtvec_reg s in
    ST.register_lookup sail_priv_reg s = sail_privilege_of pm /\
    Sail.tvec_addr vector (Z_to_bv 64 cause) = Some (sail_pc trapped) /\
    ram_word32 (sail_main_ram mem) (sail_pc s) = raw /\
    (delegated = false ->
     ST.register_lookup (ST.R_Privilege ST.cur_privilege) trapped = ST.Machine /\
     ST.register_lookup EcallEbreakEquiv.sail_mepc_reg trapped = sail_pc s /\
     ST.register_lookup EcallEbreakEquiv.sail_mcause_reg trapped = Z_to_bv 64 cause /\
     ST.register_lookup EcallEbreakEquiv.sail_mtval_reg trapped = zext64 raw) /\
    (delegated = true ->
     ST.register_lookup (ST.R_Privilege ST.cur_privilege) trapped = ST.Supervisor /\
     ST.register_lookup ScalarAccessSupervisorTrap.sync_sepc_reg trapped = sail_pc s /\
     ST.register_lookup ScalarAccessSupervisorTrap.sync_scause_reg trapped = Z_to_bv 64 cause /\
     ST.register_lookup ScalarAccessSupervisorTrap.sync_stval_reg trapped = zext64 raw).

Theorem scalar_exact_board_privilege_denied_pmp_trap_details_both i s mem :
  input_tick i = (fun _ => true) ->
  scalar_exact_board_privilege_denied_pmp_bare_round_phases i s mem ->
  exists trapped trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem false trapped mem trace /\
    ST.register_lookup sail_minstret_reg trapped = ST.register_lookup sail_minstret_reg s /\
    scalar_exact_board_pmp_denial_trap_csrs s mem trapped.
Proof.
  destruct mem as [rom ram].
  intros Htick Hphases.
  destruct (scalar_exact_board_privilege_denied_pmp_executes_to_selected_trap_vector
    i s (mkSailPhysicalMemory rom ram) Htick Hphases)
    as (final & trace & Hmacro & Hcount & pm_vector & Hpriv_vector & Hfinal_vector).
  destruct Hphases as (cs & s_irq & fetched & fetched_mem & pm & target & operand & rd & immediate & op
    & reentrant & ti & td & tr & tf & dest & Htarget & HS & Hactive & Hupdate & Htrigger
    & Hpriv & Hdispatch & Hreenter & Hfetch & Hdomain & Help & Hvec).
  set (sampled := sample_retirement_state s_irq) in *.
  set (execution := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)).
  set (info := active_base_instruction_info sampled
    (scalar_priv_pmp_word target operand rd immediate op)
    (scalar_priv_pmp_insn target operand rd immediate op) reentrant).
  set (mem := mkSailPhysicalMemory rom ram) in *.
  set (cause := exception_code ExcIllegalInstr) in *.
  set (med := ST.register_lookup (ST.R_bitvector_64 ST.medeleg) s) in *.
  set (delegated := (negb (bool_decide (pm = PrivM)) && bv_bit med (Z.to_N cause))%bool) in *.
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_hart_state_reg s_irq eq_refl).
    exact (eq_trans (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_hart_state_reg HS eq_refl eq_refl Hupdate) Hactive). }
  assert (Htrigger_irq : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_written_trigger_index_reg s_irq eq_refl).
    exact (eq_trans (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_written_trigger_index_reg HS eq_refl eq_refl Hupdate) Htrigger). }
  destruct (sail_scalar_certify_exact_board_privilege_denied_pmp_bare_round_from_phases
    0x80000000 cs rom ram i s s_irq fetched fetched_mem pm target operand rd immediate op
    reentrant ti td tr tf dest Htick Htarget HS Hupdate Hactive_irq Htrigger_irq
    Hpriv Hdispatch Hreenter Hfetch Hdomain Help Hvec) as ((tb & Hbody) & _).
  assert (HS_execution : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa execution))
    ('b"1") = true).
  { unfold execution, put_sail_nextpc, sampled. rewrite register_lookup_set_other by reflexivity.
    exact (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti HS Hupdate). }
  assert (Hpriv_execution : ST.register_lookup sail_priv_reg execution = sail_privilege_of pm).
  { unfold execution, put_sail_nextpc, sampled. rewrite register_lookup_set_other by reflexivity.
    rewrite (sail_scalar_sample_after_update_mip_preserves_privilege board s mem s_irq ti HS Hupdate).
    exact Hpriv. }
  assert (Hmed_execution : ST.register_lookup (ST.R_bitvector_64 ST.medeleg) execution = med).
  { unfold execution, put_sail_nextpc, sampled. rewrite register_lookup_set_other by reflexivity.
    exact (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      (ST.R_bitvector_64 ST.medeleg) HS eq_refl eq_refl Hupdate). }
  assert (Hvec_execution : Sail.tvec_addr
    (if delegated then ST.register_lookup sail_stvec_reg execution
     else ST.register_lookup sail_mtvec_reg execution) (Z_to_bv 64 cause) = Some dest).
  { destruct delegated; unfold execution, put_sail_nextpc, sampled;
      rewrite register_lookup_set_other by reflexivity.
    - rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
        sail_stvec_reg HS eq_refl eq_refl Hupdate). exact Hvec.
    - rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
        sail_mtvec_reg HS eq_refl eq_refl Hupdate). exact Hvec. }
  assert (Hactive_execution : ST.register_lookup SailPostlude.sail_hart_state_reg execution = ST.HART_ACTIVE tt).
  { unfold execution, put_sail_nextpc, sampled. rewrite register_lookup_set_other by reflexivity.
    now rewrite sample_retirement_lookup_other by reflexivity. }
  assert (Htrigger_execution : ST.register_lookup SailPostlude.sail_written_trigger_index_reg execution = None).
  { unfold execution, put_sail_nextpc, sampled. rewrite register_lookup_set_other by reflexivity.
    now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_scalar_illegal_instruction_ordinary_handler_slot16_safe_run board mem execution pm info dest
    Hpriv_execution HS_execution ltac:(cbn zeta; rewrite Hmed_execution; exact Hvec_execution)
    Hactive_execution Htrigger_execution) as (trapped & th & Hhandler & _ & Hafter & Hno_trigger).
  assert (Hsame_priv : pm_vector = pm).
  { pose proof (eq_trans (eq_sym Hpriv_vector) Hpriv) as Hsame.
    destruct pm_vector, pm; cbn [sail_privilege_of] in Hsame; congruence. }
  subst pm_vector.
  exists final, trace. split; [exact Hmacro|]. split; [exact Hcount|].
  set (raw := scalar_priv_pmp_word target operand rd immediate op).
  unfold scalar_exact_board_pmp_denial_trap_csrs.
  exists pm, raw. split; [exact Hpriv|]. split; [exact Hfinal_vector|].
  assert (Hsampled_pc : sail_pc sampled = sail_pc s).
  { exact (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      sail_pc_reg HS eq_refl eq_refl Hupdate). }
  assert (Hpc_execution : sail_pc execution = sail_pc s).
  { unfold execution. now rewrite sail_pc_put_nextpc. }
  assert (Hbits : ST.instr_info_instbits info = raw).
  { change (bv_zero_extend 32 raw = raw). apply bv_zero_extend_idemp. }
  split.
  - assert (Hsampled_priv : ST.register_lookup sail_priv_reg sampled = sail_privilege_of pm).
    { exact (eq_trans (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
        sail_priv_reg HS eq_refl eq_refl Hupdate) Hpriv). }
    pose proof (scalar_exact_board_bare_ram_fetch_domain_after_update_mip 0x80000000 cs pm
      s mem s_irq ti ram HS Hupdate Hdomain) as Hsampled_domain.
    change (scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs pm sampled ram) in Hsampled_domain.
    destruct (sail_scalar_exact_board_bare_fetch_actual_word 0x80000000 cs pm sampled rom ram
      _ _ tf ltac:(destruct pm; exact Hsampled_priv) Hsampled_domain Hfetch)
      as (Hraw & _ & _).
    rewrite Hsampled_pc in Hraw.
    change (ST.F_Base raw = ST.F_Base (ram_word32 ram (sail_pc s))) in Hraw.
    change (ram_word32 ram (sail_pc s) = raw).
    exact (f_equal (fun fetched => match fetched with ST.F_Base word => word
                                   | _ => Z_to_bv 32 0 end) (eq_sym Hraw)).
  - split.
    + intro Hmachine.
      change (delegated = false) in Hmachine.
      assert (Hmachine_body :
        (negb (bool_decide (pm = PrivM)) &&
          bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) execution) (Z.to_N cause))%bool = false).
      { rewrite Hmed_execution. exact Hmachine. }
      assert (Hvec_machine : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg execution)
        (Z_to_bv 64 cause) = Some dest).
      { rewrite Hmachine in Hvec_execution. exact Hvec_execution. }
      rewrite Htick in Hmacro.
      destruct (sail_scalar_illegal_machine_csr_endpoint board mem (input_step_no i) (input_exit_wait i)
        s s_irq execution pm info dest trapped final ti tb th trace
        Hpriv_execution HS_execution Hmachine_body Hvec_machine Hupdate Hactive_irq Hbody
        Hhandler Hafter Hno_trigger Hmacro) as (Hm & Hepc & Hcause & Hval).
      split; [exact Hm|]. split; [exact (eq_trans Hepc Hpc_execution)|].
      split; [exact Hcause|]. exact (eq_trans Hval (f_equal zext64 Hbits)).
    + intro Hsupervisor.
      change (delegated = true) in Hsupervisor.
      assert (Hsupervisor_body :
        (negb (bool_decide (pm = PrivM)) &&
          bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.medeleg) execution) (Z.to_N cause))%bool = true).
      { rewrite Hmed_execution. exact Hsupervisor. }
      assert (Hvec_supervisor : Sail.tvec_addr (ST.register_lookup sail_stvec_reg execution)
        (Z_to_bv 64 cause) = Some dest).
      { rewrite Hsupervisor in Hvec_execution. exact Hvec_execution. }
      rewrite Htick in Hmacro.
      destruct (sail_scalar_illegal_supervisor_csr_endpoint board mem (input_step_no i) (input_exit_wait i)
        s s_irq execution pm info dest trapped final ti tb th trace
        Hpriv_execution HS_execution Hsupervisor_body Hvec_supervisor Hupdate Hactive_irq Hbody
        Hhandler Hafter Hno_trigger Hmacro) as (Hm & Hepc & Hcause & Hval).
      split; [exact Hm|]. split; [exact (eq_trans Hepc Hpc_execution)|].
      split; [exact Hcause|]. exact (eq_trans Hval (f_equal zext64 Hbits)).
Qed.

Corollary scalar_exact_board_privilege_denied_pmp_actual_trap_details
    i s mem waiting trapped final_mem trace :
  input_tick i = (fun _ => true) ->
  scalar_exact_board_privilege_denied_pmp_bare_round_phases i s mem ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting trapped final_mem trace ->
    waiting = false /\ final_mem = mem /\
    ST.register_lookup sail_minstret_reg trapped = ST.register_lookup sail_minstret_reg s /\
    scalar_exact_board_pmp_denial_trap_csrs s mem trapped.
Proof.
  intros Htick Hphases Hactual.
  destruct (scalar_exact_board_privilege_denied_pmp_trap_details_both i s mem Htick Hphases)
    as (expected & expected_trace & Hexpected & Hcount & Hdetails).
  destruct (sail_macro_step_deterministic handle (input_step_no i) (input_exit_wait i)
    (input_tick i) s mem waiting trapped final_mem trace false expected mem expected_trace
    Hactual Hexpected) as (Hwait & Hstate & Hmem & _).
  subst trapped.
  exact (conj Hwait (conj Hmem (conj Hcount Hdetails))).
Qed.
