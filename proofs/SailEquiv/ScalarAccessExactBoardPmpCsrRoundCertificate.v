(** * Typed exact-board PMP CSR certificates for a scalar schedule *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun MacroSchedule
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge CsrComposition
  CsrEquiv_DecodeMscratch IrqEquivTimerProfile ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessPmpcfgCsrWrite ScalarAccessPmpcfgActiveSlot16Trace
  ScalarAccessPmpcfgCsrrwSlot16Trace ScalarAccessPmpcfgModifySlot16Trace
  ScalarAccessPmpaddrIndexedCsr ScalarAccessPmpaddrCsrrwSlot16Trace
  ScalarAccessPmpaddrModifySlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessPmpSlot16RetiredRoundCertificate ScalarAccessExactBoardRamFetchRegisterFrame
  ScalarAccessExactBoardCsrRoundCertificate.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem sail_scalar_certify_exact_board_pmpcfg_slot16_round
    ram_size cs rom ram i s s_irq fetched fetched_mem body body_mem
    second operand rd immediate modify reentrant info ti t_dispatch t_reenter
    t_fetch t_exec t_active :
  let mem := mkSailPhysicalMemory rom ram in
  let effects := sail_scalar_physical_effects (sail_rva20s64_board_config ram_size) in
  let sampled := sample_retirement_state s_irq in
  let addr := scalar_pmpcfg_csr_addr second in
  let op := scalar_pmpcfg_active_op modify in
  let raw := encode_csr_raw addr operand rd immediate op in
  let execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  macro_ticks_once i ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  sail_run effects (Sail.dispatchInterrupt ST.Machine)
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, fetched_mem) t_fetch ->
  scalar_exact_board_ram_fetch_domain ram_size cs s ram ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  scalar_pmp_slot16_not_tor_locked s ->
  sail_run effects (Sail.execute (sail_csr_decoded addr operand rd immediate op))
    (execution, fetched_mem) Sail.RETIRE_SUCCESS (body, body_mem) t_exec ->
  sail_run effects (Sail.run_hart_active (input_step_no i))
    (sampled, mem) (ST.Step_Execute (ST.Retire_Success tt, info)) (body, body_mem) t_active ->
  ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  cbn zeta.
  intros Htick Hmisa Hupdate Hactive_before Hpriv_initial Hdispatch Hreenter Hfetch
    Hdomain Help_initial Hslot_initial Hexec Hactive Hactive_after Htrigger.
  assert (Hcertify_exec : ST.register_lookup sail_priv_reg
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)) = ST.Machine ->
    scalar_pmp_slot16_not_tor_locked (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)) ->
    Forall scalar_pmp_slot16_event_safe t_exec).
  { intros Hpriv_exec Hslot_exec.
    destruct modify as [clear|]; cbn [scalar_pmpcfg_active_op] in Hexec.
    - eapply scalar_sail_pmpcfg_modify_slot16_safe_trace; eassumption.
    - eapply scalar_sail_pmpcfg_csrrw_slot16_safe_trace; eassumption. }
  exact (sail_scalar_certify_exact_board_csr_slot16_round ram_size cs rom ram i s s_irq
    fetched fetched_mem body body_mem (scalar_pmpcfg_csr_addr second) operand rd immediate
    (scalar_pmpcfg_active_op modify) reentrant info ti t_dispatch t_reenter t_fetch t_exec t_active
    Htick Hmisa Hupdate Hactive_before Hpriv_initial Hdispatch Hreenter Hfetch Hdomain Help_initial
    Hcertify_exec Hslot_initial Hexec Hactive Hactive_after Htrigger).
Qed.

Theorem sail_scalar_certify_exact_board_pmpaddr_slot16_round
    ram_size cs rom ram i s s_irq fetched fetched_mem body body_mem
    index operand rd immediate modify reentrant info ti t_dispatch t_reenter
    t_fetch t_exec t_active :
  let mem := mkSailPhysicalMemory rom ram in
  let effects := sail_scalar_physical_effects (sail_rva20s64_board_config ram_size) in
  let sampled := sample_retirement_state s_irq in
  let addr := scalar_pmpaddr_indexed_csr index in
  let op := scalar_pmpcfg_active_op modify in
  let raw := encode_csr_raw addr operand rd immediate op in
  let execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  macro_ticks_once i ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  sail_run effects (Sail.dispatchInterrupt ST.Machine)
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, fetched_mem) t_fetch ->
  scalar_exact_board_ram_fetch_domain ram_size cs s ram ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  (index < 16)%nat ->
  sail_run effects (Sail.execute (sail_csr_decoded addr operand rd immediate op))
    (execution, fetched_mem) Sail.RETIRE_SUCCESS (body, body_mem) t_exec ->
  sail_run effects (Sail.run_hart_active (input_step_no i))
    (sampled, mem) (ST.Step_Execute (ST.Retire_Success tt, info)) (body, body_mem) t_active ->
  ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  cbn zeta.
  intros Htick Hmisa Hupdate Hactive_before Hpriv_initial Hdispatch Hreenter Hfetch
    Hdomain Help_initial Hindex Hexec Hactive Hactive_after Htrigger.
  set (mem := mkSailPhysicalMemory rom ram) in *.
  destruct (sail_scalar_exact_board_csr_fetch_setup ram_size cs s rom ram s_irq ti
    _ fetched fetched_mem t_fetch Hmisa Hupdate Hpriv_initial Help_initial Hdomain Hfetch)
    as (Hpriv & Hsafe_fetch & Help & Hpriv_exec).
  assert (Hsafe_exec : Forall scalar_pmp_slot16_event_safe t_exec).
  { destruct modify as [clear|]; cbn [scalar_pmpcfg_active_op] in Hexec.
    - eapply scalar_sail_pmpaddr_modify_slot16_safe_trace; eassumption.
    - eapply scalar_sail_pmpaddr_csrrw_slot16_safe_trace; eassumption. }
  exact (sail_scalar_certify_csr_slot16_round ram_size i s mem s_irq fetched fetched_mem body body_mem
    (scalar_pmpaddr_indexed_csr index) operand rd immediate (scalar_pmpcfg_active_op modify)
    reentrant info ti t_dispatch t_reenter t_fetch t_exec t_active
    Htick Hmisa Hupdate Hactive_before Hpriv Hdispatch Hreenter Hfetch Hsafe_fetch Help
    Hsafe_exec Hexec Hactive Hactive_after Htrigger).
Qed.
