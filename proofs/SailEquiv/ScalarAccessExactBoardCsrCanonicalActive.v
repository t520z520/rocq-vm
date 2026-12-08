(** * Canonical active execution for a scalar CSR round *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun MacroSchedule
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge CsrComposition
  CsrEquiv_DecodeMscratch IrqEquivTimerProfile ActiveOpImm ScalarAccessActiveLoad
  ScalarAccessCsrDecodeSymbolicComplete ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessExactBoardRamFetchRegisterFrame
  ScalarAccessExactBoardCsrRoundCertificate.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_run_hart_active_scalar_csr_from_phases board step_no s mem fetched fetched_mem
    body body_mem addr operand rd immediate op reentrant t_dispatch t_reenter t_fetch t_exec :
  let effects := sail_scalar_physical_effects board in
  let raw := encode_csr_raw addr operand rd immediate op in
  let instruction := sail_csr_decoded addr operand rd immediate op in
  let execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  sail_run effects (Sail.dispatchInterrupt ST.Machine)
    (s, mem) None (s, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (s, mem) (ST.F_Base raw) (fetched, fetched_mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  sail_run effects (Sail.execute instruction) (execution, fetched_mem)
    Sail.RETIRE_SUCCESS (body, body_mem) t_exec ->
  exists trace, sail_run effects (Sail.run_hart_active step_no)
    (s, mem)
    (ST.Step_Execute (ST.Retire_Success tt, active_base_instruction_info s raw instruction reentrant))
    (body, body_mem) trace.
Proof.
  intros effects raw instruction execution Hpriv Hdispatch Hreenter Hfetch Help Hexec.
  assert (Hdecode : sail_run effects (Sail.ext_decode raw)
    (fetched, fetched_mem) instruction (fetched, fetched_mem) []).
  { unfold raw, instruction. rewrite scalar_sail_decode_csr_symbolic. constructor. }
  rewrite <- Hpriv in Hdispatch, Hreenter.
  exact (sail_run_hart_active_scalar_base effects
    ltac:(intros T e [regs memory]; reflexivity) ltac:(reflexivity) ltac:(reflexivity)
    s mem fetched fetched_mem fetched fetched_mem body body_mem step_no raw instruction
    reentrant t_dispatch t_reenter t_fetch [] t_exec (outcome := Sail.RETIRE_SUCCESS)
    Hdispatch Hreenter Hfetch Hdecode Help I Hexec).
Qed.

Theorem sail_scalar_certify_exact_board_csr_slot16_round_from_phases
    ram_size cs rom ram i s s_irq fetched fetched_mem body body_mem
    addr operand rd immediate op reentrant ti t_dispatch t_reenter
    t_fetch t_exec :
  let mem := mkSailPhysicalMemory rom ram in
  let effects := sail_scalar_physical_effects (sail_rva20s64_board_config ram_size) in
  let sampled := sample_retirement_state s_irq in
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
  (ST.register_lookup sail_priv_reg execution = ST.Machine ->
   scalar_pmp_slot16_not_tor_locked execution ->
   Forall scalar_pmp_slot16_event_safe t_exec) ->
  scalar_pmp_slot16_not_tor_locked s ->
  sail_run effects (Sail.execute (sail_csr_decoded addr operand rd immediate op))
    (execution, fetched_mem) Sail.RETIRE_SUCCESS (body, body_mem) t_exec ->
  ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  cbn zeta.
  intros Htick Hmisa Hupdate Hactive_before Hpriv_initial Hdispatch Hreenter Hfetch
    Hdomain Help_initial Hcertify_exec Hslot_initial Hexec Hactive_after Htrigger.
  set (board := sail_rva20s64_board_config ram_size) in *.
  set (mem := mkSailPhysicalMemory rom ram) in *.
  set (sampled := sample_retirement_state s_irq) in *.
  destruct (sail_scalar_exact_board_csr_fetch_setup ram_size cs s rom ram s_irq ti
    _ fetched fetched_mem t_fetch Hmisa Hupdate Hpriv_initial Help_initial Hdomain Hfetch)
    as (Hpriv & _ & Help & _).
  destruct (sail_run_hart_active_scalar_csr_from_phases board (input_step_no i) sampled mem
    fetched fetched_mem body body_mem addr operand rd immediate op reentrant
    t_dispatch t_reenter t_fetch t_exec Hpriv Hdispatch Hreenter Hfetch Help Hexec)
    as (t_active & Hactive).
  exact (sail_scalar_certify_exact_board_csr_slot16_round ram_size cs rom ram i s s_irq
    fetched fetched_mem body body_mem addr operand rd immediate op reentrant _
    ti t_dispatch t_reenter t_fetch t_exec t_active
    Htick Hmisa Hupdate Hactive_before Hpriv_initial Hdispatch Hreenter Hfetch Hdomain Help_initial
    Hcertify_exec Hslot_initial Hexec Hactive Hactive_after Htrigger).
Qed.
