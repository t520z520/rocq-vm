(** * Slot 16 event safety for a clocked packed PMP CSR with an exact-board RAM fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge CsrComposition
  CsrEquiv_DecodeMscratch BareFetch RamChunks JumpAlignment HartStateEquiv IrqEquivTimerProfile
  Sv39EquivPmpScan ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessPmpcfgCsrWrite ScalarAccessPmpcfgActiveSlot16Trace
  ScalarAccessPmpcfgClockSlot16Trace ScalarAccessBoardExactPma
  ScalarAccessExactBoardFetchSlot16Trace ScalarAccessExactBoardHalfFetchSlot16Trace
  ScalarAccessUpdateMipRegisterFrame ScalarAccessPmpcfgFetchRegisterFrame
  ScalarAccessExactBoardRamFetchRegisterFrame.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Definition scalar_exact_board_pmpcfg_ram_fetch_domain :=
  scalar_exact_board_ram_fetch_domain.

Theorem sail_scalar_exact_board_pmpcfg_clocked_slot16_safe_trace_from_initial_state
    ram_size cs rom ram step_no exit_wait s s_irq fetched fetched_mem body body_mem
    second operand rd immediate modify reentrant info ti t_dispatch t_reenter
    t_fetch t_exec t_active waiting stepped stepped_mem t_step final final_mem trace :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  let effects := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  let addr := scalar_pmpcfg_csr_addr second in
  let op := scalar_pmpcfg_active_op modify in
  let raw := encode_csr_raw addr operand rd immediate op in
  let execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  sail_run effects (Sail.dispatchInterrupt ST.Machine)
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, fetched_mem) t_fetch ->
  scalar_exact_board_pmpcfg_ram_fetch_domain ram_size cs s ram ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  scalar_pmp_slot16_not_tor_locked s ->
  sail_run effects (Sail.execute (sail_csr_decoded addr operand rd immediate op))
    (execution, fetched_mem) Sail.RETIRE_SUCCESS (body, body_mem) t_exec ->
  sail_run effects (Sail.run_hart_active step_no)
    (sampled, mem) (ST.Step_Execute (ST.Retire_Success tt, info)) (body, body_mem) t_active ->
  ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None ->
  sail_run effects (Sail.try_step step_no exit_wait) (s, mem) waiting (stepped, stepped_mem) t_step ->
  sail_macro_step effects step_no exit_wait (fun _ => true) s mem waiting final final_mem trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  cbn zeta.
  intros Hmisa Hupdate Hactive_before Hpriv_initial Hdispatch Hreenter Hfetch Hdomain
    Help_initial Hslot_start Hexec Hactive Hactive_after Htrigger Hstep Hmacro.
  set (board := sail_rva20s64_board_config ram_size) in *.
  set (mem := mkSailPhysicalMemory rom ram) in *.
  pose proof
    (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti Hmisa Hupdate)
    as Hmisa_sample.
  destruct (sail_scalar_exact_board_csr_fetch_setup ram_size cs s rom ram s_irq ti
    _ fetched fetched_mem t_fetch Hmisa Hupdate Hpriv_initial Help_initial Hdomain Hfetch)
    as (Hpriv & Hsafe_fetch & Help & Hpriv_exec).
  exact (sail_scalar_pmpcfg_clocked_slot16_safe_trace
    board step_no exit_wait s mem s_irq fetched fetched_mem body body_mem
    second operand rd immediate modify reentrant info ti t_dispatch t_reenter
    t_fetch t_exec t_active waiting stepped stepped_mem t_step final final_mem trace
    Hmisa Hmisa_sample Hupdate Hactive_before Hpriv Hdispatch Hreenter Hfetch Hsafe_fetch
    Help Hpriv_exec Hslot_start Hexec Hactive Hactive_after Htrigger Hstep Hmacro).
Qed.

Theorem sail_scalar_exact_board_pmpcfg_clocked_slot16_safe_trace
    ram_size cs rom ram step_no exit_wait s s_irq fetched fetched_mem body body_mem
    second operand rd immediate modify reentrant info ti t_dispatch t_reenter
    t_fetch t_exec t_active waiting stepped stepped_mem t_step final final_mem trace :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  let effects := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  let addr := scalar_pmpcfg_csr_addr second in
  let op := scalar_pmpcfg_active_op modify in
  let raw := encode_csr_raw addr operand rd immediate op in
  let execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup sail_priv_reg sampled = ST.Machine ->
  sail_run effects (Sail.dispatchInterrupt ST.Machine)
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, fetched_mem) t_fetch ->
  scalar_exact_board_pmpcfg_ram_fetch_domain ram_size cs sampled ram ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  ST.register_lookup sail_priv_reg execution = ST.Machine ->
  scalar_pmp_slot16_not_tor_locked s ->
  sail_run effects (Sail.execute (sail_csr_decoded addr operand rd immediate op))
    (execution, fetched_mem) Sail.RETIRE_SUCCESS (body, body_mem) t_exec ->
  sail_run effects (Sail.run_hart_active step_no)
    (sampled, mem) (ST.Step_Execute (ST.Retire_Success tt, info)) (body, body_mem) t_active ->
  ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None ->
  sail_run effects (Sail.try_step step_no exit_wait) (s, mem) waiting (stepped, stepped_mem) t_step ->
  sail_macro_step effects step_no exit_wait (fun _ => true) s mem waiting final final_mem trace ->
  Forall scalar_pmp_slot16_event_safe trace.
Proof.
  cbn zeta.
  intros Hmisa Hupdate Hactive_before Hpriv Hdispatch Hreenter Hfetch Hdomain
    Help Hpriv_exec Hslot_start Hexec Hactive Hactive_after Htrigger Hstep Hmacro.
  set (board := sail_rva20s64_board_config ram_size) in *.
  set (mem := mkSailPhysicalMemory rom ram) in *.
  pose proof
    (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti Hmisa Hupdate)
    as Hmisa_sample.
  pose proof (proj2 (sail_scalar_exact_board_machine_fetch_slot16_safe_trace_and_frame
    ram_size cs (sample_retirement_state s_irq) rom ram _ _ t_fetch Hpriv Hdomain Hfetch))
    as Hsafe_fetch.
  exact (sail_scalar_pmpcfg_clocked_slot16_safe_trace
    board step_no exit_wait s mem s_irq fetched fetched_mem body body_mem
    second operand rd immediate modify reentrant info ti t_dispatch t_reenter
    t_fetch t_exec t_active waiting stepped stepped_mem t_step final final_mem trace
    Hmisa Hmisa_sample Hupdate Hactive_before Hpriv Hdispatch Hreenter Hfetch Hsafe_fetch
    Help Hpriv_exec Hslot_start Hexec Hactive Hactive_after Htrigger Hstep Hmacro).
Qed.
