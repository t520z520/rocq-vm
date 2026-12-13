(** * Actual machine EPC-write phases close an observed exact board round *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From stdpp Require Import bitvector.definitions.
From RocqVM.ISA Require Import Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge CsrComposition TryStepSuccess PCBridge IrqEquivTimerProfile
  CsrEquiv_DecodeMscratch ScalarAccessCsrDecodeComplete ScalarAccessEpcWrite
  ScalarAccessBoardExactPmaObservedEpcWrite ScalarAccessExactBoardPmpCsrCertifiedReplay
  ScalarAccessExactBoardPmpCsrObservedPhases ScalarAccessExactBoardRamFetchRegisterFrame
  ScalarAccessExactBoardCsrCanonicalActive ScalarAccessUpdateMipRegisterFrame
  ScalarAccessRetiredMacro MacroSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem sail_scalar_exact_board_csr_fixed_tick_endpoint
    cs rom ram i s s_irq fetched fetched_mem body body_mem
    addr operand rd immediate op reentrant ti t_dispatch t_reenter t_fetch t_exec :
  let board := sail_rva20s64_board_config 0x80000000 in
  let mem := mkSailPhysicalMemory rom ram in
  let effects := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state s_irq in
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  sail_run effects (Sail.dispatchInterrupt ST.Machine)
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (sampled, mem)
    (ST.F_Base (encode_csr_raw addr operand rd immediate op)) (fetched, fetched_mem) t_fetch ->
  scalar_exact_board_ram_fetch_domain 0x80000000 cs s ram ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  sail_run effects (Sail.execute (sail_csr_decoded addr operand rd immediate op))
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), fetched_mem)
    Sail.RETIRE_SUCCESS (body, body_mem) t_exec ->
  ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None ->
  exists trace, sail_macro_step effects (input_step_no i) (input_exit_wait i) (fun _ => true)
    s mem false (tick_clock_state (successful_try_step_state body)) body_mem trace.
Proof.
  cbn zeta.
  intros Hmisa Hupdate Hactive_before Hpriv Hdispatch Hreenter Hfetch Hdomain Help Hexec Hactive_after Htrigger.
  set (board := sail_rva20s64_board_config 0x80000000).
  set (mem := mkSailPhysicalMemory rom ram) in *.
  set (sampled := sample_retirement_state s_irq).
  destruct (sail_scalar_exact_board_csr_fetch_setup 0x80000000 cs s rom ram s_irq ti
    _ fetched fetched_mem t_fetch Hmisa Hupdate Hpriv Help Hdomain Hfetch)
    as (Hpriv_sampled & _ & Help_fetched & _).
  destruct (sail_run_hart_active_scalar_csr_from_phases board (input_step_no i) sampled mem
    fetched fetched_mem body body_mem addr operand rd immediate op
    reentrant t_dispatch t_reenter t_fetch t_exec Hpriv_sampled Hdispatch Hreenter Hfetch Help_fetched Hexec)
    as (t_active & Hactive).
  destruct (sail_scalar_macro_retired_from_active board (input_step_no i) (input_exit_wait i)
    s mem s_irq body body_mem _ ti t_active Hupdate Hactive_before Hactive Hactive_after Htrigger)
    as (trace & Hrun).
  exists trace.
  exact Hrun.
Qed.

Theorem scalar_exact_board_epc_write_from_phases i s mem supervisor operand rd immediate :
  let board := sail_rva20s64_board_config 0x80000000 in
  let effects := sail_scalar_physical_effects board in
  let csr := scalar_epc_addr supervisor in
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  scalar_exact_board_csr_round_phases 0x80000000 i s mem csr operand rd immediate ST.CSRRW ->
  decode32 (encode_csr_raw csr operand rd immediate ST.CSRRW) =
    Some (scalar_epc_source_insn supervisor operand rd immediate) ->
  scalar_exact_board_observed_epc_write_input i s mem /\
  exists final final_mem trace,
    sail_macro_step effects (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem false final final_mem trace.
Proof.
  cbn zeta.
  intros Hexit Htick Hphases Hdecode.
  pose proof (scalar_exact_board_csr_phases_supply_observation 0x80000000 i s mem
    (scalar_epc_addr supervisor) operand rd immediate ST.CSRRW Hphases)
    as (Hpriv & Hobserve).
  split.
  - refine (conj Hexit (conj Htick (conj Hpriv _))).
    intros waiting final final_mem trace Hrun.
    destruct (Hobserve waiting final final_mem trace Hrun)
      as (info & Hobs & Hcompressed & Hraw).
    exists info, operand, rd, supervisor, immediate.
    refine (conj Hobs (conj Hcompressed _)). now rewrite Hraw.
  - destruct mem as [rom ram].
    destruct Hphases as (cs & s_irq & fetched & fetched_mem & body & body_mem &
      reentrant & ti & t_dispatch & t_reenter & t_fetch & t_exec & _ & Hmisa &
      Hupdate & Hactive_before & _ & Hdispatch & Hreenter & Hfetch & Hdomain &
      Help & Hexec & Hactive_after & Htrigger).
    destruct (sail_scalar_exact_board_csr_fixed_tick_endpoint cs rom ram i s s_irq
      fetched fetched_mem body body_mem (scalar_epc_addr supervisor) operand rd immediate ST.CSRRW
      reentrant ti t_dispatch t_reenter t_fetch t_exec
      Hmisa Hupdate Hactive_before Hpriv Hdispatch Hreenter Hfetch Hdomain Help Hexec Hactive_after Htrigger)
      as (trace & Hrun).
    exists (tick_clock_state (successful_try_step_state body)), body_mem, trace.
    rewrite Htick. exact Hrun.
Qed.
