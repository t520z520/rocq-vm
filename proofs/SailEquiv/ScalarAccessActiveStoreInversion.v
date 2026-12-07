(** * Recover the actual STORE body after a matched base fetch *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge PCBridge MemComposition
  SailScalarPhysicalBus ScalarAccessActiveBaseInversion ActiveOpImm.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_run_hart_active_matched_store_execution_inversion bcfg step_no
    s mem fetched fetched_mem w imm rs1 rs2 reentrant t_irq t_reenter t_fetch observed final trace :
  let handle := sail_scalar_physical_effects bcfg in
  let raw := encode_store w imm rs1 rs2 in
  let instr := ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w) in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Base raw) (fetched, fetched_mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  sail_run handle (Sail.run_hart_active step_no) (s, mem) observed final trace ->
  exists executed outcome t_exec,
    sail_run handle (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1) (width_bytes_Z w))
      (body, fetched_mem) outcome executed t_exec /\
    match outcome with
    | ST.ExecuteAs _ => True
    | _ => observed = ST.Step_Execute
          (outcome, active_base_instruction_info s raw instr reentrant) /\ final = executed
    end.
Proof.
  intros handle raw instr body Hirq Hreenter Hfetch Hlanding Hrun.
  assert (Hdecode : sail_run handle (Sail.ext_decode raw)
    (fetched, fetched_mem) instr (fetched, fetched_mem) []).
  { unfold raw. rewrite (sail_decode_store w imm rs1 rs2). constructor. }
  exact (sail_run_hart_active_matched_base_execution_inversion bcfg step_no s mem
    fetched fetched_mem fetched fetched_mem raw instr reentrant
    t_irq t_reenter t_fetch [] observed final trace Hirq Hreenter Hfetch Hdecode Hlanding Hrun).
Qed.
