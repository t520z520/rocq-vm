(** * The generated active step for scalar STORE *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge PCBridge
  MemComposition SailScalarPhysicalBus ScalarAccessActiveLoad ScalarAccessExecuteStore
  ScalarAccessPmaRangeComposition XRegBridge BoundaryOutcomeAgreement.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_run_hart_active_scalar_store bcfg s mem fetched fetched_mem s_body body_mem
    step_no w imm rs1 rs2 reentrant t_irq t_reenter t_fetch t_exec :
  let handle := sail_scalar_physical_effects bcfg in
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run handle (Sail.fetch tt)
    (s, mem) (ST.F_Base (encode_store w imm rs1 rs2)) (fetched, fetched_mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  sail_run handle (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1) (width_bytes_Z w))
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), fetched_mem)
    Sail.RETIRE_SUCCESS (s_body, body_mem) t_exec ->
  exists tr, sail_run handle (Sail.run_hart_active step_no)
    (s, mem)
    (ST.Step_Execute (ST.Retire_Success tt, active_store_instruction_info s w imm rs1 rs2 reentrant))
    (s_body, body_mem) tr.
Proof.
  intros handle Hirq Hreenter Hfetch Hno_landing Hexec.
  assert (Hdecode : sail_run handle (Sail.ext_decode (encode_store w imm rs1 rs2))
    (fetched, fetched_mem)
    (ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w))
    (fetched, fetched_mem) []).
  { rewrite (sail_decode_store w imm rs1 rs2). constructor. }
  eapply sail_run_hart_active_scalar_base.
  - intros T e [regs ram]. reflexivity.
  - intros; reflexivity.
  - intros; reflexivity.
  - exact Hirq.
  - exact Hreenter.
  - exact Hfetch.
  - exact Hdecode.
  - exact Hno_landing.
  - exact I.
  - exact Hexec.
Qed.

Theorem sail_run_hart_active_scalar_store_trap bcfg s mem fetched fetched_mem s_body body_mem
    step_no w imm rs1 rs2 reentrant t_irq t_reenter t_fetch t_exec priv ctx pc :
  let handle := sail_scalar_physical_effects bcfg in
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run handle (Sail.fetch tt)
    (s, mem) (ST.F_Base (encode_store w imm rs1 rs2)) (fetched, fetched_mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  sail_run handle (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1) (width_bytes_Z w))
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), fetched_mem)
    (ST.Trap (priv, ctx, pc)) (s_body, body_mem) t_exec ->
  exists tr, sail_run handle (Sail.run_hart_active step_no) (s, mem)
    (ST.Step_Execute (ST.Trap (priv, ctx, pc), active_store_instruction_info s w imm rs1 rs2 reentrant))
    (s_body, body_mem) tr.
Proof.
  intros handle Hirq Hreenter Hfetch Hlanding Hexec.
  assert (Hdecode : sail_run handle (Sail.ext_decode (encode_store w imm rs1 rs2))
    (fetched, fetched_mem) (ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w))
    (fetched, fetched_mem) []).
  { rewrite (sail_decode_store w imm rs1 rs2). constructor. }
  eapply sail_run_hart_active_scalar_base.
  - intros T e [regs ram]. reflexivity.
  - intros; reflexivity.
  - intros; reflexivity.
  - exact Hirq.
  - exact Hreenter.
  - exact Hfetch.
  - exact Hdecode.
  - exact Hlanding.
  - exact I.
  - exact Hexec.
Qed.

Theorem sail_run_hart_active_scalar_store_trap_from_virtual bcfg h s mem fetched fetched_mem
    addressed s_body body_mem step_no w (imm : mword 12) (rs1 rs2 : reg_id) reentrant ai va
    priv ctx pc t_irq t_reenter t_fetch t_info t_addr t_write :
  let handle := sail_scalar_physical_effects bcfg in
  let body_in := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let source := read_xreg h rs2 in
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run handle (Sail.fetch tt)
    (s, mem) (ST.F_Base (encode_store w imm rs1 rs2)) (fetched, fetched_mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  R_xregs h body_in ->
  sail_run handle (Sail.default_access_info (ST.Store ST.Data))
    (body_in, fetched_mem) ai (body_in, fetched_mem) t_info ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.sign_extend' 64 imm)
      (ST.Store ST.Data) ai (width_bytes_Z w))
    (body_in, fetched_mem) (ST.Ext_DataAddr_OK va) (addressed, fetched_mem) t_addr ->
  sail_run handle (Sail.vmem_write_addr va (width_bytes_Z w) (scalar_store_payload w source)
      (ST.Store ST.Data) ai false false false)
    (addressed, fetched_mem) (Values.Err (ST.Trap (priv, ctx, pc))) (s_body, body_mem) t_write ->
  exists reported trace,
    sail_run handle (Sail.run_hart_active step_no) (s, mem)
      (ST.Step_Execute (ST.Trap (priv, reported, pc),
        active_store_instruction_info s w imm rs1 rs2 reentrant)) (s_body, body_mem) trace /\
    sail_exception_outcome reported = sail_exception_outcome ctx /\
    ST.Trap (priv, reported, pc) = Sail.with_excinst_offset (ST.Trap (priv, ctx, pc)) va.
Proof.
  intros handle body_in source Hirq Hreenter Hfetch Hlanding Hx Hinfo Haddr Hfault.
  destruct (sail_rX_bits_runs reject_effects body_in rs2) as [source_trace Hsource].
  rewrite <- (Hx rs2) in Hsource.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg fetched_mem _ _ _ _ _ _ Hsource) as Hsource_board.
  destruct (sail_execute_store_trap_from_virtual handle ltac:(intros T e [regs m]; reflexivity)
    imm (ST.Regidx rs1) (ST.Regidx rs2) w source ai va priv ctx pc
    (body_in, fetched_mem) (body_in, fetched_mem) (addressed, fetched_mem) (s_body, body_mem)
    source_trace t_info t_addr t_write Hsource_board Hinfo Haddr Hfault) as (reported & Hexec & Hcause & Hoffset).
  destruct (sail_run_hart_active_scalar_store_trap bcfg s mem fetched fetched_mem s_body body_mem
    step_no w imm rs1 rs2 reentrant t_irq t_reenter t_fetch _ priv reported pc
    Hirq Hreenter Hfetch Hlanding Hexec) as [trace Hactive].
  exists reported, trace. auto.
Qed.
