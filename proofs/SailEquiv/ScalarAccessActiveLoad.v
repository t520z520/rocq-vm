(** * The generated active step for scalar LOAD *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  ClockBridge PCBridge ActiveOpImm MemComposition SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessExecuteLoad BoundaryOutcomeAgreement.

Import ListNotations.
Open Scope Z_scope.

Local Ltac scalar_active_reg Hnoextra Hread :=
  eapply run_lift_then_catch; [exact Hnoextra |
    econstructor; [apply Hread | constructor] | cbn beta iota zeta].

Local Ltac scalar_active_step Hnoextra Hrun :=
  eapply run_lift_then_catch; [exact Hnoextra | exact Hrun | cbn beta iota zeta].

(** The base-instruction shell reads PC and writes nextPC after fetch and
    decode. Both may change the state. The instruction metadata retains
    the privilege sampled before fetch. *)
Theorem sail_run_hart_active_scalar_base {B : Type}
    (handle : effect_handler_on (ST.regstate * B))
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (read_reg : forall r kind s b,
      handle _ (SI.RegRead r kind) (s, b) = Some (ST.register_lookup r s, (s, b)))
    (write_reg : forall r kind value s b,
      handle _ (SI.RegWrite r kind value) (s, b) = Some (tt, (ST.register_set r value s, b)))
    s b fetched bfetched decoded bdecoded s_body b_body step_no word instruction
    reentrant t_irq t_reenter t_fetch t_decode t_exec {outcome : ST.ExecutionResult} :
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, b) None (s, b) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, b) reentrant (s, b) t_reenter ->
  sail_run handle (Sail.fetch tt)
    (s, b) (ST.F_Base word) (fetched, bfetched) t_fetch ->
  sail_run handle (Sail.ext_decode word)
    (fetched, bfetched) instruction (decoded, bdecoded) t_decode ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) decoded = ('b"0") ->
  (match outcome with ST.ExecuteAs _ => False | _ => True end) ->
  sail_run handle (Sail.execute instruction)
    (put_sail_nextpc decoded (@add_vec_int 64 (sail_pc decoded) 4), bdecoded)
    outcome (s_body, b_body) t_exec ->
  exists tr, sail_run handle (Sail.run_hart_active step_no)
    (s, b)
    (ST.Step_Execute (outcome, active_base_instruction_info s word instruction reentrant))
    (s_body, b_body) tr.
Proof.
  intros Hirq Hreenter Hfetch Hdecode Help Hdirect Hexec.
  assert (Hlanding : exists tr, sail_run handle (Sail.is_landing_pad_expected tt)
    (decoded, bdecoded) false (decoded, bdecoded) tr).
  { eexists. unfold Sail.is_landing_pad_expected.
    econstructor; [apply read_reg |]. cbn beta. rewrite Help. constructor. }
  destruct Hlanding as [tlp Hlp].
  unfold Sail.run_hart_active.
  eexists.
  scalar_active_reg no_extra read_reg.
  rewrite MemComposition.pending_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  scalar_active_reg no_extra read_reg. scalar_active_step no_extra Hirq.
  try rewrite mr_seq_return.
  scalar_active_reg no_extra read_reg. scalar_active_reg no_extra read_reg.
  unfold Sail.inVirtualPrivilege. scalar_active_reg no_extra read_reg.
  rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  scalar_active_reg no_extra read_reg.
  scalar_active_step no_extra Hreenter. scalar_active_step no_extra Hfetch.
  cbn [Sail.ext_fetch_hook Sail.sail_instr_announce Sail.fetch_callback].
  scalar_active_reg no_extra read_reg. scalar_active_reg no_extra read_reg.
  scalar_active_reg no_extra read_reg.
  unfold Sail.inVirtualPrivilege. scalar_active_reg no_extra read_reg.
  rewrite MemComposition.memory_trigger_before_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  scalar_active_step no_extra Hdecode.
  cbn [Sail.get_config_print_instr]. repeat rewrite mr_seq_return.
  unfold ST.Defs.and_boolM.
  eapply run_lift_then_catch2; [exact no_extra | exact Hlp |].
  cbn beta iota zeta. rewrite mr_bind_returnm.
  scalar_active_reg no_extra read_reg.
  eapply run_lift_then_catch2; [exact no_extra | |].
  { econstructor; [apply write_reg | constructor]. }
  cbn beta iota zeta.
  scalar_active_step no_extra Hexec.
  destruct outcome; try contradiction; constructor.
Qed.

Local Theorem sail_run_hart_active_scalar_load_direct bcfg s mem fetched fetched_mem s_body body_mem
    step_no w signed imm rs rd reentrant t_irq t_reenter t_fetch t_exec (outcome : ST.ExecutionResult) :
  let handle := sail_scalar_physical_effects bcfg in
  (w = W8 -> signed = true) ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run handle (Sail.fetch tt)
    (s, mem) (ST.F_Base (encode_load w signed imm rs rd)) (fetched, fetched_mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  (match outcome with ST.ExecuteAs _ => False | _ => True end) ->
  sail_run handle (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) (negb signed) (width_bytes_Z w))
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), fetched_mem)
    outcome (s_body, body_mem) t_exec ->
  exists tr, sail_run handle (Sail.run_hart_active step_no)
    (s, mem) (ST.Step_Execute (outcome, active_load_instruction_info s w signed imm rs rd reentrant))
    (s_body, body_mem) tr.
Proof.
  intros handle Hwidth Hirq Hreenter Hfetch Hno_landing Hdirect Hexec.
  assert (Hdecode : sail_run handle (Sail.ext_decode (encode_load w signed imm rs rd))
    (fetched, fetched_mem)
    (ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, negb signed, width_bytes_Z w))
    (fetched, fetched_mem) []).
  { rewrite (sail_decode_load w signed imm rs rd Hwidth). constructor. }
  eapply sail_run_hart_active_scalar_base.
  - intros T e [regs ram]. reflexivity.
  - intros; reflexivity.
  - intros; reflexivity.
  - exact Hirq.
  - exact Hreenter.
  - exact Hfetch.
  - exact Hdecode.
  - exact Hno_landing.
  - exact Hdirect.
  - exact Hexec.
Qed.

Theorem sail_run_hart_active_scalar_load bcfg s mem fetched fetched_mem s_body body_mem
    step_no w signed imm rs rd reentrant t_irq t_reenter t_fetch t_exec :
  let handle := sail_scalar_physical_effects bcfg in
  (w = W8 -> signed = true) ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run handle (Sail.fetch tt)
    (s, mem) (ST.F_Base (encode_load w signed imm rs rd)) (fetched, fetched_mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  sail_run handle (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) (negb signed) (width_bytes_Z w))
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4), fetched_mem)
    Sail.RETIRE_SUCCESS (s_body, body_mem) t_exec ->
  exists tr, sail_run handle (Sail.run_hart_active step_no)
    (s, mem) (ST.Step_Execute (ST.Retire_Success tt, active_load_instruction_info s w signed imm rs rd reentrant))
    (s_body, body_mem) tr.
Proof.
  intros handle Hwidth Hirq Hreenter Hfetch Hlanding Hexec.
  eapply sail_run_hart_active_scalar_load_direct; try eassumption. exact I.
Qed.

Theorem sail_run_hart_active_scalar_load_trap_from_virtual bcfg s mem fetched fetched_mem
    addressed s_body body_mem step_no w signed (imm : mword 12) (rs rd : reg_id) reentrant t_irq t_reenter t_fetch
    ai va priv ctx pc t_info t_addr t_read :
  let handle := sail_scalar_physical_effects bcfg in
  let body_in := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  (w = W8 -> signed = true) ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run handle (Sail.fetch tt)
    (s, mem) (ST.F_Base (encode_load w signed imm rs rd)) (fetched, fetched_mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  sail_run handle (Sail.default_access_info (ST.Load ST.Data))
    (body_in, fetched_mem) ai (body_in, fetched_mem) t_info ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm)
      (ST.Load ST.Data) ai (width_bytes_Z w))
    (body_in, fetched_mem) (ST.Ext_DataAddr_OK va) (addressed, fetched_mem) t_addr ->
  sail_run handle (Sail.vmem_read_addr va (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
    (addressed, fetched_mem) (Values.Err (ST.Trap (priv, ctx, pc))) (s_body, body_mem) t_read ->
  exists reported trace,
    sail_run handle (Sail.run_hart_active step_no) (s, mem)
      (ST.Step_Execute (ST.Trap (priv, reported, pc),
        active_load_instruction_info s w signed imm rs rd reentrant)) (s_body, body_mem) trace /\
    sail_exception_outcome reported = sail_exception_outcome ctx /\
    ST.Trap (priv, reported, pc) = Sail.with_excinst_offset (ST.Trap (priv, ctx, pc)) va.
Proof.
  intros handle body_in Hwidth Hirq Hreenter Hfetch Hlanding Hinfo Haddr Hfault.
  destruct (sail_execute_load_trap_from_virtual handle ltac:(intros T e [regs m]; reflexivity)
    imm (ST.Regidx rs) (ST.Regidx rd) (negb signed) w ai va priv ctx pc
    (body_in, fetched_mem) (addressed, fetched_mem) (s_body, body_mem)
    t_info t_addr t_read Hinfo Haddr Hfault) as (reported & Hexec & Hcause & Hoffset).
  destruct (sail_run_hart_active_scalar_load_direct bcfg s mem fetched fetched_mem s_body body_mem
    step_no w signed imm rs rd reentrant t_irq t_reenter t_fetch _ (ST.Trap (priv, reported, pc))
    Hwidth Hirq Hreenter Hfetch Hlanding I Hexec) as [trace Hactive].
  exists reported, trace. auto.
Qed.
