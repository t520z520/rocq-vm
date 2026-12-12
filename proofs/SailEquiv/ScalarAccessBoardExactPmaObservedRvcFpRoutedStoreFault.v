(** * Invert an observed active RVC floating-point store execution *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv PCBridge ClockBridge SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ScalarAccessFpStoreExecution ScalarAccessUpdateMip SailRunDeterminism ScalarAccessActiveRvcInversion RvcAddiComposition JumpAlignment SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ScalarAccessMacroObservation BoundaryOutcomeAgreement SeqMacroOutcome.

Import ListNotations.
Open Scope Z_scope.

(** The active-instruction inversion shared by compressed FSW/FSD observers.
    The execution result is left explicit so callers can feed it to the
    appropriate scalar store fault inversion. *)
Theorem scalar_rvc_fp_store_active_execution_core
    board step_no sampled mem fetched half compressed instruction
    t_irq t_fetch observed executed t_active
    (Hc : sail_misa_c_enabled fetched)
    (Hdecode : exists tr,
      sail_run (with_registers reject_effects) (Sail.ext_decode_compressed half)
        fetched compressed fetched tr)
    (Hlower : Sail.execute compressed = ST.returnM (ST.ExecuteAs instruction))
    (Hirq : sail_run (sail_scalar_physical_effects board)
      (Sail.dispatchInterrupt (ST.register_lookup RocqVMProofs.SailEquiv.ClockBridge.sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) t_irq)
    (Hreenter : sail_run (sail_scalar_physical_effects board)
      (Sail.prevent_reentrance ST.TA_Breakpoint
        (ST.register_lookup RocqVMProofs.SailEquiv.ClockBridge.sail_priv_reg sampled))
      (sampled, mem) false (sampled, mem) [])
    (Hfetch : sail_run (sail_scalar_physical_effects board)
      (Sail.fetch tt) (sampled, mem) (ST.F_RVC half) (fetched, mem) t_fetch)
    (Help : ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0"))
    (Hactive : sail_run (sail_scalar_physical_effects board)
      (Sail.run_hart_active step_no) (sampled, mem)
      executed (observed, mem) t_active) :
    exists outcome t_exec,
      sail_run (sail_scalar_physical_effects board) (Sail.execute instruction)
        (put_sail_nextpc fetched (@add_vec_int 64%Z (sail_pc fetched) 2), mem)
        outcome (observed, mem) t_exec /\
      executed = ST.Step_Execute
        (outcome, active_rvc_redirect_info half sampled compressed instruction false).
Proof.
  intros.
  pose proof (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sampled mem fetched half compressed instruction false t_irq [] t_fetch
    executed (observed, mem) t_active Hc Hdecode Hlower Hirq Hreenter Hfetch Help Hactive)
    as Hinv.
  destruct Hinv as (outcome & t_exec & Hexec & Hstep).
  exists outcome, t_exec. split; assumption.
Qed.

(** C.FSD and C.FSDSP share the same expanded FSD operation. Once its store
    fault run is known, the active RVC observer fixes the complete active-step
    result, including the compressed instruction metadata and 2-byte PC step. *)
Theorem scalar_rvc_fsd_store_width_fault_active_observed
    `{FloatOps} board step_no sampled mem fetched half rs src (imm : bv 12)
    compressed t_irq t_fetch observed executed t_active reported body mem_after t_write
    (Hdecoded : decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)))
    (Hc : sail_misa_c_enabled fetched)
    (Hdecode : exists tr,
      sail_run (with_registers reject_effects) (Sail.ext_decode_compressed half)
        fetched compressed fetched tr)
    (Hlower : Sail.execute compressed =
      ST.returnM (ST.ExecuteAs (scalar_sail_fp_store Fp64 imm rs src)))
    (Hirq : sail_run (sail_scalar_physical_effects board)
      (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) t_irq)
    (Hreenter : sail_run (sail_scalar_physical_effects board)
      (Sail.prevent_reentrance ST.TA_Breakpoint
        (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) false (sampled, mem) [])
    (Hfetch : sail_run (sail_scalar_physical_effects board)
      (Sail.fetch tt) (sampled, mem) (ST.F_RVC half) (fetched, mem) t_fetch)
    (Help : ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0"))
    (Hactive : sail_run (sail_scalar_physical_effects board)
      (Sail.run_hart_active step_no) (sampled, mem)
      executed (observed, mem) t_active)
    (Hwrite : sail_run (sail_scalar_physical_effects board)
      (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
      (put_sail_nextpc fetched (@add_vec_int 64%Z (sail_pc fetched) 2), mem)
      (ST.Trap (ST.register_lookup sail_priv_reg body, reported,
        sail_pc body)) (body, mem_after) t_write) :
  exists t_exec,
    sail_run (sail_scalar_physical_effects board)
      (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
      (put_sail_nextpc fetched (@add_vec_int 64%Z (sail_pc fetched) 2), mem)
      (ST.Trap (ST.register_lookup sail_priv_reg body, reported,
        sail_pc body)) (observed, mem) t_exec /\
    executed = ST.Step_Execute
      (ST.Trap (ST.register_lookup sail_priv_reg body, reported,
        sail_pc body), active_rvc_redirect_info half sampled compressed
          (scalar_sail_fp_store Fp64 imm rs src) false).
Proof.
  intros.
  destruct (scalar_rvc_fp_store_active_execution_core board step_no sampled mem fetched
    half compressed (scalar_sail_fp_store Fp64 imm rs src) t_irq t_fetch observed
    executed t_active Hc Hdecode Hlower Hirq Hreenter Hfetch Help Hactive)
    as (outcome & t_exec & Hexec & Hstep).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexec Hwrite)
    as (Houtcome & Hstate & _).
  subst outcome. injection Hstate as Hstate_regs Hstate_mem.
  subst body mem_after.
  exists t_exec. split; [exact Hexec|exact Hstep].
Qed.

(** The active FSD fault determines the trap outcome observed by the enclosing
    scalar macro once the sampled interrupt update and active hart frame are
    supplied. *)
Theorem scalar_rvc_fsd_store_width_fault_macro_observed
    `{FloatOps} board step_no h s s_irq sampled mem fetched half rs src (imm : bv 12)
    compressed t_update t_irq t_fetch observed executed t_active reported body mem_after t_write
    waiting final final_mem trace
    (Hdecoded : decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)))
    (Hc : sail_misa_c_enabled fetched)
    (Hdecode : exists tr,
      sail_run (with_registers reject_effects) (Sail.ext_decode_compressed half)
        fetched compressed fetched tr)
    (Hlower : Sail.execute compressed =
      ST.returnM (ST.ExecuteAs (scalar_sail_fp_store Fp64 imm rs src)))
    (Hupdate : sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt)
      (s, mem) tt (s_irq, mem) t_update)
    (Hirq : sail_run (sail_scalar_physical_effects board)
      (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) t_irq)
    (Hreenter : sail_run (sail_scalar_physical_effects board)
      (Sail.prevent_reentrance ST.TA_Breakpoint
        (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) false (sampled, mem) [])
    (Hfetch : sail_run (sail_scalar_physical_effects board)
      (Sail.fetch tt) (sampled, mem) (ST.F_RVC half) (fetched, mem) t_fetch)
    (Help : ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0"))
    (Hactive : sail_run (sail_scalar_physical_effects board)
      (Sail.run_hart_active step_no) (sampled, mem)
      executed (observed, mem) t_active)
    (Hwrite : sail_run (sail_scalar_physical_effects board)
      (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
      (put_sail_nextpc fetched (@add_vec_int 64%Z (sail_pc fetched) 2), mem)
      (ST.Trap (ST.register_lookup sail_priv_reg body, reported, sail_pc body))
      (body, mem_after) t_write)
    (Hrel : R_hart h s)
    (Hwait : hart_wait h = false)
    (Hirq_active : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt)
    (Hsampled : sampled = sample_retirement_state s_irq)
    (Hrun : sail_macro_step (sail_scalar_physical_effects board) step_no false
      (fun _ => true) s mem waiting final final_mem trace) :
  sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) step_no false
    s mem waiting trace (sail_exception_outcome reported).
Proof.
  intros.
  destruct (scalar_rvc_fsd_store_width_fault_active_observed board step_no sampled mem
    fetched half rs src imm compressed t_irq t_fetch observed executed t_active reported
    body mem_after t_write Hdecoded Hc Hdecode Hlower Hirq Hreenter Hfetch Help Hactive Hwrite)
    as (t_exec & Hexec & Htyped).
  rewrite Hsampled in Hactive.
  assert (Houtcome : sail_architectural_outcome
      (ST.register_lookup SailPostlude.sail_hart_state_reg s) executed =
      Some (sail_exception_outcome reported)).
  { rewrite (R_hart_active h s Hrel Hwait), Htyped. reflexivity. }
  eapply sail_scalar_macro_observes_active;
    [exact Hupdate|exact Hirq_active|exact Hactive|exact Hrun|exact Houtcome].
Qed.
