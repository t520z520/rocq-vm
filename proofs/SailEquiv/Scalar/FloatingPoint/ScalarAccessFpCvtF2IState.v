(** * F2I conversion state, selected rounding mode, and result kernel *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude HartStateEquiv
  FloatEquiv_Cvt FloatEquiv_Freg FloatEquiv_Dirty ScalarAccessFpBinaryState
  ScalarAccessFpCompareState ScalarAccessFpCvtF2I MachineRegisterEquiv.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Theorem scalar_sail_fp_f2i_state_agrees fallback h s fmt ifmt rm_in rm_vm rd rs1 :
  let raw_rm := Sail.encdec_rounding_mode_forwards rm_in in
  R_hart h s ->
  resolve_rm raw_rm (csr_fcsr (hart_csr h)) = Some rm_vm ->
  exists flags value trace,
    (match fmt with
     | Fp32 => vm_f2i_S ifmt rm_vm
         (unbox_f32 (sail_fread s rs1))
     | Fp64 => vm_f2i_D ifmt rm_vm (sail_fread s rs1)
     end) = (flags, value) /\
    sail_run (with_registers fallback)
      (Sail.execute (scalar_fp_f2i_sail_instr_for fmt ifmt rd rs1 rm_in))
      s Sail.RETIRE_SUCCESS (scalar_fp_compare_sail_body s rd value flags) trace /\
    eval_fp_to_int_instr h (I_FCvtFToI fmt ifmt raw_rm rd rs1) = Some (flags, value) /\
    R_hart (scalar_fp_compare_source_body h rd value flags)
      (scalar_fp_compare_sail_body s rd value flags).
Proof.
  intros raw_rm Hrel Hresolve.
  pose proof (R_hart_fcsr _ _ Hrel) as Hfcsr.
  pose proof (R_hart_fregs _ _ Hrel) as Hfregs.
  pose proof (scalar_fp_select_rounding_agrees fallback (hart_csr h) s rm_in
    rm_vm Hfcsr Hresolve) as Hselect.
  pose proof (scalar_fp_sail_rm_bits rm_vm) as Hround.
  assert (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false).
  { change (Sail.privLevel_is_virtual (ST.register_lookup SailPostlude.sail_priv_reg s) = false).
    pose proof (R_hart_privilege _ _ Hrel) as Hp. unfold R_privilege in Hp.
    rewrite Hp. destruct (hart_priv h); reflexivity. }
  destruct fmt.
  - destruct (vm_f2i_S ifmt rm_vm
      (unbox_f32 (sail_fread s rs1))) as [flags value] eqn:Heval.
    destruct (scalar_sail_fp_f2i_s_body_agrees fallback h s ifmt rm_in raw_rm
      rm_vm (scalar_fp_sail_rm rm_vm)
      rd rs1 flags value Hrel Hresolve Hround Hselect Hvirt Heval)
      as (trace & Hrun & Hsource & Hrelated).
    exists flags, value, trace. split; [reflexivity|].
    split; [exact Hrun|]. split; assumption.
  - destruct (vm_f2i_D ifmt rm_vm (sail_fread s rs1))
      as [flags value] eqn:Heval.
    destruct (scalar_sail_fp_f2i_d_body_agrees fallback h s ifmt rm_in raw_rm
      rm_vm (scalar_fp_sail_rm rm_vm)
      rd rs1 flags value Hrel Hresolve Hround Hselect Hvirt Heval)
      as (trace & Hrun & Hsource & Hrelated).
    exists flags, value, trace. split; [reflexivity|].
    split; [exact Hrun|]. split; assumption.
Qed.
