(** Generated C.ADDI decode and body execution under the exact physical
    effect handler.  This isolates the pure register phases from the
    run_hart_active dispatch/fetch shell. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun PCBridge XRegBridge RvcDecode RvcAddiComposition
  SailScalarPhysicalBus SailPhysicalBus JumpAlignment DecodedBaseALU.


Local Lemma scalar_register_run_embeds_into_physical cfg mem A (m : ST.M A)
    s v s' tr :
  sail_run (with_registers reject_effects) m s v s' tr ->
  sail_run (sail_scalar_physical_effects cfg) m (s, mem) v (s', mem) tr.
Proof.
  apply (sail_run_embed (with_registers reject_effects)
    (sail_scalar_physical_effects cfg) (fun s => (s, mem))).
  intros U oc sr answer sr' H. destruct oc;
    cbn [with_registers reject_effects] in H; try discriminate;
    inversion H; subst; reflexivity.
Qed.

Theorem scalar_c_addi_physical_decode_and_body
    cfg mem h sampled half imm rd :
  R_xregs h sampled ->
  sail_misa_c_enabled sampled ->
  rvc_ci_fields half imm rd ->
  ST.Regidx rd <> ST.Regidx rvc_x0 ->
  exists decode_trace body_trace,
    sail_run (sail_scalar_physical_effects cfg)
      (Sail.ext_decode_compressed half) (sampled, mem)
      (ST.C_ADDI (imm, ST.Regidx rd)) (sampled, mem) decode_trace /\
    Sail.execute (ST.C_ADDI (imm, ST.Regidx rd)) =
      ST.returnM (ST.ExecuteAs
        (ST.ITYPE (@Sail.sign_extend' 6 12 imm,
          ST.Regidx rd, ST.Regidx rd, ST.ADDI))) /\
    sail_run (sail_scalar_physical_effects cfg)
      (ST.Defs.bind (Sail.execute (ST.C_ADDI (imm, ST.Regidx rd)))
        (fun r => match r with
                  | ST.ExecuteAs ins => Sail.execute ins
                  | _ => ST.returnM r
                  end))
      (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 2), mem)
      Sail.RETIRE_SUCCESS
      (sail_xwrite (put_sail_nextpc sampled
        (@add_vec_int 64 (sail_pc sampled) 2)) rd
        (base_alu_value
          (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd) h), mem)
      body_trace.
Proof.
  intros Hx Hc Hfields Hrd.
  destruct (sail_decode_c_addi_runs reject_effects sampled half imm rd
    Hc Hfields Hrd) as (td & Hd).
  set (entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 2)).
  assert (Hx_entry : R_xregs h entry).
  { intro r. unfold entry. rewrite nextpc_write_preserves_xread. exact (Hx r). }
  destruct (sail_execute_c_addi_body reject_effects h entry imm rd Hx_entry)
    as (tb & Hb).
  exists td, tb. split.
  - exact (scalar_register_run_embeds_into_physical cfg mem _ _ _ _ _ _ Hd).
  - split.
    + apply sail_execute_c_addi.
    + change (sail_run (sail_scalar_physical_effects cfg)
        (ST.Defs.bind (Sail.execute (ST.C_ADDI (imm, ST.Regidx rd)))
          (fun r => match r with
                    | ST.ExecuteAs ins => Sail.execute ins
                    | _ => ST.returnM r
                    end))
        (entry, mem) Sail.RETIRE_SUCCESS
        (sail_xwrite entry rd
          (base_alu_value
            (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd) h), mem) tb).
      exact (scalar_register_run_embeds_into_physical cfg mem _ _ _ _ _ _ Hb).
Qed.
