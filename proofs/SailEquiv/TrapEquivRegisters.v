(* Checked generated-code fragments for machine trap register writes.

   [trap_machine_write_fragment] is the MTI machine-mode write sequence
   extracted from [Sail.trap_handler_inner]: mcause (interrupt bit then cause
   bits), mstatus (MPIE/MIE/MPP/MPV/GVA fields as emitted by the generated
   code), mtval/mtval2/mtinst, mepc, and cur_privilege.  The generated
   handler also contains control/vector and trigger tails; those are not
   composed here.  [track_trap_machine_runs] checks the actual generated
   trigger-tracking path under disabled Sdtrig. *)

From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate Bitfield TrapEquivEntry ExecEquiv_Jump.
Open Scope Z_scope.
Import ListNotations.
Local Notation "m >>= k" := (ST.Defs.bind m k) (at level 50, left associativity).
Definition mcause_mti_reg : ST.register := ST.R_bitvector_64 ST.mcause.
Definition mstatus_reg : ST.register := ST.R_bitvector_64 ST.mstatus.
Definition mepc_reg : ST.register := ST.R_bitvector_64 ST.mepc.
Definition mtval_reg : ST.register := ST.R_bitvector_64 ST.mtval.
Definition mtval2_reg : ST.register := ST.R_bitvector_64 ST.mtval2.
Definition mtinst_reg : ST.register := ST.R_bitvector_64 ST.mtinst.
Definition priv_reg : ST.register := ST.R_Privilege ST.cur_privilege.
Definition trap_machine_write_fragment (pc : word64) : ST.M unit :=
  ST.Defs.read_reg mcause_mti_reg >>= fun m =>
  ST.Defs.write_reg mcause_mti_reg
    (MachineWord.update_slice m 63 (Z_to_bv 1 1)) >>= fun _ =>
  ST.Defs.read_reg mcause_mti_reg >>= fun m1 =>
  ST.Defs.write_reg mcause_mti_reg
    (MachineWord.update_slice m1 0 (Sail.zero_extend' 63 (Z_to_bv 6 7 : mword 6))) >>= fun _ =>
  ST.Defs.read_reg mstatus_reg >>= fun x2 =>
  ST.Defs.read_reg mstatus_reg >>= fun x3 =>
  ST.Defs.write_reg mstatus_reg
    (MachineWord.update_slice x2 7 (Sail._get_Mstatus_MIE x3)) >>= fun _ =>
  ST.Defs.read_reg mstatus_reg >>= fun x4 =>
  ST.Defs.write_reg mstatus_reg
    (MachineWord.update_slice x4 3 (Z_to_bv 1 0 : mword 1)) >>= fun _ =>
  ST.Defs.read_reg mstatus_reg >>= fun x5 =>
  ST.Defs.read_reg priv_reg >>= fun x6 =>
  ST.Defs.write_reg mstatus_reg
    (MachineWord.update_slice x5 11 (Sail.privLevel_to_bits x6)) >>= fun _ =>
  ST.Defs.read_reg mstatus_reg >>= fun x7 =>
  ST.Defs.read_reg priv_reg >>= fun x8 =>
  ST.Defs.write_reg mstatus_reg
    (MachineWord.update_slice x7 39
      (Sail.bool_to_bit (Sail.privLevel_is_virtual x8))) >>= fun _ =>
  ST.Defs.read_reg mstatus_reg >>= fun x9 =>
  ST.Defs.write_reg mstatus_reg
    (MachineWord.update_slice x9 38 (Z_to_bv 1 0 : mword 1)) >>= fun _ =>
  ST.Defs.write_reg mtval_reg (MachineWord.zeros 64) >>= fun _ =>
  ST.Defs.write_reg mtval2_reg (MachineWord.zeros 64) >>= fun _ =>
  ST.Defs.write_reg mtinst_reg (MachineWord.zeros 64) >>= fun _ =>
  ST.Defs.write_reg mepc_reg pc >>= fun _ =>
  ST.Defs.write_reg priv_reg ST.Machine.
Lemma bind_returnM_frag {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.
Ltac frag_step :=
  first [
    econstructor; [reflexivity |]; cbn beta iota zeta
  | rewrite bind_returnM_frag; cbn beta iota zeta
  ].
Lemma trap_machine_write_fragment_runs (s : ST.regstate) (pc : word64) :
  exists s' tr, sail_run (with_registers reject_effects)
    (trap_machine_write_fragment pc) s tt s' tr.
Proof.
  eexists. eexists.
  repeat frag_step.
  constructor.
Qed.

(* Sdtrig disabled makes the generated trigger bookkeeping a no-op; this is a
   checked run of the actual [Sail.track_trap] machine path. *)
Lemma track_trap_machine_runs fallback s cause :
  exists tr, sail_run (with_registers fallback)
    (Sail.track_trap ST.Machine true cause) s tt s tr.
Proof.
  eexists. eapply run_sail_sound with (fuel := 100%nat).
  vm_compute. reflexivity.
Qed.
