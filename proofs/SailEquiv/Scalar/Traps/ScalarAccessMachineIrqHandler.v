(** * Actual generated machine trap handler for any interrupt number *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart CSR.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailRunDeterminism SailIrqUpdate Bitfield TrapEquivEntry
  TrapEquivRegisters TrapEquivProjection TrapEquivMtiRun SailPostlude ClockBridge.
Open Scope Z_scope.
Import ListNotations.
Local Notation "m >>= k" := (ST.Defs.bind m k) (at level 50, left associativity).

Definition machine_irq_write_fragment (intr : ST.InterruptType) (pc : word64) : ST.M unit :=
  ST.Defs.read_reg mcause_mti_reg >>= fun m =>
  ST.Defs.write_reg mcause_mti_reg
    (MachineWord.update_slice m 63 (Z_to_bv 1 1)) >>= fun _ =>
  ST.Defs.read_reg mcause_mti_reg >>= fun m1 =>
  ST.Defs.write_reg mcause_mti_reg
    (MachineWord.update_slice m1 0 (Sail.zero_extend' 63 (Sail.trapCause_bits (ST.Interrupt intr)))) >>= fun _ =>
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

Definition machine_irq_post_state (intr : ST.InterruptType) (s : ST.regstate) (pc : word64) : ST.regstate :=
  let m := ST.register_lookup mcause_mti_reg s in
  let m1 := MachineWord.update_slice m 63 (Z_to_bv 1 1) in
  let m2 := MachineWord.update_slice m1 0
    (zero_extend' 63 (Sail.trapCause_bits (ST.Interrupt intr))) in
  let ms := ST.register_lookup mstatus_reg s in
  let p := ST.register_lookup priv_reg s in
  let ms1 := MachineWord.update_slice ms 7 (Sail._get_Mstatus_MIE ms) in
  let ms2 := MachineWord.update_slice ms1 3 (Z_to_bv 1 0) in
  let ms3 := MachineWord.update_slice ms2 11 (Sail.privLevel_to_bits p) in
  let ms4 := MachineWord.update_slice ms3 39
    (Sail.bool_to_bit (Sail.privLevel_is_virtual p)) in
  let ms5 := MachineWord.update_slice ms4 38 (Z_to_bv 1 0) in
  ST.register_set priv_reg ST.Machine
    (ST.register_set mepc_reg pc
      (ST.register_set mtinst_reg (MachineWord.zeros 64)
        (ST.register_set mtval2_reg (MachineWord.zeros 64)
          (ST.register_set mtval_reg (MachineWord.zeros 64)
            (ST.register_set mstatus_reg ms5
              (ST.register_set mstatus_reg ms4
                (ST.register_set mstatus_reg ms3
                  (ST.register_set mstatus_reg ms2
                    (ST.register_set mstatus_reg ms1
                      (ST.register_set mcause_mti_reg m2
                        (ST.register_set mcause_mti_reg m1 s))))))))))).

Lemma machine_irq_write_fragment_exact_run (intr : ST.InterruptType) (s : ST.regstate) (pc : word64) :
  exists tr, sail_run (with_registers reject_effects)
    (machine_irq_write_fragment intr pc) s tt
    (machine_irq_post_state intr s pc) tr.
Proof.
  eexists.
  unfold machine_irq_write_fragment, machine_irq_post_state.
  repeat frag_step.
  all: try (repeat (try (rewrite register_lookup_set_other by reflexivity);
                      try (rewrite register_lookup_set_same))).
  all: constructor.
Qed.


Definition gen_machine_irq_write_block (intr : ST.InterruptType) (pc : word64) : ST.M unit :=
  ST.Defs.read_reg mcause_mti_reg >>= fun w3 =>
  ST.Defs.write_reg mcause_mti_reg
    (update_subrange_vec_dec w3 (64 - 1) (64 - 1)
       (Sail.bool_to_bit (Sail.trapCause_is_interrupt (ST.Interrupt intr)))) >>= fun _ =>
  ST.Defs.read_reg mcause_mti_reg >>= fun w4 =>
  ST.Defs.write_reg mcause_mti_reg
    (update_subrange_vec_dec w4 (64 - 2) 0
       (Sail.zero_extend' (64 - 1) (Sail.trapCause_bits (ST.Interrupt intr)))) >>= fun _ =>
  ST.Defs.read_reg mstatus_reg >>= fun w5 =>
  ST.Defs.read_reg mstatus_reg >>= fun w6 =>
  ST.Defs.write_reg mstatus_reg
    (update_subrange_vec_dec w5 7 7 (Sail._get_Mstatus_MIE w6)) >>= fun _ =>
  ST.Defs.read_reg mstatus_reg >>= fun w7 =>
  ST.Defs.write_reg mstatus_reg
    (update_subrange_vec_dec w7 3 3 (Z_to_bv 1 0)) >>= fun _ =>
  ST.Defs.read_reg mstatus_reg >>= fun w8 =>
  ST.Defs.read_reg priv_reg >>= fun w9 =>
  ST.Defs.write_reg mstatus_reg
    (update_subrange_vec_dec w8 12 11 (Sail.privLevel_to_bits w9)) >>= fun _ =>
  ST.Defs.read_reg mstatus_reg >>= fun w10 =>
  (Sail.inVirtualPrivilege tt) >>= fun w11 =>
  ST.Defs.write_reg mstatus_reg
    (update_subrange_vec_dec w10 39 39 (Sail.bool_to_bit w11)) >>= fun _ =>
  ST.Defs.read_reg mstatus_reg >>= fun w12 =>
  ST.Defs.write_reg mstatus_reg
    (update_subrange_vec_dec w12 38 38 (Sail.bool_to_bit false)) >>= fun _ =>
  ST.Defs.write_reg mtval_reg (Sail.tval (Some (Sail.zeros' 64))) >>= fun _ =>
  ST.Defs.write_reg mtval2_reg (Sail.tval (None : option xlenbits)) >>= fun _ =>
  ST.Defs.write_reg mtinst_reg (Sail.tval (None : option xlenbits)) >>= fun _ =>
  ST.Defs.write_reg mepc_reg pc >>= fun _ =>
  ST.Defs.write_reg priv_reg ST.Machine.

Lemma gen_machine_irq_write_block_eq (intr : ST.InterruptType) (pc : word64) :
  gen_machine_irq_write_block intr pc = machine_irq_write_fragment intr pc.
Proof. unfold gen_machine_irq_write_block, machine_irq_write_fragment. cbn. reflexivity. Qed.

Definition gen_machine_irq_core (intr : ST.InterruptType) (pc : word64) : ST.M (mword 64) :=
  ST.Defs.read_reg priv_reg >>= fun prev_priv =>
  ST.Defs.bind (Sail.match_icount_triggers prev_priv false) (fun _ =>
  ST.Defs.bind (gen_machine_irq_write_block intr pc) (fun _ =>
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_Sdtrig) (fun w13 =>
  ST.Defs.bind (if w13 then Sail.tcontrol_trap_into_mmode tt else ST.returnM tt) (fun _ =>
  ST.Defs.bind (Sail.track_trap ST.Machine true (Sail.trapCause_bits (ST.Interrupt intr))) (fun _ =>
  ST.Defs.bind (ST.Defs.read_reg mcause_mti_reg) (fun w14 =>
  ST.Defs.bind (Sail.prepare_trap_vector ST.Machine w14) (fun tvec =>
  ST.Defs.bind (Sail.match_itrigger_triggers intr prev_priv ST.Machine)
    (fun _ => ST.returnM tvec)))))))).

Lemma trap_handler_machine_irq_eq (intr : ST.InterruptType) (pc : word64) :
  Sail.trap_handler_inner ST.Machine (ST.Interrupt intr) pc =
  gen_machine_irq_core intr pc.
Proof.
  unfold Sail.trap_handler_inner, gen_machine_irq_core, gen_machine_irq_write_block.
  cbn [Sail.get_config_print_exception Sail.get_config_print_interrupt
       Sail.hartSupports Sail.currentlyEnabled Sail.prevent_reentrance
       Sail.generate_trap_event Sail.generate_event
       Sail.zicfilp_preserve_elp_on_trap Sail.reset_elp Sail.inVirtualPrivilege
       Instances.generic_neq Instances.generic_eq bool_decide decide_rel
       ST.Defs.bind0].
  reflexivity.
Qed.


Definition generated_machine_irq_cause intr (s : ST.regstate) : word64 :=
  MachineWord.update_slice
    (MachineWord.update_slice (ST.register_lookup mcause_mti_reg s) 63 (Z_to_bv 1 1))
    0 (Sail.zero_extend' 63 (Sail.trapCause_bits (ST.Interrupt intr))).

Lemma machine_irq_post_state_mcause intr s pc :
  ST.register_lookup mcause_mti_reg (machine_irq_post_state intr s pc) =
    generated_machine_irq_cause intr s.
Proof.
  unfold machine_irq_post_state, generated_machine_irq_cause. cbn beta zeta.
  repeat rewrite register_lookup_set_other by reflexivity.
  apply register_lookup_set_same.
Qed.
Lemma gen_machine_irq_core_run (intr : ST.InterruptType) (s : ST.regstate) (pc dest : word64)
    (H : tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg s) (generated_machine_irq_cause intr s) = Some dest) :
  exists tr, sail_run (with_registers reject_effects)
    (gen_machine_irq_core intr pc) s dest (machine_irq_post_state intr s pc) tr.
Proof.
  set (post := machine_irq_post_state intr s pc).
  assert (Hpost_mtvec :
    ST.register_lookup TrapEquivEntry.sail_mtvec_reg post =
    ST.register_lookup TrapEquivEntry.sail_mtvec_reg s).
  { subst post. unfold machine_irq_post_state, TrapEquivEntry.sail_mtvec_reg. cbn.
    repeat rewrite register_lookup_set_other by reflexivity.
    reflexivity. }
  assert (Hpost_mcause :
    ST.register_lookup mcause_mti_reg post = generated_machine_irq_cause intr s).
  { unfold post. apply machine_irq_post_state_mcause. }
  assert (Htvec :
    tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg post) (generated_machine_irq_cause intr s) = Some dest).
  { rewrite Hpost_mtvec. exact H. }
  destruct (read_reg_runs reject_effects s priv_reg) as [t1 h1].
  destruct (match_icount_runs reject_effects s
    (ST.register_lookup priv_reg s) false) as [t2 h2].
  destruct (machine_irq_write_fragment_exact_run intr s pc) as [t3 h3].
  assert (h3' : sail_run (with_registers reject_effects)
    (gen_machine_irq_write_block intr pc) s tt post t3).
  { rewrite gen_machine_irq_write_block_eq. exact h3. }
  destruct (track_trap_machine_runs reject_effects post (Sail.trapCause_bits (ST.Interrupt intr)))
    as [t4 h4].
  destruct (read_reg_runs reject_effects post mcause_mti_reg) as [t5 h5].
  rewrite Hpost_mcause in h5.
  destruct (prepare_trap_vector_machine_runs reject_effects post (generated_machine_irq_cause intr s) dest Htvec)
    as [t6 h6].
  destruct (match_itrigger_runs reject_effects post intr
    (ST.register_lookup priv_reg s) ST.Machine) as [t7 h7].
  eexists.
  unfold gen_machine_irq_core.
  eapply sail_run_bind with (tr1 := t1).
  { exact h1. }
  cbn beta iota.
  eapply sail_run_bind with (tr1 := t2).
  { exact h2. }
  cbn beta iota.
  eapply sail_run_bind with (tr1 := t3).
  { exact h3'. }
  cbn beta iota.
  eapply sail_run_bind with (tr1 := []).
  { rewrite ce_sdtrig. constructor. }
  cbn beta iota.
  eapply sail_run_bind with (tr1 := []).
  { constructor. }
  cbn beta iota.
  eapply sail_run_bind with (tr1 := t4).
  { exact h4. }
  cbn beta iota.
  eapply sail_run_bind with (tr1 := t5).
  { exact h5. }
  cbn beta iota.
  eapply sail_run_bind with (tr1 := t6).
  { exact h6. }
  cbn beta iota.
  eapply sail_run_bind with (tr1 := t7).
  { exact h7. }
  cbn beta iota.
  constructor.
Qed.


Theorem sail_trap_handler_machine_irq_run intr s pc dest :
  Sail.tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg s)
    (generated_machine_irq_cause intr s) = Some dest ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Machine (ST.Interrupt intr) pc)
    s dest (machine_irq_post_state intr s pc) tr.
Proof.
  rewrite trap_handler_machine_irq_eq. apply gen_machine_irq_core_run.
Qed.
