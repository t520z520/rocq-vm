(* Full Sail run of [trap_handler_inner] for the machine timer interrupt.

   The generated [Sail.trap_handler_inner] uses [returnM]/closed queries for
   printing, [hartSupports Ext_Zicfilp], [prevent_reentrance] with
   [No_reentrancy_support], and [currentlyEnabled Ext_Sdtrig]/[Ext_H]; all of
   those reduce without state effects.  [match_icount_triggers] and
   [match_itrigger_triggers] therefore reduce to [returnM tt].  The checked
   machine write block is definitionally equal to
   [TrapEquivRegisters.trap_machine_write_fragment].

   The main result gives an exact run ending in
   [TrapEquivProjection.trap_machine_post_state] for any [s] and [pc] whose
   [tvec_addr] target is [dest], and shows that the same post-state is reached
   by [trap_machine_write_fragment pc].  Projection lemmas expose mcause,
   mstatus MPIE/MIE/MPP, mepc, mtval, cur_privilege, and frame the hart,
   trigger-index, minstret and mtime registers. *)

From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart CSR.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailRunDeterminism SailIrqUpdate Bitfield TrapEquivEntry
  TrapEquivRegisters TrapEquivProjection SailPostlude ClockBridge.
Open Scope Z_scope.
Import ListNotations.
Local Notation "m >>= k" := (ST.Defs.bind m k) (at level 50, left associativity).

Definition gen_write_block (pc : word64) : ST.M unit :=
  ST.Defs.read_reg mcause_mti_reg >>= fun w3 =>
  ST.Defs.write_reg mcause_mti_reg
    (update_subrange_vec_dec w3 (64 - 1) (64 - 1)
       (Sail.bool_to_bit (Sail.trapCause_is_interrupt (ST.Interrupt ST.I_M_Timer)))) >>= fun _ =>
  ST.Defs.read_reg mcause_mti_reg >>= fun w4 =>
  ST.Defs.write_reg mcause_mti_reg
    (update_subrange_vec_dec w4 (64 - 2) 0
       (Sail.zero_extend' (64 - 1) (Sail.trapCause_bits (ST.Interrupt ST.I_M_Timer)))) >>= fun _ =>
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

Lemma gen_write_block_eq (pc : word64) :
  gen_write_block pc = trap_machine_write_fragment pc.
Proof. unfold gen_write_block, trap_machine_write_fragment. cbn. reflexivity. Qed.

Definition gen_mti_core (pc : word64) : ST.M (mword 64) :=
  ST.Defs.read_reg priv_reg >>= fun prev_priv =>
  ST.Defs.bind (Sail.match_icount_triggers prev_priv false) (fun _ =>
  ST.Defs.bind (gen_write_block pc) (fun _ =>
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_Sdtrig) (fun w13 =>
  ST.Defs.bind (if w13 then Sail.tcontrol_trap_into_mmode tt else ST.returnM tt) (fun _ =>
  ST.Defs.bind (Sail.track_trap ST.Machine true (Z_to_bv 6 7)) (fun _ =>
  ST.Defs.bind (ST.Defs.read_reg mcause_mti_reg) (fun w14 =>
  ST.Defs.bind (Sail.prepare_trap_vector ST.Machine w14) (fun tvec =>
  ST.Defs.bind (Sail.match_itrigger_triggers ST.I_M_Timer prev_priv ST.Machine)
    (fun _ => ST.returnM tvec)))))))).

Lemma hs_zicfilp : Sail.hartSupports ST.Ext_Zicfilp = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.
Lemma ce_sdtrig : Sail.currentlyEnabled ST.Ext_Sdtrig = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.
Lemma prev_break p : Sail.prevent_reentrance TA_Breakpoint p = ST.returnM false.
Proof. unfold Sail.prevent_reentrance. vm_compute. reflexivity. Qed.
Lemma mit_disabled p r : Sail.match_icount_triggers p r = ST.returnM tt.
Proof. unfold Sail.match_icount_triggers. rewrite ce_sdtrig. reflexivity. Qed.
Lemma itrigger_disabled intr from to :
  Sail.match_itrigger_triggers intr from to = ST.returnM tt.
Proof. unfold Sail.match_itrigger_triggers. rewrite ce_sdtrig. reflexivity. Qed.

Lemma trap_handler_mti_machine_eq (pc : word64) :
  Sail.trap_handler_inner ST.Machine (ST.Interrupt ST.I_M_Timer) pc =
  gen_mti_core pc.
Proof.
  unfold Sail.trap_handler_inner, gen_mti_core, gen_write_block.
  cbn [Sail.get_config_print_exception Sail.get_config_print_interrupt
       Sail.hartSupports Sail.currentlyEnabled Sail.prevent_reentrance
       Sail.generate_trap_event Sail.generate_event
       Sail.zicfilp_preserve_elp_on_trap Sail.reset_elp Sail.inVirtualPrivilege
       Instances.generic_neq Instances.generic_eq bool_decide decide_rel
       ST.Defs.bind0].
  reflexivity.
Qed.

Lemma read_reg_runs fallback s r :
  exists tr, sail_run (with_registers fallback) (ST.Defs.read_reg r)
    s (ST.register_lookup r s) s tr.
Proof.
  eexists. econstructor. reflexivity. constructor.
Qed.

Lemma return_runs fallback s {A} (v : A) :
  exists tr, sail_run (with_registers fallback) (ST.returnM v) s v s tr.
Proof. eexists. constructor. Qed.

Lemma match_icount_runs fallback s p r :
  exists tr, sail_run (with_registers fallback)
    (Sail.match_icount_triggers p r) s tt s tr.
Proof.
  exists []. rewrite mit_disabled. constructor.
Qed.

Lemma match_itrigger_runs fallback s intr from to :
  exists tr, sail_run (with_registers fallback)
    (Sail.match_itrigger_triggers intr from to) s tt s tr.
Proof.
  exists []. rewrite itrigger_disabled. constructor.
Qed.

Lemma gen_mti_core_run (s : ST.regstate) (pc dest : word64)
    (H : tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg s) mcause_mti = Some dest) :
  exists tr, sail_run (with_registers reject_effects)
    (gen_mti_core pc) s dest (trap_machine_post_state s pc) tr.
Proof.
  set (post := trap_machine_post_state s pc).
  assert (Hpost_mtvec :
    ST.register_lookup TrapEquivEntry.sail_mtvec_reg post =
    ST.register_lookup TrapEquivEntry.sail_mtvec_reg s).
  { subst post. unfold trap_machine_post_state, TrapEquivEntry.sail_mtvec_reg. cbn.
    repeat rewrite register_lookup_set_other by reflexivity.
    reflexivity. }
  assert (Hpost_mcause :
    ST.register_lookup mcause_mti_reg post = mcause_mti).
  { subst post.
    destruct (trap_machine_write_fragment_exact_run s pc) as [trf Hf].
    pose proof (trap_fragment_mcause s pc (trap_machine_post_state s pc) trf Hf) as Hm.
    rewrite trap_post_mcause_mti in Hm. exact Hm. }
  assert (Htvec :
    tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg post) mcause_mti = Some dest).
  { rewrite Hpost_mtvec. exact H. }
  destruct (read_reg_runs reject_effects s priv_reg) as [t1 h1].
  destruct (match_icount_runs reject_effects s
    (ST.register_lookup priv_reg s) false) as [t2 h2].
  destruct (trap_machine_write_fragment_exact_run s pc) as [t3 h3].
  assert (h3' : sail_run (with_registers reject_effects)
    (gen_write_block pc) s tt post t3).
  { rewrite gen_write_block_eq. exact h3. }
  destruct (track_trap_machine_runs reject_effects post (Z_to_bv 6 7))
    as [t4 h4].
  destruct (read_reg_runs reject_effects post mcause_mti_reg) as [t5 h5].
  rewrite Hpost_mcause in h5.
  destruct (prepare_trap_vector_machine_runs reject_effects post mcause_mti dest Htvec)
    as [t6 h6].
  destruct (match_itrigger_runs reject_effects post ST.I_M_Timer
    (ST.register_lookup priv_reg s) ST.Machine) as [t7 h7].
  eexists.
  unfold gen_mti_core.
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

Theorem sail_trap_handler_mti_runs (s : ST.regstate) (pc dest : word64)
    (H : tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg s) mcause_mti = Some dest) :
  exists s_trap tr, sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Machine (ST.Interrupt ST.I_M_Timer) pc)
    s dest s_trap tr.
Proof.
  destruct (gen_mti_core_run s pc dest H) as [tr Hrun].
  exists (trap_machine_post_state s pc), tr.
  rewrite trap_handler_mti_machine_eq. exact Hrun.
Qed.

(* ------------------------------------------------------------------ *)
(* Exact post-state projections and fragment agreement.                *)
(* ------------------------------------------------------------------ *)

Lemma trap_machine_post_state_mcause (s : ST.regstate) (pc : word64) :
  ST.register_lookup mcause_mti_reg (trap_machine_post_state s pc) = mcause_mti.
Proof.
  destruct (trap_machine_write_fragment_exact_run s pc) as [tr Hrun].
  pose proof (trap_fragment_mcause s pc (trap_machine_post_state s pc) tr Hrun) as H.
  rewrite trap_post_mcause_mti in H. exact H.
Qed.

Lemma trap_machine_post_state_mstatus (s : ST.regstate) (pc : word64) :
  ST.register_lookup mstatus_reg (trap_machine_post_state s pc) = trap_post_mstatus s.
Proof.
  destruct (trap_machine_write_fragment_exact_run s pc) as [tr Hrun].
  exact (trap_fragment_mstatus s pc (trap_machine_post_state s pc) tr Hrun).
Qed.

Lemma trap_machine_post_state_mepc (s : ST.regstate) (pc : word64) :
  ST.register_lookup mepc_reg (trap_machine_post_state s pc) = pc.
Proof.
  destruct (trap_machine_write_fragment_exact_run s pc) as [tr Hrun].
  exact (trap_fragment_mepc s pc (trap_machine_post_state s pc) tr Hrun).
Qed.

Lemma trap_machine_post_state_mtval (s : ST.regstate) (pc : word64) :
  ST.register_lookup mtval_reg (trap_machine_post_state s pc) = MachineWord.zeros 64.
Proof.
  destruct (trap_machine_write_fragment_exact_run s pc) as [tr Hrun].
  exact (trap_fragment_mtval s pc (trap_machine_post_state s pc) tr Hrun).
Qed.

Lemma trap_machine_post_state_priv (s : ST.regstate) (pc : word64) :
  ST.register_lookup priv_reg (trap_machine_post_state s pc) = ST.Machine.
Proof.
  destruct (trap_machine_write_fragment_exact_run s pc) as [tr Hrun].
  exact (trap_fragment_priv s pc (trap_machine_post_state s pc) tr Hrun).
Qed.

Lemma trap_machine_post_state_MPIE (s : ST.regstate) (pc : word64) :
  bv_extract 7 1 (ST.register_lookup mstatus_reg (trap_machine_post_state s pc)) =
  Sail._get_Mstatus_MIE (ST.register_lookup mstatus_reg s).
Proof.
  rewrite trap_machine_post_state_mstatus. apply trap_post_mstatus_MPIE.
Qed.

Lemma trap_machine_post_state_MIE (s : ST.regstate) (pc : word64) :
  bv_extract 3 1 (ST.register_lookup mstatus_reg (trap_machine_post_state s pc)) =
  Z_to_bv 1 0.
Proof.
  rewrite trap_machine_post_state_mstatus. apply trap_post_mstatus_MIE.
Qed.

Lemma trap_machine_post_state_MPP (s : ST.regstate) (pc : word64) :
  bv_extract 11 2 (ST.register_lookup mstatus_reg (trap_machine_post_state s pc)) =
  Sail.privLevel_to_bits (ST.register_lookup priv_reg s).
Proof.
  rewrite trap_machine_post_state_mstatus. apply trap_post_mstatus_MPP.
Qed.

(* The trap fragment only writes mcause, mstatus, mtval/mtval2/mtinst,
   mepc and cur_privilege, so these registers are framed. *)
Lemma trap_machine_post_state_preserves_hart_state (s : ST.regstate) (pc : word64) :
  ST.register_lookup SailPostlude.sail_hart_state_reg
    (trap_machine_post_state s pc) =
  ST.register_lookup SailPostlude.sail_hart_state_reg s.
Proof.
  unfold trap_machine_post_state. cbn.
  repeat rewrite register_lookup_set_other by reflexivity.
  reflexivity.
Qed.

Lemma trap_machine_post_state_preserves_trigger_index (s : ST.regstate) (pc : word64) :
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg
    (trap_machine_post_state s pc) =
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s.
Proof.
  unfold trap_machine_post_state. cbn.
  repeat rewrite register_lookup_set_other by reflexivity.
  reflexivity.
Qed.

Lemma trap_machine_post_state_preserves_minstret (s : ST.regstate) (pc : word64) :
  ST.register_lookup ClockBridge.sail_minstret_reg
    (trap_machine_post_state s pc) =
  ST.register_lookup ClockBridge.sail_minstret_reg s.
Proof.
  unfold trap_machine_post_state. cbn.
  repeat rewrite register_lookup_set_other by reflexivity.
  reflexivity.
Qed.

Lemma trap_machine_post_state_preserves_mtime (s : ST.regstate) (pc : word64) :
  ST.register_lookup ClockBridge.sail_mtime_reg
    (trap_machine_post_state s pc) =
  ST.register_lookup ClockBridge.sail_mtime_reg s.
Proof.
  unfold trap_machine_post_state. cbn.
  repeat rewrite register_lookup_set_other by reflexivity.
  reflexivity.
Qed.

Theorem sail_trap_handler_mti_exact_run (s : ST.regstate) (pc dest : word64)
    (H : tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg s) mcause_mti = Some dest) :
  exists tr, sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Machine (ST.Interrupt ST.I_M_Timer) pc)
    s dest (trap_machine_post_state s pc) tr.
Proof.
  destruct (gen_mti_core_run s pc dest H) as [tr Hrun].
  exists tr. rewrite trap_handler_mti_machine_eq. exact Hrun.
Qed.

Theorem sail_trap_handler_mti_run (s : ST.regstate) (pc dest : word64)
    (H : tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg s) mcause_mti = Some dest) :
  exists s_trap tr,
    sail_run (with_registers reject_effects)
      (Sail.trap_handler_inner ST.Machine (ST.Interrupt ST.I_M_Timer) pc)
      s dest s_trap tr /\
    s_trap = trap_machine_post_state s pc /\
    (exists trf, sail_run (with_registers reject_effects)
      (trap_machine_write_fragment pc) s tt s_trap trf).
Proof.
  destruct (sail_trap_handler_mti_exact_run s pc dest H) as [tr Hrun].
  exists (trap_machine_post_state s pc), tr.
  split; [exact Hrun | split; [reflexivity |]].
  destruct (trap_machine_write_fragment_exact_run s pc) as [trf Hfrag].
  exists trf. exact Hfrag.
Qed.

Theorem sail_trap_handler_mti_post_state (s : ST.regstate) (pc dest : word64)
    (s_trap : ST.regstate) tr
    (H : tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg s) mcause_mti = Some dest)
    (Hrun : sail_run (with_registers reject_effects)
      (Sail.trap_handler_inner ST.Machine (ST.Interrupt ST.I_M_Timer) pc)
      s dest s_trap tr) :
  s_trap = trap_machine_post_state s pc.
Proof.
  destruct (gen_mti_core_run s pc dest H) as [tr0 H0].
  rewrite <- trap_handler_mti_machine_eq in H0.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun H0) as [_ [Hs _]].
  exact Hs.
Qed.
