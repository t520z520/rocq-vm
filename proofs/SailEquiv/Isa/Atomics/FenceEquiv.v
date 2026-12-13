(** * Execution-body equivalence for [FENCE], [FENCE.I] and [SFENCE.VMA]

    This file relates the generated Sail instruction bodies

      [Sail.execute (ST.FENCE ...)], [Sail.execute (ST.FENCEI ...)] and
      [Sail.execute (ST.SFENCE_VMA ...)]

    to the handwritten [Step_Fence], [Step_FenceI] and [Step_SFenceVMA]
    rules in [src/ISA/Hart.v], and proves [R_hart] preservation for the
    resulting retirement body.

    As in [PrivEquiv_MretSret.v], the result is body-level: the Sail
    instruction body neither advances [PC] nor bumps the retirement
    counters.  Those effects live in the surrounding fetch/tick pipeline.
    We therefore install an explicit target PC with [put_sail_pc], and the
    handwritten body state is the retirement body before the counter
    suffix.

    [FENCE] and [FENCE.I] have fully constructed Sail runs.  For
    [SFENCE.VMA] the [flush_TLB] loop is left abstract: the body-run
    hypothesis [Hrun] is taken as an explicit premise, and
    [sfence_run_frames] proves that such a run can only change the [tlb]
    register.  The RocqVM step and the [R_hart] preservation are still
    proved from that frame. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable numbers bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts
  ConcurrencyInterfaceTypesV2 ConcurrencyInterfaceBuiltinsV2.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart PMP Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun PCBridge XRegBridge ClockBridge MachineRegisterEquiv
  HartStateEquiv SailPostlude.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Module SI := ST.Interface.

Import ListNotations.
Open Scope Z_scope.

Local Notation "m >>= k" := (ST.Defs.bind m k) (at level 50, left associativity).
Local Notation "m >> n" := (ST.Defs.bind0 m n) (at level 50, left associativity).

(* ------------------------------------------------------------------ *)
(* Effect handler for the fence bodies                                 *)
(* ------------------------------------------------------------------ *)

(** The generated fence bodies only perform architectural register reads,
    a [Barrier] effect, and (for [SFENCE.VMA]) [tlb] register writes.  The
    [Barrier] effect is the only one not handled by [with_registers], so we
    add it as a state-preserving no-op while keeping the usual register
    handling. *)

Definition with_barrier (fallback : effect_handler) : effect_handler :=
  fun A oc s =>
    match oc in SI.outcome _ T return option (T * ST.regstate) with
    | SI.Barrier _ => Some (tt, s)
    | eff => fallback _ eff s
    end.

Definition fence_handler : effect_handler :=
  with_registers (with_barrier reject_effects).

(** [FENCE] and [FENCE.I] only read registers and issue a barrier, so they
    can use a handler that rejects everything else. *)
Definition read_barrier_handler : effect_handler :=
  fun A oc s =>
    match oc in SI.outcome _ T return option (T * ST.regstate) with
    | SI.RegRead r _ => Some (ST.register_lookup r s, s)
    | SI.Barrier _ => Some (tt, s)
    | eff => reject_effects _ eff s
    end.

Lemma sail_barrier_runs fallback s bk :
  exists tr, sail_run (with_barrier fallback) (ST.Defs.sail_barrier bk) s tt s tr.
Proof.
  unfold ST.Defs.sail_barrier.
  eexists. econstructor.
  - unfold with_barrier. cbn. reflexivity.
  - constructor.
Qed.

(* A successful read/barrier effect never changes the state.  This is the
   frame used by the [FENCE] and [FENCE.I] bodies. *)
Lemma read_barrier_handler_state s T oc v s' :
  read_barrier_handler T oc s = Some (v, s') -> s' = s.
Proof.
  intro H. unfold read_barrier_handler in H.
  destruct oc; cbn [reject_effects] in H; try discriminate.
  all: inversion H; reflexivity.
Qed.

(* [SFENCE.VMA] additionally writes the [tlb] register inside [flush_TLB].
   Every other register is framed. *)
Lemma register_beq_false_of_neq (a b : ST.register) :
  a <> b -> ST.register_beq a b = false.
Proof.
  intros H. destruct a, b; cbn [ST.register_beq]; try reflexivity;
    apply Bool.not_true_is_false; intro E;
    autorewrite with register_beq_iffs in E; congruence.
Qed.

Definition sail_tlb_reg : ST.register := ST.R_vector_64_option_TLB_Entry ST.tlb.

Definition written_register {A} (oc : SI.outcome (fun _ => ST.exception) A)
    : option ST.register :=
  match oc with
  | SI.RegWrite r _ _ => Some r
  | _ => None
  end.

Lemma sfence_handler_lookup_other s T oc v s' q :
  fence_handler T oc s = Some (v, s') ->
  written_register oc <> Some q ->
  ST.register_lookup q s' = ST.register_lookup q s.
Proof.
  intros H Hnot.
  unfold fence_handler, with_registers in H.
  destruct oc; cbn [with_registers] in H;
    try (unfold with_barrier in H; cbn [with_barrier] in H).
  all: try discriminate.
  - (* RegRead *)
    inversion H; reflexivity.
  - (* RegWrite *)
    inversion H; subst. cbn.
    apply register_lookup_set_other.
    apply register_beq_false_of_neq.
    intro E. apply Hnot. cbn. rewrite E. reflexivity.
  - (* Barrier *)
    inversion H; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The pure barrier-selection fragment of [execute_FENCE]              *)
(* ------------------------------------------------------------------ *)

Definition fence_barrier_program (p0 p1 : mword 2) : ST.M unit :=
  if andb (eq_vec p1 ('b"11")) (eq_vec p0 ('b"11"))
  then ST.Defs.sail_barrier ST.Barrier_RISCV_rw_rw
  else if andb (eq_vec p1 ('b"11")) (eq_vec p0 ('b"10"))
  then ST.Defs.sail_barrier ST.Barrier_RISCV_r_rw
  else if andb (eq_vec p1 ('b"10")) (eq_vec p0 ('b"10"))
  then ST.Defs.sail_barrier ST.Barrier_RISCV_r_r
  else if andb (eq_vec p1 ('b"01")) (eq_vec p0 ('b"11"))
  then ST.Defs.sail_barrier ST.Barrier_RISCV_rw_w
  else if andb (eq_vec p1 ('b"01")) (eq_vec p0 ('b"01"))
  then ST.Defs.sail_barrier ST.Barrier_RISCV_w_w
  else if andb (eq_vec p1 ('b"11")) (eq_vec p0 ('b"01"))
  then ST.Defs.sail_barrier ST.Barrier_RISCV_w_rw
  else if andb (eq_vec p1 ('b"10")) (eq_vec p0 ('b"11"))
  then ST.Defs.sail_barrier ST.Barrier_RISCV_rw_r
  else if andb (eq_vec p1 ('b"01")) (eq_vec p0 ('b"10"))
  then ST.Defs.sail_barrier ST.Barrier_RISCV_r_w
  else if andb (eq_vec p1 ('b"10")) (eq_vec p0 ('b"01"))
  then ST.Defs.sail_barrier ST.Barrier_RISCV_w_r
  else returnM (if eq_vec p1 ('b"00") then tt else tt).

Lemma sail_barrier_runs_read s bk :
  exists tr, sail_run read_barrier_handler
    (ST.Defs.sail_barrier bk) s tt s tr.
Proof.
  unfold ST.Defs.sail_barrier.
  eexists. econstructor.
  - unfold read_barrier_handler. cbn. reflexivity.
  - constructor.
Qed.

Lemma fence_barrier_program_runs s p0 p1 :
  exists tr, sail_run read_barrier_handler
    (fence_barrier_program p0 p1) s tt s tr.
Proof.
  unfold fence_barrier_program.
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b
         end.
  all: first [ eapply sail_barrier_runs_read | eexists; constructor ].
Qed.

Lemma sail_read_reg_runs_read s r :
  exists tr, sail_run read_barrier_handler (ST.Defs.read_reg r)
    s (ST.register_lookup r s) s tr.
Proof.
  eexists. eapply run_sail_sound with (fuel := 2%nat).
  cbn [run_sail ST.Defs.bind ST.Interface.iMon_bind ST.Defs.read_reg
       ST.returnM ST.Defs.returnm reject_effects].
  unfold read_barrier_handler. cbn [reject_effects]. reflexivity.
Qed.

Lemma sail_is_fiom_branch_runs s p :
  exists tr fiom,
    sail_run read_barrier_handler
      (match p with
       | ST.Machine => ST.returnM false
       | ST.Supervisor =>
           ST.Defs.read_reg ST.menvcfg >>= fun w =>
           ST.returnM (eq_vec (Sail._get_MEnvcfg_FIOM w) ('b"1"))
       | ST.User =>
           ST.Defs.read_reg ST.menvcfg >>= fun w2 =>
           ST.Defs.read_reg ST.senvcfg >>= fun w3 =>
           ST.returnM (eq_vec
             (or_vec (Sail._get_MEnvcfg_FIOM w2)
                     (Sail._get_SEnvcfg_FIOM w3)) ('b"1"))
       | ST.VirtualSupervisor =>
           ST.Defs.read_reg ST.menvcfg >>= fun w4 =>
           ST.Defs.read_reg ST.henvcfg >>= fun w5 =>
           ST.returnM (eq_vec
             (or_vec (Sail._get_MEnvcfg_FIOM w4)
                     (Sail._get_HEnvcfg_FIOM w5)) ('b"1"))
       | ST.VirtualUser =>
           ST.Defs.read_reg ST.menvcfg >>= fun w6 =>
           ST.Defs.read_reg ST.henvcfg >>= fun w7 =>
           ST.Defs.read_reg ST.senvcfg >>= fun w8 =>
           ST.returnM (eq_vec
             (or_vec (Sail._get_MEnvcfg_FIOM w6)
               (or_vec (Sail._get_HEnvcfg_FIOM w7)
                       (Sail._get_SEnvcfg_FIOM w8))) ('b"1"))
      end) s fiom s tr.
Proof.
  destruct p; cbn beta iota zeta.
  all: eexists; eexists; eapply run_sail_sound with (fuel := 12%nat);
       cbn [run_sail ST.Defs.bind ST.Interface.iMon_bind ST.Defs.read_reg
            ST.returnM ST.Defs.returnm reject_effects];
       unfold read_barrier_handler; cbn [reject_effects];
       cbn [run_sail ST.Defs.bind ST.Interface.iMon_bind ST.Defs.read_reg
            ST.returnM ST.Defs.returnm reject_effects];
       reflexivity.
Qed.

Lemma sail_is_fiom_active_runs s :
  exists tr fiom,
    sail_run read_barrier_handler (Sail.is_fiom_active tt) s fiom s tr.
Proof.
  unfold Sail.is_fiom_active.
  destruct (sail_read_reg_runs_read s ST.cur_privilege) as [tr0 H0].
  destruct (sail_is_fiom_branch_runs s (ST.register_lookup ST.cur_privilege s))
    as [tr1 [fiom H1]].
  eexists. eexists. eapply sail_run_bind; [exact H0 | exact H1].
Qed.

Lemma sail_generate_event_runs s ev :
  exists tr, sail_run read_barrier_handler
    (Sail.generate_event ev) s tt s tr.
Proof.
  unfold Sail.generate_event, Sail.event_callback.
  destruct (sail_read_reg_runs_read s ST.cur_privilege) as [tr0 H0].
  eexists. eapply sail_run_bind; [exact H0 |].
  cbn beta iota zeta. constructor.
Qed.

Lemma sail_fence_after_fiom_runs s fiom pred succ :
  exists tr, sail_run read_barrier_handler
    (let pred' := Sail.effective_fence_set pred fiom in
     let succ' := Sail.effective_fence_set succ fiom in
     match (subrange_vec_dec pred' 1 0, subrange_vec_dec succ' 1 0) with
     | (p0, p1) => fence_barrier_program p0 p1
     end >> Sail.generate_event ST.EV_FENCE >> ST.returnM Sail.RETIRE_SUCCESS)
    s Sail.RETIRE_SUCCESS s tr.
Proof.
  destruct (fence_barrier_program_runs s
    (subrange_vec_dec (Sail.effective_fence_set pred fiom) 1 0)
    (subrange_vec_dec (Sail.effective_fence_set succ fiom) 1 0)) as [tb Hb].
  destruct (sail_generate_event_runs s ST.EV_FENCE) as [tg Hg].
  eexists. cbn beta iota zeta.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hb | exact Hg].
  - cbn beta iota zeta. constructor.
Qed.

Lemma sail_execute_FENCE_runs s fm pred succ rs rd :
  exists tr, sail_run read_barrier_handler
    (Sail.execute (ST.FENCE (fm, pred, succ, rs, rd)))
    s Sail.RETIRE_SUCCESS s tr.
Proof.
  change (Sail.execute (ST.FENCE (fm, pred, succ, rs, rd)))
    with (Sail.execute_FENCE fm pred succ rs rd).
  unfold Sail.execute_FENCE.
  destruct (sail_is_fiom_active_runs s) as [ti [fiom Hi]].
  destruct (sail_fence_after_fiom_runs s fiom pred succ) as [ta Ha].
  eexists. eapply sail_run_bind; [exact Hi |].
  cbn beta iota zeta. exact Ha.
Qed.

Lemma sail_execute_FENCE_frames s fm pred succ rs rd :
  exists tr,
    sail_run read_barrier_handler
      (Sail.execute (ST.FENCE (fm, pred, succ, rs, rd)))
      s Sail.RETIRE_SUCCESS s tr.
Proof. apply sail_execute_FENCE_runs. Qed.

(* ------------------------------------------------------------------ *)
(* FENCE.I                                                             *)
(* ------------------------------------------------------------------ *)

Lemma sail_execute_FENCEI_runs s funct12 rs1 rd :
  exists tr, sail_run read_barrier_handler
    (Sail.execute (ST.FENCEI (funct12, rs1, rd)))
    s Sail.RETIRE_SUCCESS s tr.
Proof.
  change (Sail.execute (ST.FENCEI (funct12, rs1, rd)))
    with (Sail.execute_FENCEI funct12 rs1 rd).
  unfold Sail.execute_FENCEI.
  destruct (sail_barrier_runs_read s ST.Barrier_RISCV_i) as [tb Hb].
  eexists. eapply sail_run_bind; [exact Hb |].
  cbn beta iota zeta. constructor.
Qed.

(* ------------------------------------------------------------------ *)
(* [R_hart] preservation for a PC/TLB/I-cache retirement body          *)
(* ------------------------------------------------------------------ *)

Lemma register_bitvector_64_pc_neq_of_ordinal b :
  ST.num_of_register_bitvector_64 b <> 18 ->
  ST.R_bitvector_64 b <> sail_pc_reg.
Proof.
  intros H E. injection E as E.
  rewrite E in H. cbn [ST.num_of_register_bitvector_64] in H. lia.
Qed.

Lemma sail_xreg_neq_pc r x :
  sail_xreg r = Some x -> ST.R_bitvector_64 x <> sail_pc_reg.
Proof.
  intros Hx. apply register_bitvector_64_pc_neq_of_ordinal.
  pose proof (sail_xreg_ordinal_range r x Hx) as H.
  cbn [ST.num_of_register_bitvector_64] in H. lia.
Qed.

Lemma sail_freg_num_range (r : freg_id) :
  96 <= ST.num_of_register_bitvector_64 (sail_freg r) <= 127.
Proof.
  unfold sail_freg.
  pose proof (bv_unsigned_in_range 5 r) as Hr.
  change (0 <= bv_unsigned r < 32) in Hr.
  assert (Hlen : (Z.to_nat (bv_unsigned r) < length sail_freg_names)%nat).
  { change (length sail_freg_names) with 32%nat. lia. }
  assert (Hf : Forall
      (fun f => 96 <= ST.num_of_register_bitvector_64 f <= 127)
      sail_freg_names).
  { unfold sail_freg_names.
    repeat constructor; cbn [ST.num_of_register_bitvector_64]; lia. }
  rewrite Forall_forall in Hf.
  apply Hf. apply nth_In. exact Hlen.
Qed.

Lemma sail_freg_neq_pc r :
  ST.R_bitvector_64 (sail_freg r) <> sail_pc_reg.
Proof.
  apply register_bitvector_64_pc_neq_of_ordinal.
  pose proof (sail_freg_num_range r) as H.
  cbn [ST.num_of_register_bitvector_64] in H. lia.
Qed.

Lemma sail_pc_put_lookup_other q s v :
  q <> sail_pc_reg ->
  ST.register_lookup q (put_sail_pc s v) = ST.register_lookup q s.
Proof.
  intros H. unfold put_sail_pc.
  apply register_lookup_set_other.
  apply register_beq_false_of_neq. exact H.
Qed.

Ltac solve_pc_neq :=
  first
  [ apply register_bitvector_64_pc_neq_of_ordinal;
    cbn [ST.num_of_register_bitvector_64]; lia
  | intro E; discriminate ].

Ltac solve_tlb_neq := intro E; discriminate.

Lemma R_hart_set_pc_tlb_icache h s pc' tlb' ic' :
  R_hart h s ->
  R_hart (set_icache (set_tlb (set_pc h pc') tlb') ic')
          (put_sail_pc s pc').
Proof.
  intro Hh.
  destruct Hh as [Hpc Hx Hpriv Hmc Hsc Hme Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  constructor.
  - unfold R_pc in *. cbn. rewrite sail_pc_put_pc. reflexivity.
  - unfold R_xregs in *. intro r.
    change (read_xreg h r = sail_xread (put_sail_pc s pc') r).
    rewrite Hx. unfold sail_xread.
    destruct (sail_xreg r) as [x|] eqn:Hxr; [|reflexivity].
    rewrite sail_pc_put_lookup_other by (exact (sail_xreg_neq_pc r x Hxr)).
    reflexivity.
  - unfold R_privilege in *. cbn.
    rewrite sail_pc_put_lookup_other by solve_pc_neq. exact Hpriv.
  - destruct Hmc as [Hmisa Hms Hmie Hmideleg Hmedeleg Hmtvec Hmepc Hmcause Hmtval].
    constructor; cbn;
      try (rewrite sail_pc_put_lookup_other by solve_pc_neq);
      assumption.
  - destruct Hsc as [Hstvec Hsscratch Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg Hstimecmp].
    constructor; cbn;
      try (rewrite sail_pc_put_lookup_other by solve_pc_neq);
      assumption.
  - destruct Hme as [Hmscratch Hmcounteren Hmcountinhibit Hmenvcfg].
    constructor; cbn;
      try (rewrite sail_pc_put_lookup_other by solve_pc_neq);
      assumption.
  - destruct Hcnt as [Hcy Hir]. constructor; cbn;
      rewrite sail_pc_put_lookup_other by solve_pc_neq;
      assumption.
  - unfold R_counter_inhibit in *. cbn.
    rewrite sail_pc_put_lookup_other by solve_pc_neq. exact Hci.
  - intro r. unfold R_fregs in *. unfold sail_fread in *.
    change (hart_fregs h r = ST.register_lookup (ST.R_bitvector_64 (sail_freg r))
      (put_sail_pc s pc')).
    rewrite Hfr. cbn.
    rewrite sail_pc_put_lookup_other by (apply sail_freg_neq_pc).
    reflexivity.
  - unfold R_fcsr in *. cbn.
    rewrite sail_pc_put_lookup_other by solve_pc_neq. exact Hfcsr.
  - destruct Hpmp as [Hcfg Haddr]. constructor; intro i.
    + unfold sail_pmpcfg_at in *. cbn.
      rewrite sail_pc_put_lookup_other by solve_pc_neq. exact (Hcfg i).
    + unfold sail_pmpaddr_at in *. cbn.
      rewrite sail_pc_put_lookup_other by solve_pc_neq. exact (Haddr i).
  - unfold R_wait in *. unfold sail_hart_state. cbn.
    rewrite sail_pc_put_lookup_other by solve_pc_neq.
    exact Hwait.
  - destruct Hb as [Hsb Htrig Hev Help]. constructor.
    + exact Hsb.
    + cbn. rewrite sail_pc_put_lookup_other by solve_pc_neq. exact Htrig.
    + cbn. rewrite sail_pc_put_lookup_other by solve_pc_neq. exact Hev.
    + cbn. rewrite sail_pc_put_lookup_other by solve_pc_neq. exact Help.
Qed.

Lemma R_hart_frame_tlb h s s' :
  R_hart h s ->
  (forall q, q <> sail_tlb_reg -> ST.register_lookup q s' = ST.register_lookup q s) ->
  R_hart h s'.
Proof.
  intros Hh Hframe.
  destruct Hh as [Hpc Hx Hpriv Hmc Hsc Hme Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  constructor.
  - unfold R_pc in *. unfold sail_pc in *.
    rewrite Hpc. symmetry.
    exact (Hframe sail_pc_reg ltac:(solve_tlb_neq)).
  - unfold R_xregs in *. intro r. rewrite Hx. unfold sail_xread.
    destruct (sail_xreg r) as [x|] eqn:Hxr; [|reflexivity].
    symmetry.
    exact (Hframe (ST.R_bitvector_64 x) ltac:(solve_tlb_neq)).
  - unfold R_privilege in *. rewrite Hframe by solve_tlb_neq. exact Hpriv.
  - destruct Hmc as [Hmisa Hms Hmie Hmideleg Hmedeleg Hmtvec Hmepc Hmcause Hmtval].
    constructor; try (rewrite Hframe by solve_tlb_neq); assumption.
  - destruct Hsc as [Hstvec Hsscratch Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg Hstimecmp].
    constructor; try (rewrite Hframe by solve_tlb_neq); assumption.
  - destruct Hme as [Hmscratch Hmcounteren Hmcountinhibit Hmenvcfg].
    constructor; try (rewrite Hframe by solve_tlb_neq); assumption.
  - destruct Hcnt as [Hcy Hir]. constructor;
      rewrite Hframe by solve_tlb_neq; assumption.
  - unfold R_counter_inhibit in *. rewrite Hframe by solve_tlb_neq. exact Hci.
  - intro r. unfold R_fregs in *. unfold sail_fread in *.
    rewrite Hfr. symmetry.
    exact (Hframe (ST.R_bitvector_64 (sail_freg r)) ltac:(solve_tlb_neq)).
  - unfold R_fcsr in *. rewrite Hframe by solve_tlb_neq. exact Hfcsr.
  - destruct Hpmp as [Hcfg Haddr]. constructor; intro i.
    + unfold sail_pmpcfg_at in *. rewrite Hframe by solve_tlb_neq. exact (Hcfg i).
    + unfold sail_pmpaddr_at in *. rewrite Hframe by solve_tlb_neq. exact (Haddr i).
  - unfold R_wait in *. unfold sail_hart_state.
    rewrite Hframe by solve_tlb_neq. exact Hwait.
  - destruct Hb as [Hsb Htrig Hev Help]. constructor.
    + exact Hsb.
    + rewrite Hframe by solve_tlb_neq. exact Htrig.
    + rewrite Hframe by solve_tlb_neq. exact Hev.
    + rewrite Hframe by solve_tlb_neq. exact Help.
Qed.

Lemma R_hart_fence_body h s s' pc' tlb' ic' :
  R_hart h s ->
  (forall q, q <> sail_tlb_reg -> ST.register_lookup q s' = ST.register_lookup q s) ->
  R_hart (set_icache (set_tlb (set_pc h pc') tlb') ic')
          (put_sail_pc s' pc').
Proof.
  intros Hh Hframe.
  apply R_hart_set_pc_tlb_icache.
  exact (R_hart_frame_tlb h s s' Hh Hframe).
Qed.


(* ------------------------------------------------------------------ *)
(* An [SFENCE.VMA]-specific handler that only permits [tlb] writes     *)
(* ------------------------------------------------------------------ *)

Definition sfence_handler : effect_handler :=
  fun A oc s =>
    match oc in SI.outcome _ T return option (T * ST.regstate) with
    | SI.RegRead r _ => Some (ST.register_lookup r s, s)
    | SI.RegWrite r _ v =>
        if ST.register_beq r sail_tlb_reg
        then Some (tt, ST.register_set r v s)
        else None
    | SI.Barrier _ => Some (tt, s)
    | eff => reject_effects _ eff s
    end.

Lemma register_beq_true_eq (a b : ST.register) :
  ST.register_beq a b = true -> a = b.
Proof.
  destruct a, b; cbn [ST.register_beq]; try discriminate; intro E;
    autorewrite with register_beq_iffs in E; subst; reflexivity.
Qed.

Lemma sfence_handler_lookup_frame s T oc v s' q :
  q <> sail_tlb_reg ->
  sfence_handler T oc s = Some (v, s') ->
  ST.register_lookup q s' = ST.register_lookup q s.
Proof.
  intros Hq H. unfold sfence_handler in H.
  destruct oc; cbn [reject_effects] in H; try discriminate.
  - inversion H; reflexivity.
  - cbn in H.
    destruct (ST.register_beq reg sail_tlb_reg) eqn:Hr; [|discriminate].
    injection H as _ H1. subst s'. cbn.
    apply register_lookup_set_other.
    apply register_beq_false_of_neq.
    intro E. apply Hq.
    rewrite E. apply register_beq_true_eq. exact Hr.
  - inversion H; reflexivity.
Qed.

Lemma sfence_run_frames q {A} (m : ST.M A) s v s' tr :
  q <> sail_tlb_reg ->
  sail_run sfence_handler m s v s' tr ->
  ST.register_lookup q s' = ST.register_lookup q s.
Proof.
  intros Hq Hrun.
  eapply sail_run_preserves with (project := fun st => ST.register_lookup q st).
  - intros T oc s0 v0 s1 H. eapply sfence_handler_lookup_frame; eassumption.
  - exact Hrun.
Qed.

(* ------------------------------------------------------------------ *)
(* Handwritten fence steps and body equivalence                        *)
(* ------------------------------------------------------------------ *)

Section FenceSteps.
Context `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64).

Lemma step_fence_exact h txns len raw tlb1 ic1 fm pred succ
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns
      (FetchOk len raw (Some (I_Fence fm pred succ)) tlb1 ic1))
    (Hdrain :
      let needs_drain :=
        bv_bit pred 0 && (bv_bit succ 0 || bv_bit succ 1 || bv_bit succ 2) in
      needs_drain = false \/ hart_sbuf h = []) :
  hart_step cfg irqs mtime h (HBus txns)
    (retire_to (set_icache (set_tlb h tlb1) ic1)
      (bv_add_Z (hart_pc h) len)).
Proof.
  eapply Step_Fence; eassumption.
Qed.

Lemma step_fencei_exact h txns len raw tlb1 ic1
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns
      (FetchOk len raw (Some I_FenceI) tlb1 ic1))
    (Hsbuf : hart_sbuf h = []) :
  hart_step cfg irqs mtime h (HBus txns)
    (retire_to (set_icache (set_tlb h tlb1) ∅)
      (bv_add_Z (hart_pc h) len)).
Proof.
  eapply Step_FenceI; eassumption.
Qed.

Theorem fence_body_equiv_R_hart h s txns len raw tlb1 ic1 fm pred succ
    (Hh : R_hart h s)
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns
      (FetchOk len raw (Some (I_Fence fm pred succ)) tlb1 ic1))
    (Hdrain :
      let needs_drain :=
        bv_bit pred 0 && (bv_bit succ 0 || bv_bit succ 1 || bv_bit succ 2) in
      needs_drain = false \/ hart_sbuf h = []) :
  let pc' := bv_add_Z (hart_pc h) len in
  exists tr,
    sail_run read_barrier_handler
      (Sail.execute (ST.FENCE (fm, pred, succ, Sail.zreg, Sail.zreg)))
      s Sail.RETIRE_SUCCESS s tr /\
    hart_step cfg irqs mtime h (HBus txns)
      (retire_to (set_icache (set_tlb h tlb1) ic1) pc') /\
    R_hart (set_icache (set_tlb (set_pc h pc') tlb1) ic1)
           (put_sail_pc s pc').
Proof.
  intros.
  destruct (sail_execute_FENCE_runs s fm pred succ Sail.zreg Sail.zreg) as [tr Hrun].
  exists tr. split; [exact Hrun |]. split.
  - exact (step_fence_exact h txns len raw tlb1 ic1 fm pred succ
      Hwait Hsel Hfetch Hdrain).
  - apply R_hart_set_pc_tlb_icache. exact Hh.
Qed.

Theorem fencei_body_equiv_R_hart h s txns len raw tlb1 ic1
    (Hh : R_hart h s)
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns
      (FetchOk len raw (Some I_FenceI) tlb1 ic1))
    (Hsbuf : hart_sbuf h = []) :
  let pc' := bv_add_Z (hart_pc h) len in
  exists tr,
    sail_run read_barrier_handler
      (Sail.execute (ST.FENCEI (Z_to_bv 12 0, Sail.zreg, Sail.zreg)))
      s Sail.RETIRE_SUCCESS s tr /\
    hart_step cfg irqs mtime h (HBus txns)
      (retire_to (set_icache (set_tlb h tlb1) ∅) pc') /\
    R_hart (set_icache (set_tlb (set_pc h pc') tlb1) ∅)
           (put_sail_pc s pc').
Proof.
  intros.
  destruct (sail_execute_FENCEI_runs s (Z_to_bv 12 0) Sail.zreg Sail.zreg)
    as [tr Hrun].
  exists tr. split; [exact Hrun |]. split.
  - exact (step_fencei_exact h txns len raw tlb1 ic1 Hwait Hsel Hfetch Hsbuf).
  - apply R_hart_set_pc_tlb_icache. exact Hh.
Qed.


Lemma step_sfencevma_exact h txns len raw tlb1 ic1 rs1 rs2
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns
      (FetchOk len raw (Some (I_SFenceVMA rs1 rs2)) tlb1 ic1))
    (Hpriv : hart_priv h = PrivM \/
      (hart_priv h = PrivS /\
       bv_bit (csr_mstatus (hart_csr h)) mstatus_TVM_bit = false))
    (Hsbuf : hart_sbuf h = []) :
  let va_opt :=
    if bool_decide (bv_unsigned rs1 = 0) then None
    else Some (read_xreg h rs1) in
  let asid_opt :=
    if bool_decide (bv_unsigned rs2 = 0) then None
    else Some (bv_extract 0 16 (read_xreg h rs2)) in
  let tlb2 := sfence_vma_filter va_opt asid_opt tlb1 in
  hart_step cfg irqs mtime h (HBus txns)
    (retire_to (set_icache (set_tlb h tlb2) ic1)
      (bv_add_Z (hart_pc h) len)).
Proof.
  eapply Step_SFenceVMA; eassumption.
Qed.

Theorem sfencevma_body_equiv_R_hart h s s' tr txns len raw tlb1 ic1 rs1 rs2
    (Hh : R_hart h s)
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns
      (FetchOk len raw (Some (I_SFenceVMA rs1 rs2)) tlb1 ic1))
    (Hpriv : hart_priv h = PrivM \/
      (hart_priv h = PrivS /\
       bv_bit (csr_mstatus (hart_csr h)) mstatus_TVM_bit = false))
    (Hsbuf : hart_sbuf h = [])
    (Hrun : sail_run sfence_handler
      (Sail.execute (ST.SFENCE_VMA (ST.Regidx rs1, ST.Regidx rs2)))
      s Sail.RETIRE_SUCCESS s' tr) :
  let pc' := bv_add_Z (hart_pc h) len in
  let va_opt :=
    if bool_decide (bv_unsigned rs1 = 0) then None
    else Some (read_xreg h rs1) in
  let asid_opt :=
    if bool_decide (bv_unsigned rs2 = 0) then None
    else Some (bv_extract 0 16 (read_xreg h rs2)) in
  let tlb2 := sfence_vma_filter va_opt asid_opt tlb1 in
  hart_step cfg irqs mtime h (HBus txns)
    (retire_to (set_icache (set_tlb h tlb2) ic1) pc') /\
  R_hart (set_icache (set_tlb (set_pc h pc') tlb2) ic1)
         (put_sail_pc s' pc').
Proof.
  intros.
  assert (Hframe : forall q, q <> sail_tlb_reg ->
      ST.register_lookup q s' = ST.register_lookup q s).
  { intros q Hq. eapply sfence_run_frames; eassumption. }
  split.
  - exact (step_sfencevma_exact h txns len raw tlb1 ic1 rs1 rs2
      Hwait Hsel Hfetch Hpriv Hsbuf).
  - eapply R_hart_fence_body; [exact Hh | exact Hframe].
Qed.

End FenceSteps.
