(** * Two-sided board correspondence for an already-waiting hart *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacro SeqMacroOutcome StoreBuffer
  BoundaryOutcomeAgreement HartStateEquiv WfiBoundary WfiEquivWake ClockBridge IrqEquivUpdateFull IrqEquivActive
  IrqEquivTimerProfile ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition
  ScalarAccessSourceBoardMacro ScalarAccessBoardWfiIdle ScalarAccessBoardWfiWake.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_waiting_source_unique `{FO : FloatOps} {B : Type}
    (bus : BusSlaveRel B) cfg irqs mtime h b label h' b' :
  hart_wait h = true ->
  irq_exit_wfi irqs = false ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h b label h' b' ->
  label = mkHartMacroObservation (waiting_wfi_outcome irqs mtime h) [] /\
  h' = step_waiting_wfi irqs mtime h /\ b' = b.
Proof.
  intros Hwait Hnoexit Hmacro.
  inversion Hmacro as [h0 b0 out ev h1 b1 b2 Hempty Haction Hbus Hdrain]; subst.
  inversion Haction; subst.
  - match goal with
    | Hstep : hart_step_using _ _ _ _ _ _ _ (_, HBus _) _ |- _ =>
        pose proof (hart_step_outcome_erase _ _ _ _ _ _ _ Hstep) as Herased;
        cbn in Herased; inversion Herased; subst; congruence
    end.
  - congruence.
  - assert (Hempty' : hart_sbuf (step_waiting_wfi irqs mtime h) = []).
    { unfold step_waiting_wfi. rewrite Hnoexit.
      destruct (bool_decide (pending_interrupts (hart_csr h) irqs mtime <> Z_to_bv 64 0));
        destruct h; exact Hempty. }
    cbn [hart_event_txns] in Hbus |- *. inversion Hbus; subst.
    rewrite Hempty' in Hdrain |- *. inversion Hdrain; subst.
    now rewrite set_sbuf_nil_of_empty.
Qed.

Theorem scalar_sail_board_waiting_macro `{FloatOps} ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let outcome := waiting_wfi_outcome irqs mtime h in
  let next := step_waiting_wfi irqs mtime h in
  let sys' := scalar_source_board_tick (scalar_source_board next sys (sys_ram sys)) in
  let s_irq := sail_mip_before_callback s in
  let waiting := hart_wait next in
  R_scalar_board_boundary sys h s ->
  hart_wait h = true ->
  R_wfi_boundary h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  (pending_interrupts (hart_csr h) irqs mtime <> Z_to_bv 64 0 ->
    Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
      (ST.register_lookup sail_priv_reg s_irq) = ('b"0")) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation outcome []) next (sys_ram sys) /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem waiting final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem waiting trace outcome /\
    scalar_board_macro_execution board step_no sys h s sys' next final /\
    R_scalar_board_boundary sys' next final /\
    R_wfi_boundary next final /\
    (forall label h' ram',
      hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
        label h' ram' ->
      label = mkHartMacroObservation outcome [] /\ h' = next /\ ram' = sys_ram sys) /\
    (forall waiting' final' mem' trace',
      sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
        s mem waiting' final' mem' trace' ->
      waiting' = waiting /\ final' = final /\ mem' = mem /\ trace' = trace).
Proof.
  intros board cfg irqs mtime mem bus outcome next sys' s_irq waiting
    Hboundary Hwait Hsaved HS Hcy Hir.
  assert (Hnoexit : irq_exit_wfi irqs = false) by reflexivity.
  assert (Hmatched : exists final trace,
      hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
        (mkHartMacroObservation outcome []) next (sys_ram sys) /\
      sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
        s mem waiting final mem trace /\
      sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
        step_no false s mem waiting trace outcome /\
      scalar_board_macro_execution board step_no sys h s sys' next final /\
      R_scalar_board_boundary sys' next final /\ R_wfi_boundary next final).
  { unfold waiting, sys', outcome, next.
    fold irqs mtime.
    destruct (decide (pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0))
      as [Hquiet|Hpending].
    - assert (Houtcome : waiting_wfi_outcome irqs mtime h = HWfiIdle).
      { unfold waiting_wfi_outcome. rewrite bool_decide_false by congruence.
        now rewrite Hnoexit. }
      rewrite Houtcome, (step_waiting_wfi_timed_stay _ _ _ Hquiet Hnoexit).
      assert (Hstill : hart_wait (tick_waiting_hart h) = true) by exact Hwait.
      rewrite Hstill.
      destruct (Hsaved Hwait) as (info & Hinitial & _).
      assert (Hsample : Sail.counter_priv_filter_bit
          (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) (sample_retirement_state s_irq))
          (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)) = ('b"0")).
      { now rewrite !sample_retirement_lookup_other by reflexivity. }
      destruct (scalar_sail_board_wfi_idle_macro_full ram_size sys h s step_no info
        Hboundary Hwait Hquiet Hnoexit HS Hinitial Hsample)
        as (trace & Hsource & Hsail & Hobs & Hhart & Hnext & Hexec & Hnewsaved & _).
      eexists _, trace. split; [exact Hsource|]. split; [exact Hsail|].
      split; [exact Hobs|]. split; [exact Hexec|].
      split; [exact Hnext|exact (Hnewsaved Hsaved)].
    - assert (Houtcome : waiting_wfi_outcome irqs mtime h = HWfiWake).
      { unfold waiting_wfi_outcome. now rewrite bool_decide_true by exact Hpending. }
      rewrite Houtcome, (step_waiting_wfi_pending_exit _ _ _ Hpending).
      change (hart_wait (retire_waiting_wfi h)) with false.
      destruct (scalar_sail_board_wfi_pending_wake_full ram_size sys h s step_no
        Hboundary Hwait Hpending HS Hsaved Hcy (Hir Hpending))
        as (trace & Hsource & Hsail & Hobs & Hhart & Hnext & Hnewsaved & Hschedule).
      lazymatch type of Hnext with
      | R_scalar_board_boundary ?after ?awake ?finish =>
          assert (Hexec : scalar_board_macro_execution board step_no sys h s after awake finish)
      end.
      { refine {| scalar_macro_execution_schedule := Hschedule;
          scalar_macro_execution_sail := ex_intro _ false (ex_intro _ trace Hsail) |}.
        intros _. exact Hnext. }
      eexists _, trace. split; [exact Hsource|]. split; [exact Hsail|].
      split; [exact Hobs|]. split; [exact Hexec|].
      split; [exact Hnext|exact Hnewsaved]. }
  destruct Hmatched as (final & trace & Hsource & Hsail & Hobs & Hexec & Hnext & Hnewsaved).
  exists final, trace. split; [exact Hsource|]. split; [exact Hsail|].
  split; [exact Hobs|]. split; [exact Hexec|]. split; [exact Hnext|].
  split; [exact Hnewsaved|]. split.
  - intros label h' ram' Hstep.
    exact (scalar_waiting_source_unique bus cfg irqs mtime h (sys_ram sys)
      label h' ram' Hwait Hnoexit Hstep).
  - intros waiting' final' mem' trace' Hrun.
    exact (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hsail).
Qed.
