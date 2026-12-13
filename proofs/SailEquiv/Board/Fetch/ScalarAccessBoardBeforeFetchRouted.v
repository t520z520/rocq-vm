(** * Routed board correspondence before ordinary instruction fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacro SeqMacroOutcome StoreBuffer BoundaryOutcomeAgreement
  HartStateEquiv ClockBridge WfiBoundary IrqEquivTimerProfile IrqEquivPriorityDispatch IrqEquivUpdateFull
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  ScalarAccessBoardPendingInterrupt ScalarAccessBoardWaiting
  ScalarAccessPendingInterruptUnique ScalarAccessBoardBeforeFetch.

Import ListNotations.
Open Scope Z_scope.


Local Lemma scalar_labeled_macro_empty_bus_change `{FloatOps} {B C : Type}
    translate cfg irqs mtime (bus : BusSlaveRel B) (other : BusSlaveRel C)
    h b outcome h' b' c :
  hart_labeled_macro_step translate cfg irqs mtime bus h b
    (mkHartMacroObservation outcome []) h' b' ->
  hart_labeled_macro_step translate cfg irqs mtime other h c
    (mkHartMacroObservation outcome []) h' c.
Proof.
  intro Hmacro.
  remember (mkHartMacroObservation outcome []) as observation eqn:Hobs.
  destruct Hmacro as [initial start label ev middle mid out Hempty Haction Hbus Hdrain].
  inversion Hobs; subst label.
  assert (Htraces : hart_event_txns ev = [] /\ map drain_txn (hart_sbuf middle) = []).
  { apply app_eq_nil. congruence. }
  destruct Htraces as [Hbus_empty Hdrain_empty].
  replace ([] : list BusTxn) with (hart_event_txns ev ++ map drain_txn (hart_sbuf middle))
    by now rewrite Hbus_empty, Hdrain_empty.
  eapply LabeledMacro with (event := ev) (h1 := middle) (b1 := c).
  - exact Hempty.
  - exact Haction.
  - rewrite Hbus_empty. constructor.
  - rewrite Hdrain_empty. constructor.
Qed.

(** Covers every round in which a waiting or interrupt branch preempts
    ordinary instruction fetch on the fixed single-hart board. *)
Theorem scalar_sail_board_before_fetch_routed_macro `{FloatOps} ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let bus := bus_route_step board (MasterHart 0) in
  let cs := hart_csr h in
  let selected := select_pending_interrupt cs (hart_priv h) irqs mtime in
  let s_irq := sail_mip_before_callback s in
  R_scalar_board_boundary sys h s ->
  R_wfi_boundary h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  (hart_wait h = true ->
    Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
      (ST.register_lookup sail_priv_reg s_irq) = ('b"0") /\
    (pending_interrupts cs irqs mtime <> Z_to_bv 64 0 ->
      Sail.counter_priv_filter_bit
        (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
        (ST.register_lookup sail_priv_reg s_irq) = ('b"0"))) ->
  (forall irq, hart_wait h = false -> selected = Some irq ->
    let target := sail_target_of_source_irq cs (hart_priv h) irq in
    (target = ST.Machine ->
      (bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 0 \/
       bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 1) /\
      bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (target = ST.Supervisor ->
      bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 0 \/
      bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 1) /\
    legalize_epc (hart_pc h) = hart_pc h /\
    mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs /\
    Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s) target = ('b"0")) ->
  (hart_wait h = true \/ exists irq, selected = Some irq) ->
  exists outcome next finish trace,
    let sys' := scalar_source_board_tick (scalar_source_board next sys (sys_ram sys)) in
    let waiting := hart_wait next in
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation outcome []) next sys /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem waiting finish mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem waiting trace outcome /\
    scalar_board_macro_execution board step_no sys h s sys' next finish /\
    R_scalar_board_boundary sys' next finish /\
    R_wfi_boundary next finish /\
    (forall label h' sys_bus',
      hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
        label h' sys_bus' ->
      label = mkHartMacroObservation outcome [] /\ h' = next /\ sys_bus' = sys) /\
    (forall waiting' finish' mem' trace',
      sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
        s mem waiting' finish' mem' trace' ->
      waiting' = waiting /\ finish' = finish /\ mem' = mem /\ trace' = trace).
Proof.
  intros board cfg irqs mtime mem bus cs selected s_irq
    Hboundary Hsaved HS Hwaiting Hinterrupt Hbefore.
  destruct (scalar_sail_board_before_fetch_macro ram_size sys h s step_no
    Hboundary Hsaved HS Hwaiting Hinterrupt Hbefore)
    as (outcome & next & finish & trace & Hram & Hsail & Hobs & Hexec & Hnext & Hnewsaved & _ & Hunique).
  pose proof (scalar_labeled_macro_empty_bus_change translate_addr_direct cfg irqs mtime
    _ bus h (sys_ram sys) outcome next (sys_ram sys) sys Hram) as Hsource.
  exists outcome, next, finish, trace.
  split; [exact Hsource|]. split; [exact Hsail|]. split; [exact Hobs|].
  split; [exact Hexec|]. split; [exact Hnext|]. split; [exact Hnewsaved|].
  split; [|exact Hunique].
  intros label h' sys_bus' Hstep.
  destruct (hart_wait h) eqn:Hwait.
  - assert (Hnoexit : irq_exit_wfi irqs = false) by reflexivity.
    destruct (scalar_waiting_source_unique bus cfg irqs mtime h sys
      _ _ _ Hwait Hnoexit Hsource) as (Hlabel & Hfinish & _).
    destruct (scalar_waiting_source_unique bus cfg irqs mtime h sys
      _ _ _ Hwait Hnoexit Hstep) as (Hlabel' & Hfinish' & Hbus').
    rewrite Hlabel, Hfinish. now split.
  - destruct Hbefore as [Hwaiting_now | [irq Hsel]]; [discriminate |].
    destruct (scalar_pending_interrupt_source_unique bus cfg irqs mtime h sys
      _ _ _ irq Hwait Hsel Hsource) as (Hlabel & Hfinish & _).
    destruct (scalar_pending_interrupt_source_unique bus cfg irqs mtime h sys
      _ _ _ irq Hwait Hsel Hstep) as (Hlabel' & Hfinish' & Hbus').
    rewrite Hlabel, Hfinish. now split.
Qed.
