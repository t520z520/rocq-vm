(** * Board correspondence for an active hart with a selected interrupt *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  IrqEquivTimerProfile IrqEquivPriorityDispatch ScalarAccessBoardBoundary
  ScalarAccessPendingInterruptUnique
  ScalarAccessBoardMachineIrq ScalarAccessBoardSupervisorIrq
  ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  SeqMacroOutcome BoundaryOutcomeAgreement SailPhysicalBus SailScalarPhysicalBus.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_pending_interrupt_macro `{FloatOps} ram_size sys h s step_no irq :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let target := sail_target_of_source_irq cs (hart_priv h) irq in
  let code := interrupt_code irq in
  let outcome := HTrap true code (Z_to_bv 64 0) in
  let next := apply_trap h true code (Z_to_bv 64 0) in
  let sys' := scalar_source_board_tick (scalar_source_board next sys (sys_ram sys)) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = Some irq ->
  (target = ST.Machine ->
    (bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 0 \/
     bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 1) /\
    bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (target = ST.Supervisor ->
    bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 0 \/
    bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 1) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s) target = ('b"0") ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation outcome []) next (sys_ram sys) /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem false trace outcome /\
    scalar_board_macro_execution board step_no sys h s sys' next final /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    R_scalar_board_boundary sys' next final /\
    (forall label h' ram',
      hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
        label h' ram' ->
      label = mkHartMacroObservation outcome [] /\ h' = next /\ ram' = sys_ram sys) /\
    (forall waiting final' mem' trace',
      sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
        s mem waiting final' mem' trace' ->
      waiting = false /\ final' = final /\ mem' = mem /\ trace' = trace).
Proof.
  intros board cfg irqs mtime mem bus cs target code outcome next sys'
    Hboundary HS Hwait Hselected Hmachine Hsupervisor Hlegal Hsd Hfilter.
  assert (Htarget : target = ST.Machine \/ target = ST.Supervisor).
  { unfold target, sail_target_of_source_irq. destruct (hart_priv h); [| |now left];
      destruct (bv_bit (csr_mideleg cs) (Z.to_N (interrupt_code irq)));
      [now right | now left | now right | now left]. }
  assert (Hexists : exists final trace,
      hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
        (mkHartMacroObservation outcome []) next (sys_ram sys) /\
      sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
        s mem false final mem trace /\
      sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
        step_no false s mem false trace outcome /\
      scalar_board_macro_execution board step_no sys h s sys' next final /\
      clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
      R_scalar_board_boundary sys' next final).
  { destruct Htarget as [HM|HSp].
  - destruct (Hmachine HM) as (Hvector & Hmpv & Hgva). rewrite HM in Hfilter.
    destruct (scalar_sail_board_machine_interrupt_macro ram_size sys h s step_no irq
      Hboundary HS Hwait Hselected HM Hvector Hlegal Hmpv Hgva Hsd Hfilter)
      as (trace & Hrun).
    do 2 eexists. exact Hrun.
  - rewrite HSp in Hfilter.
    destruct (scalar_sail_board_supervisor_interrupt_macro ram_size sys h s step_no irq
      Hboundary HS Hwait Hselected HSp (Hsupervisor HSp) Hlegal Hsd Hfilter)
      as (trace & Hrun).
    do 2 eexists. exact Hrun. }
  destruct Hexists as (final & trace & Hsource & Hsail & Hobs & Hexecution & Hschedule & Hnext).
  exists final, trace. split; [exact Hsource|]. split; [exact Hsail|].
  split; [exact Hobs|]. split; [exact Hexecution|]. split; [exact Hschedule|].
  split; [exact Hnext|]. split.
  - intros label h' ram' Hstep.
    exact (scalar_pending_interrupt_source_unique bus cfg irqs mtime h (sys_ram sys)
      label h' ram' irq Hwait Hselected Hstep).
  - intros waiting final' mem' trace' Hrun.
    exact (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hsail).
Qed.
