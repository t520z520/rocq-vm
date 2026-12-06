(** * Two-sided board correspondence before ordinary instruction fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  HartStateEquiv ClockBridge WfiBoundary IrqEquivTimerProfile IrqEquivPriorityDispatch IrqEquivUpdateFull
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  ScalarAccessBoardPendingInterrupt ScalarAccessBoardWaiting.

Import ListNotations.
Open Scope Z_scope.

(** Covers every round in which a waiting or interrupt branch preempts
    ordinary instruction fetch on the fixed single-hart board. *)
Theorem scalar_sail_board_before_fetch_macro `{FloatOps} ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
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
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation outcome []) next (sys_ram sys) /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem waiting finish mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem waiting trace outcome /\
    scalar_board_macro_execution board step_no sys h s sys' next finish /\
    R_scalar_board_boundary sys' next finish /\
    R_wfi_boundary next finish /\
    (forall label h' ram',
      hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
        label h' ram' ->
      label = mkHartMacroObservation outcome [] /\ h' = next /\ ram' = sys_ram sys) /\
    (forall waiting' finish' mem' trace',
      sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
        s mem waiting' finish' mem' trace' ->
      waiting' = waiting /\ finish' = finish /\ mem' = mem /\ trace' = trace).
Proof.
  intros board cfg irqs mtime mem bus cs selected s_irq
    Hboundary Hsaved HS Hwaiting Hinterrupt Hbefore.
  destruct (hart_wait h) eqn:Hwait.
  - destruct (Hwaiting eq_refl) as [Hcy Hir].
    destruct (scalar_sail_board_waiting_macro ram_size sys h s step_no
      Hboundary Hwait Hsaved HS Hcy Hir)
      as (finish & trace & Hround).
    do 2 eexists. exists finish, trace. exact Hround.
  - destruct Hbefore as [Hwaiting_now | [irq Hsel]]; [discriminate |].
    destruct (Hinterrupt irq eq_refl Hsel) as (HM & HSp & Hepc & Hsd & Hcy).
    destruct (scalar_sail_board_pending_interrupt_macro ram_size sys h s step_no irq
      Hboundary HS Hwait Hsel HM HSp Hepc Hsd Hcy)
      as (finish & trace & Hsource & Hsail & Hobs & Hexec & _ & Hnext & Hsrc_unique & Hsail_unique).
    assert (Hactive : hart_wait (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0)) = false).
    { unfold apply_trap. destruct (take_trap _ _ _ _ _ _) as [[? ?] ?]. reflexivity. }
    do 2 eexists. exists finish, trace.
    split; [exact Hsource|]. cbn zeta.
    rewrite Hactive.
    split; [exact Hsail|]. split; [exact Hobs|]. split; [exact Hexec|].
    split; [exact Hnext|]. split; [now apply R_wfi_boundary_active|].
    split; assumption.
Qed.
