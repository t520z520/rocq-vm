(** * Any supported interrupt dispatched to machine mode at the board boundary *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  PCBridge ClockBridge HartStateEquiv MachineRegisterEquiv TrapEquivEntry EcallEbreakEquiv
  IrqEquivSelect IrqEquivPriorityDispatch IrqEquivTimerProfile IrqEquivUpdateFull
  IrqEquivActive IrqEquivTrapBoundary ScalarAccessUpdateMip PrivEquiv_MretSretMacro
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  ScalarAccessBoardInterruptMacro ScalarAccessPmaRangeComposition
  ScalarAccessMachineIrqHandler ScalarAccessMachineIrqHart ScalarAccessBoardMachineIrqFrame
  TrapEquivRegisters SeqMacroOutcome BoundaryOutcomeAgreement SailPhysicalBus SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_machine_interrupt_macro `{FloatOps} ram_size sys h s step_no irq :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let code := interrupt_code irq in
  let intr := sail_interrupt_of irq in
  let outcome := HTrap true code (Z_to_bv 64 0) in
  let next := apply_trap h true code (Z_to_bv 64 0) in
  let inner := machine_irq_post_state intr sampled (hart_pc h) in
  let handler := put_sail_nextpc inner (hart_pc next) in
  let final := tick_clock_state (interrupt_try_step_state handler) in
  let sys' := scalar_source_board_tick (scalar_source_board next sys (sys_ram sys)) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = Some irq ->
  sail_target_of_source_irq (hart_csr h) (hart_priv h) irq = ST.Machine ->
  (bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  bv_bit (csr_mstatus (hart_csr h)) 39 = false ->
  bv_bit (csr_mstatus (hart_csr h)) 38 = false ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s) ST.Machine = ('b"0") ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation outcome []) next (sys_ram sys) /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem false trace outcome /\
    scalar_board_macro_execution board step_no sys h s sys' next final /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    R_scalar_board_boundary sys' next final.
Proof.
  intros board cfg irqs mtime mem bus sampled code intr outcome next inner handler final sys'
    Hboundary HS Hwait Hselected Hmachine Hvector Hlegal Hmpv Hgva Hsd Hfilter.
  pose proof (scalar_boundary_hart_related _ _ _ Hboundary) as Hrelated.
  assert (Hnondeleg : (negb (bool_decide (hart_priv h = PrivM)) &&
      bv_bit (csr_mideleg (hart_csr h)) (Z.to_N code))%bool = false).
  { unfold code.
    destruct (bool_decide (hart_priv h = PrivM)) eqn:Hm; [reflexivity|].
    apply bool_decide_eq_false_1 in Hm.
    change (bv_bit (csr_mideleg (hart_csr h)) (Z.to_N (interrupt_code irq)) = false).
    unfold sail_target_of_source_irq in Hmachine.
    destruct (hart_priv h); try contradiction;
      destruct (bv_bit (csr_mideleg (hart_csr h)) (Z.to_N (interrupt_code irq)));
      [discriminate Hmachine | reflexivity | discriminate Hmachine | reflexivity]. }
  assert (Hsample : R_hart h sampled).
  { unfold sampled, sail_mip_before_callback.
    apply R_hart_sample_retirement. now apply R_hart_set_mip. }
  assert (Hpc : sail_pc sampled = hart_pc h) by exact (eq_sym (rh_pc _ _ Hsample)).
  assert (Hmtvec : ST.register_lookup sail_mtvec_reg sampled = csr_mtvec (hart_csr h)).
  { exact (R_mc_mtvec _ _ (R_hart_machine_csrs _ _ Hsample)). }
  assert (Htarget : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg sampled)
      (generated_machine_irq_cause intr sampled) = Some (hart_pc next)).
  { rewrite Hmtvec. unfold next, apply_trap, take_trap. rewrite Hnondeleg.
    exact (generated_machine_irq_vector_agrees irq sampled (csr_mtvec (hart_csr h)) Hvector). }
  destruct (sail_trap_handler_machine_irq_run intr sampled (sail_pc sampled) (hart_pc next)
      Htarget) as (ti & Hinner).
  destruct (sail_handle_machine_interrupt_from_inner sampled intr (hart_pc next)
      (machine_irq_post_state intr sampled (sail_pc sampled)) ti Hinner) as (th & Hhandle).
  rewrite Hpc in Hhandle.
  assert (Hhandle_board : exists trace,
      sail_run (sail_scalar_physical_effects board) (Sail.handle_interrupt intr ST.Machine)
        (sampled, mem) tt (handler, mem) trace).
  { exists th. exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ Hhandle). }
  pose proof (R_hart_active h s Hrelated Hwait) as Hactive.
  assert (Hhandler_active : ST.register_lookup SailPostlude.sail_hart_state_reg handler =
      ST.HART_ACTIVE tt).
  { unfold handler, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    unfold inner. rewrite machine_irq_post_state_frame by discriminate.
    exact (R_hart_active h sampled Hsample Hwait). }
  assert (Hhandler_trigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg handler =
      None).
  { unfold handler, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity.
    unfold inner. rewrite machine_irq_post_state_frame by discriminate.
    exact (R_hart_no_trigger_index h sampled Hsample). }
  pose proof (sail_machine_irq_body_R_hart h sampled irq Hsample Hnondeleg Hlegal Hmpv Hgva Hsd)
    as Hbody.
  destruct (scalar_machine_irq_board_postlude_frame ram_size sys h s step_no irq
      Hboundary HS Hnondeleg Hwait Hbody Hfilter) as (Hfinal & Hdev & Hcache & Hcontrol & Hsoftware).
  assert (Hbound_final : R_scalar_board_boundary sys' next final).
  { unfold sys'. eapply (scalar_board_boundary_after_ram_step sys h s next final (sys_ram sys));
      try assumption.
    unfold next. rewrite hart_sbuf_apply_trap. exact (scalar_boundary_sbuf_empty _ _ _ Hboundary). }
  destruct (scalar_sail_board_interrupt_from_handler ram_size sys h s step_no irq handler
    Hboundary HS Hwait Hselected Hactive ltac:(rewrite Hmachine; exact Hhandle_board)
    Hhandler_active Hhandler_trigger Hbound_final)
    as (trace & Hsource & Hsail & Hobs & Hexecution & Hschedule).
  exists trace. split; [exact Hsource|]. split; [exact Hsail|]. split; [exact Hobs|].
  split; [exact Hexecution|]. now split.
Qed.
