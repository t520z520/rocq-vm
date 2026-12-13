(** * Full clocked board round for a machine timer interrupt *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge ClockBridge HartStateEquiv MachineRegisterEquiv
  TrapEquivProjection TrapEquivRegisters TrapEquivMtiRun IrqEquivMtiComposition
  TrapEquivEntry IrqEquivMtiFullState ScalarAccessBoardBoundary ScalarAccessBoardInterruptMacro
  SailRun PCBridge IrqEquivTrapBoundary EcallEbreakEquiv ScalarAccessBoardControls ScalarAccessDirectTranslationCache
  IrqEquivUpdateFull IrqEquivPriorityDispatch IrqEquivActive ScalarAccessUpdateMip PrivEquiv_MretSretMacro SailPhysicalBus
  ScalarAccessSourceBoardMacro MisaPreservation IrqEquivTimerProfile SailBoardInputs
  SeqMacroOutcome BoundaryOutcomeAgreement SailMacro HartTranslationPolicy
  SailScalarPhysicalBus ScalarAccessBoardBoundaryComposition ScalarAccessTrappedMacro
  ScalarAccessRetiredMacro ScalarAccessPmaRangeComposition ScalarAccessMtiHandlerState ScalarAccessBoardMtiInterrupt ScalarAccessBoardMtiFrame.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_sail_board_full_mti_interrupt_macro `{FloatOps}
    ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let next := apply_trap h true (interrupt_code IrqMTimer) (Z_to_bv 64 0) in
  let s_body := sample_retirement_state (sail_mip_before_callback s) in
  let s_inner := trap_machine_post_state s_body (hart_pc h) in
  let s_trap := put_sail_nextpc s_inner (hart_pc next) in
  let final := tick_clock_state (interrupt_try_step_state s_trap) in
  let sys' := scalar_source_board_tick (scalar_source_board next sys (sys_ram sys)) in
  R_scalar_board_boundary sys h s ->
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = Some IrqMTimer ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  (bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
   bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  bv_bit (csr_mstatus (hart_csr h)) 39 = false ->
  bv_bit (csr_mstatus (hart_csr h)) 38 = false ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s) ST.Machine = ('b"0") ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct (board_to_platform_cfg board 0)
      irqs mtime (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h (sys_ram sys)
      (mkHartMacroObservation (HTrap true (interrupt_code IrqMTimer)
        (Z_to_bv 64 0)) []) next (sys_ram sys) /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem false trace
      (HTrap true (interrupt_code IrqMTimer) (Z_to_bv 64 0)) /\
    scalar_board_macro_execution board step_no sys h s sys' next final /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
      sys sys' /\
    R_scalar_board_boundary sys' next final.
Proof.
  intros board irqs mtime mem next s_body s_inner s_trap final sys'
    Hboundary Hmachine Hwait Hselected HS Hvector Hlegal Hmpv Hgva Hsd Hfilter.
  assert (Hmtvec : ST.register_lookup TrapEquivEntry.sail_mtvec_reg s_body =
      csr_mtvec (hart_csr h)).
  { unfold s_body. rewrite sample_retirement_lookup_other,
      ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity.
    exact (R_mc_mtvec _ _ (R_hart_machine_csrs _ _
      (scalar_boundary_hart_related _ _ _ Hboundary))). }
  assert (Htarget : Sail.tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg s_body)
      mcause_mti = Some (hart_pc next)).
  { rewrite Hmtvec. unfold next. cbn [interrupt_code].
    destruct Hvector as [Hdirect|Hvectored].
    - exact (TrapEquivEntry.apply_trap_mti_direct_pc_agrees h (Z_to_bv 64 0) Hmachine Hdirect).
    - exact (TrapEquivEntry.apply_trap_mti_vectored_pc_agrees h (Z_to_bv 64 0) Hmachine Hvectored). }
  destruct (scalar_sail_mti_handler_state h s (hart_pc next)
    (scalar_boundary_hart_related _ _ _ Hboundary) Hmachine Htarget Hlegal Hmpv Hgva Hsd)
    as (handled & ti & tf & Hinner & Heq & Hfragment & Hhandle & Hbody).
  rewrite Heq in Hbody.
  destruct (scalar_mti_board_postlude_frame ram_size sys h s step_no Hboundary HS
    Hmachine Hwait Hbody Hfilter) as (Hfinal & Hdev & Hcache & Hcontrols & Hmip).
  destruct (scalar_sail_board_mti_interrupt_macro ram_size sys h s step_no (hart_pc next)
    Hboundary Hmachine Hwait Hselected HS Htarget Hlegal Hmpv Hgva Hsd eq_refl Hfinal Hdev Hcache Hcontrols Hmip)
    as (trace & Hsource & Hsail & Hobs & Hexecution & Hschedule).
  exists trace. split; [exact Hsource|]. split; [exact Hsail|]. split; [exact Hobs|].
  split; [exact Hexecution|]. split; [exact Hschedule|].
  exact (scalar_macro_execution_boundary _ _ _ _ _ _ _ _ Hexecution Hboundary).
Qed.
