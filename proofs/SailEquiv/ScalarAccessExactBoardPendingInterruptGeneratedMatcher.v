(** Generated dispatch reflection for an exact-board pending-interrupt trap.
    The generated Sail dispatch result is tied to the source selector by run
    determinism, then the checked typed round supplies the full macro endpoint. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SailRunDeterminism.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailBoardInputs.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import IrqEquivSelect.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull IrqEquivSourceMipBridge.
From RocqVMProofs.SailEquiv Require Import IrqEquivPriorityDispatch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardSampledDispatch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardPendingInterruptTypedRound.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import RamWriteAdapter.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition generated_interrupt_board := sail_rva20s64_board_config 0x80000000.
Local Definition generated_interrupt_handle :=
  sail_scalar_physical_effects generated_interrupt_board.
Local Definition generated_interrupt_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

(** The generated side provides the active-entry state and the actual
    sampled-priority dispatch run. *)
Definition scalar_exact_board_pending_interrupt_generated_admissible
    (i : macro_input) (s : ST.regstate) (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  exists intr target dispatch_trace,
    let sampled := sample_retirement_state (sail_mip_before_callback s) in
    sail_run generated_interrupt_handle
      (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) (Some (intr, target)) (sampled, mem) dispatch_trace.

(** For a supplied generated dispatch run, determine the source-selected IRQ,
    then construct the typed exact-board trap round.  The target-vector,
    EPC, and status-sync conditions remain explicit admission premises. *)
Theorem scalar_exact_board_pending_interrupt_generated_typed_matcher `{FloatOps}
    initial_ram disk sectors i sys h s waiting s1 mem1 actual_trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_pending_interrupt_generated_admissible
    i s (generated_interrupt_memory sys) ->
  (forall irq,
    let target := sail_target_of_source_irq (hart_csr h) (hart_priv h) irq in
    (target = ST.Machine ->
      (bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
       bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) /\
      bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
      bv_bit (csr_mstatus (hart_csr h)) 38 = false) /\
    (target = ST.Supervisor ->
      bv_extract 0 2 (csr_stvec (hart_csr h)) = Z_to_bv 2 0 \/
      bv_extract 0 2 (csr_stvec (hart_csr h)) = Z_to_bv 2 1)) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  sail_macro_step generated_interrupt_handle (input_step_no i)
    (input_exit_wait i) (input_tick i) s (generated_interrupt_memory sys)
    waiting s1 mem1 actual_trace ->
  exists irq intr target sys1 h1 observation,
    select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs generated_interrupt_board sys 0)
      (clint_mtime (sys_clint sys)) = Some irq /\
    intr = sail_interrupt_of irq /\
    target = sail_target_of_source_irq (hart_csr h) (hart_priv h) irq /\
    mem1 = generated_interrupt_memory sys1 /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s
      waiting sys1 h1 s1 actual_trace observation.
Proof.
  intros Hinv (Hexit & Hticks & Hactive & intr & target & dispatch_trace & Hgenerated)
    Hvectors Hepc Hsd Hactual.
  destruct Hinv as (Hreach & Hcoherent & Hboundary).
  assert (Hinv : scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s)
    by (split; [exact Hreach|split; assumption]).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hwait : hart_wait h = false).
  { apply (proj2 (proj2 (R_hart_wait h s Hhart))). exact Hactive. }
  destruct (scalar_exact_board_sampled_dispatch 0x80000000 sys h s
      (input_step_no i) false Hboundary)
    as (update_trace & expected_trace & Hupdate & Hexpected & _).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexpected Hgenerated)
    as (Hresult & _ & _).
  change (option_map (fun irq =>
    (sail_interrupt_of irq, sail_target_of_source_irq (hart_csr h) (hart_priv h) irq))
    (select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs generated_interrupt_board sys 0) (clint_mtime (sys_clint sys))) =
      Some (intr, target)) in Hresult.
  destruct (select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs generated_interrupt_board sys 0) (clint_mtime (sys_clint sys)))
    as [irq|] eqn:Hsel; [|discriminate Hresult].
  simpl in Hresult. inversion Hresult; subst intr target.
  assert (Hvectors_irq :
    (let target := sail_target_of_source_irq (hart_csr h) (hart_priv h) irq in
      target = ST.Machine ->
      (bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
       bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) /\
      bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
      bv_bit (csr_mstatus (hart_csr h)) 38 = false) /\
    (let target := sail_target_of_source_irq (hart_csr h) (hart_priv h) irq in
      target = ST.Supervisor ->
      bv_extract 0 2 (csr_stvec (hart_csr h)) = Z_to_bv 2 0 \/
      bv_extract 0 2 (csr_stvec (hart_csr h)) = Z_to_bv 2 1)).
  { exact (Hvectors irq). }
  destruct (scalar_exact_board_pending_interrupt_typed_round
      initial_ram disk sectors i sys h s irq Hinv Hwait Hsel
      (proj1 Hvectors_irq) (proj2 Hvectors_irq) Hepc Hsd Hexit Hticks)
    as (final & trace & Hround & Hcanonical).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Hactual Hcanonical) as (Hwaiting & Hstate & Hmem & Htrace).
  subst waiting s1 mem1 actual_trace.
  exists irq, (sail_interrupt_of irq),
    (sail_target_of_source_irq (hart_csr h) (hart_priv h) irq),
    (scalar_source_board_tick
      (scalar_source_board
        (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0))
        sys (sys_ram sys))),
    (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0)),
    (mkHartMacroObservation
      (HTrap true (interrupt_code irq) (Z_to_bv 64 0)) []).
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|exact Hround].
Qed.
