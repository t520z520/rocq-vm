(** Reflect actual WFI entry guards to the reachable source boundary. *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailRunDeterminism.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailBoardInputs.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import MachineRegisterEquiv.
From RocqVMProofs.SailEquiv Require Import IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require Import IrqEquivSelect.
From RocqVMProofs.SailEquiv Require Import IrqEquivSourceMipBridge.
From RocqVMProofs.SailEquiv Require Import ScalarAccessNoIrqDispatch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSampledNoIrq.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSoftwareMip.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaReachableDataProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardWfiEntryTypedMatcher.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition wfi_board := ScalarAccessExactBoardWfiEntryTypedMatcher.wfi_board.
Local Definition wfi_handle := ScalarAccessExactBoardWfiEntryTypedMatcher.wfi_handle.
Local Definition wfi_board_memory := ScalarAccessExactBoardWfiEntryTypedMatcher.wfi_board_memory.

(** The generated side supplies the active state at macro entry, the actual
    no-interrupt dispatch, and a sampled M/S privilege witness.  The WFI fetch
    and policy guards are the ordinary typed scheduler admission.  No U-mode
    case is admitted. *)
Definition scalar_exact_board_wfi_entry_generated_admissible
    (i : macro_input) (s : ST.regstate) (mem : SailPhysicalMemory) : Prop :=
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  exists dispatch_trace,
    let sampled := sample_retirement_state (sail_mip_before_callback s) in
    sail_run wfi_handle
      (Sail.dispatchInterrupt (ST.register_lookup ClockBridge.sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) dispatch_trace /\
  (ST.register_lookup ClockBridge.sail_priv_reg
      (sample_retirement_state (sail_mip_before_callback s)) = ST.Machine \/
   ST.register_lookup ClockBridge.sail_priv_reg
      (sample_retirement_state (sail_mip_before_callback s)) = ST.Supervisor) /\
  scalar_exact_board_wfi_entry_typed_admissible i s mem.

(** Reflect generated entry guards back to source state using the exact
    boundary relation.  The no-interrupt result is transported by determinism
    against the canonical source-selected dispatch; the remaining paging/PMP,
    coherence, and PC premises come directly from the reachable profile and
    invariant. *)
Theorem scalar_exact_board_wfi_entry_reflect_generated_callback `{FloatOps}
    ram disk sectors i sys h s :
  scalar_exact_board_fetch_fault_invariant ram disk sectors sys h s ->
  scalar_exact_board_wfi_entry_generated_admissible i s (wfi_board_memory sys) ->
  scalar_exact_board_wfi_entry_source_callback sys h s.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (Hactive_s & dispatch_trace & Hdispatch & Hpriv_sample & Htyped_admit).
  destruct Htyped_admit as (Hexit & Hticks & Hfetch).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hwait : hart_wait h = false).
  { apply (proj2 (proj2 (R_hart_wait h s Hhart))).
    exact Hactive_s. }
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s
      (input_step_no i) false Hboundary)
    as (_ & Hmip & Hmask & Hsample_rel & _ & _ & _ & Hmisa).
  set (sampled := sample_retirement_state (sail_mip_before_callback s)).
  set (irqs := derive_irqs wfi_board sys 0).
  set (mtime := clint_mtime (sys_clint sys)).
  set (mem := wfi_board_memory sys).
  assert (HS : @Operators_mwords.eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup sail_r_misa sampled)) ('b"1") = true).
  { change (ST.register_lookup sail_r_misa sampled = rva20s64_misa) in Hmisa.
    change (@Operators_mwords.eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup sail_r_misa sampled)) ('b"1") = true).
    rewrite Hmisa. reflexivity. }
  assert (Hmask_sampled : six_irq_mask (sail_mip_raw sampled)).
  { unfold sampled, sail_mip_raw. rewrite sample_retirement_lookup_other by reflexivity.
    exact Hmask. }
  assert (Hmip_sampled : source_sail_mip_boundary (hart_csr h) irqs mtime sampled).
  { unfold sampled, irqs, mtime. apply scalar_sample_retirement_mip_boundary.
    exact Hmip. }
  destruct (sail_scalar_dispatch_interrupt_agrees wfi_board h sampled mem irqs mtime
      Hsample_rel HS Hmip_sampled Hmask_sampled) as (expected_trace & Hexpected).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexpected Hdispatch)
    as (Hresult & _ & _).
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None).
  { destruct (select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime)
      as [irq|] eqn:Hselect; [|reflexivity].
    simpl in Hresult. discriminate Hresult. }
  assert (Hpriv : hart_priv h = PrivM \/ hart_priv h = PrivS).
  { pose proof (R_hart_privilege h sampled Hsample_rel) as Hrelated_priv.
    change (ST.register_lookup ClockBridge.sail_priv_reg sampled =
      MachineRegisterEquiv.sail_privilege_of (hart_priv h)) in Hrelated_priv.
    change (ST.register_lookup ClockBridge.sail_priv_reg sampled = ST.Machine \/
      ST.register_lookup ClockBridge.sail_priv_reg sampled = ST.Supervisor) in Hpriv_sample.
    rewrite Hrelated_priv in Hpriv_sample.
    destruct (hart_priv h); simpl in Hpriv_sample;
      [destruct Hpriv_sample; discriminate|now right|now left]. }
  destruct (scalar_exact_board_reachable_data_profile ram disk sectors sys h s
      Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hpmp & Haligned & _).
  constructor; assumption.
Qed.

(** Convenience form for the already drafted matcher callback. *)
Theorem scalar_exact_board_wfi_entry_typed_matcher_generated `{FloatOps}
    ram disk sectors i sys h s waiting s1 mem1 trace :
  scalar_exact_board_fetch_fault_invariant ram disk sectors sys h s ->
  scalar_exact_board_wfi_entry_generated_admissible i s (wfi_board_memory sys) ->
  sail_macro_step wfi_handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (wfi_board_memory sys) waiting s1 mem1 trace ->
  exists sys1 h1 observation,
    mem1 = wfi_board_memory sys1 /\
    scalar_exact_board_ram_outcome_round ram disk sectors i sys h s waiting sys1 h1 s1 trace observation.
Proof.
  intros Hinv Hgenerated Hactual.
  pose proof Hgenerated as (_ & dispatch_trace & _ & _ & Hadmit).
  eapply scalar_exact_board_wfi_entry_typed_matcher_callback;
    [exact Hinv| |exact Hadmit|exact Hactual].
  exact (scalar_exact_board_wfi_entry_reflect_generated_callback
    ram disk sectors i sys h s Hinv Hgenerated).
Qed.
