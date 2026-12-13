(** * Replay waiting rounds with machine pointer masking preserved *)
From Stdlib Require Import ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SailIrqUpdate IrqEquivUpdateFull ClockBridge HartStateEquiv
  SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule WfiEquivWake TryStepSuccess ICacheBoundary
  ScalarAccessPointerMask ScalarAccessSourceBoardMacro ScalarAccessBoardPostlude
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaWfiIdle ScalarAccessBoardExactPmaWfiWake.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_wfi_input i s (_ : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  exists info, sail_hart_state s = ST.HART_WAITING (ST.WAIT_WFI, info).

Local Lemma scalar_wfi_idle_mseccfg s :
  let mseccfg := ST.R_bitvector_64 ST.mseccfg in
  ST.register_lookup mseccfg (tick_clock_state (sample_retirement_state (sail_mip_before_callback s))) =
  ST.register_lookup mseccfg s.
Proof.
  intro mseccfg.
  rewrite tick_clock_lookup_other, sample_retirement_lookup_other by reflexivity.
  unfold sail_mip_before_callback. now rewrite register_lookup_set_other by reflexivity.
Qed.

Local Lemma scalar_wfi_wake_mseccfg s :
  let mseccfg := ST.R_bitvector_64 ST.mseccfg in
  ST.register_lookup mseccfg (tick_clock_state (successful_try_step_state
    (sail_wake_active_state (sample_retirement_state (sail_mip_before_callback s))))) =
  ST.register_lookup mseccfg s.
Proof.
  intro mseccfg. unfold sail_wake_active_state.
  rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other, register_lookup_set_other,
    sample_retirement_lookup_other by reflexivity.
  unfold sail_mip_before_callback. now rewrite register_lookup_set_other by reflexivity.
Qed.

Theorem scalar_exact_board_observed_wfi_round `{FloatOps} initial_ram disk sectors
    i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_wfi_input i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' outcome,
    (outcome = HWfiIdle \/ outcome = HWfiWake) /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace outcome /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final /\
    final_mem = board_memory sys'.
Proof.
  intros ((Hreach & Hcache & Hboundary) & Hpmm) (Hexit & Htick & info & Hwaiting) Hactual.
  assert (Hwait : hart_wait h = true).
  { apply (proj2 (proj1 (R_hart_wait _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)))).
    now exists ST.WAIT_WFI, info. }
  rewrite Hexit, Htick in Hactual.
  assert (Hcanonical : exists canonical_wait canonical_final canonical_trace sys' h' outcome,
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) canonical_wait canonical_final (board_memory sys) canonical_trace /\
    sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) canonical_wait canonical_trace outcome /\
    (outcome = HWfiIdle \/ outcome = HWfiWake) /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    R_scalar_exact_board_boundary 0x80000000 sys' h' canonical_final /\
    icache_byte_matches_ram (sys_ram sys') (hart_icache h') /\
    scalar_pmm_disabled canonical_final PrivM /\ board_memory sys = board_memory sys').
  { destruct (decide (pending_interrupts (hart_csr h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) = Z_to_bv 64 0)) as [Hquiet | Hpending].
    - destruct (scalar_exact_board_wfi_idle_macro 0x80000000 sys h s
        (input_step_no i) Hboundary Hwait Hquiet)
        as (t & _ & Hrun & Hobserve & Hsource & Hnext).
      do 6 eexists.
      split; [exact Hrun|]. split; [exact Hobserve|]. split; [now left|].
      split; [exact Hsource|]. split; [exact Hnext|]. split; [exact Hcache|].
      split; [|reflexivity].
      unfold scalar_pmm_disabled in *.
      now rewrite scalar_wfi_idle_mseccfg.
    - destruct (scalar_exact_board_wfi_wake_macro 0x80000000 sys h s
        (input_step_no i) Hboundary Hwait Hpending)
        as (t & _ & Hrun & Hobserve & Hsource & Hnext).
      do 6 eexists.
      split; [exact Hrun|]. split; [exact Hobserve|]. split; [now right|].
      split; [exact Hsource|]. split; [exact Hnext|]. split; [exact Hcache|].
      split; [|reflexivity].
      unfold scalar_pmm_disabled in *.
      now rewrite scalar_wfi_wake_mseccfg. }
  destruct Hcanonical as (canonical_wait & canonical_final & canonical_trace & sys' & h' & outcome &
    Hrun & Hobserve & Houtcome & Hsource & Hnext & Hcoherent & Hpmm' & Hmem).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (Hwaiting' & Hfinal & Hfinal_mem & Htrace).
  subst waiting final final_mem trace.
  exists sys', h', outcome. split; [exact Houtcome|]. split; [now rewrite Hexit|].
  split; [exact Hsource|]. split; [|exact Hmem].
  split; [|exact Hpmm'].
  split; [|exact (conj Hcoherent Hnext)].
  eapply rt_trans; [exact Hreach|].
  now apply scalar_exact_board_silent_steps_reachable.
Qed.
