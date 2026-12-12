(** Focused typed exact-board WFI entry round and matcher.  It reuses the actual matched-fetch entry provider and keeps scheduler
    admission independent from source transaction details. *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import RAM CLINT Interface.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39 Ast.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailRunDeterminism SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SeqMacroOutcome BoundaryOutcomeAgreement ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardExactPmaWfiEntry.
From RocqVMProofs.SailEquiv Require SailPostlude.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import WfiEquiv_ActiveBody.
From RocqVMProofs.SailEquiv Require Import ScalarPagingProfilePreservation.
From RocqVMProofs.SailEquiv Require Import SatpModePreservation.
From RocqVMProofs.SailEquiv Require Import Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import SailBoardInputs.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDirectTranslationCache.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardSoftwareMip.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessReadRunInversion.
Import ListNotations.
Open Scope Z_scope.

Local Definition wfi_board := sail_rva20s64_board_config 0x80000000.
Local Definition wfi_handle := sail_scalar_physical_effects wfi_board.
Local Definition wfi_board_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

(** The scheduler-side callback needed for a WFI-entry round.  This is the
    small, reusable admission shape: the actual sampled fetch is supplied,
    while the source-side matched fetch is derived from the exact boundary. *)
Definition scalar_exact_board_wfi_entry_typed_admissible
    (i : macro_input) (s : ST.regstate) (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\
  macro_ticks_once i /\
  exists fetched fetch_trace,
    sail_run wfi_handle (Sail.fetch tt)
      (sample_retirement_state (sail_mip_before_callback s), mem)
      (ST.F_Base wfi_base_word) (fetched, mem) fetch_trace.

(** Build one typed RAM round from the canonical actual-fetch entry proof. *)
Theorem scalar_exact_board_wfi_entry_typed_round_from_fetch `{FloatOps}
    ram disk sectors i sys h s :
  scalar_exact_board_fetch_fault_invariant ram disk sectors sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs wfi_board sys 0) (clint_mtime (sys_clint sys)) = None ->
  (hart_priv h = PrivM \/ hart_priv h = PrivS) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  (exists fetched fetch_trace,
    sail_run wfi_handle (Sail.fetch tt)
      (sample_retirement_state (sail_mip_before_callback s), wfi_board_memory sys)
      (ST.F_Base wfi_base_word) (fetched, wfi_board_memory sys) fetch_trace) ->
  input_exit_wait i = false -> macro_ticks_once i ->
  exists txns tlb ic final trace,
    let h1 := enter_wfi (board_to_platform_cfg wfi_board 0)
      (set_icache (set_tlb h tlb) ic) 4 in
    let sys1 := scalar_source_board_tick (scalar_source_board h1 sys (sys_ram sys)) in
    scalar_exact_board_ram_outcome_round ram disk sectors i sys h s true sys1 h1 final trace
      (mkHartMacroObservation HWfiEntered txns) /\
    sail_macro_step wfi_handle (input_step_no i) (input_exit_wait i) (input_tick i) s
      (wfi_board_memory sys) true final (wfi_board_memory sys1) trace.
Proof.
  intros Hinv Hwait Hnone Hpriv Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hexit Hticks.
  destruct Hinv as (Hreach & Hcoherent_inv & Hexact_in).
  destruct (scalar_exact_board_wfi_entry_actual_sampled_fetch_with_controls
    sys h s (input_step_no i) Hexact_in Hwait Hnone Hpriv Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch)
    as (txns & tlb & ic & final & trace & Hsource & Hrun & Houtcome & Hschedule & Hexact & Hcoherent_out & Hcontrols).
  set (h1 := enter_wfi (board_to_platform_cfg wfi_board 0)
    (set_icache (set_tlb h tlb) ic) 4).
  set (sys1 := scalar_source_board_tick (scalar_source_board h1 sys (sys_ram sys))).
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hexact) as Hbuffer.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hexact) as Hrel.
  pose proof (scalar_exact_boundary_devices _ _ _ _ Hexact) as Hdev.
  pose proof (scalar_exact_boundary_cache _ _ _ _ Hexact) as Hcache.
  pose proof (scalar_exact_boundary_software_mip _ _ _ _ Hexact) as Hsoft.
  assert (Hinv_out : scalar_exact_board_fetch_fault_invariant ram disk sectors sys1 h1 final).
  { unfold scalar_exact_board_fetch_fault_invariant.
    split.
    - eapply rt_trans; [exact Hreach|].
      now apply scalar_exact_board_silent_steps_reachable.
    - exact (conj Hcoherent_out Hexact). }
  assert (Hmacro : scalar_board_macro_execution wfi_board (input_step_no i) sys h s sys1 h1 final).
  { eapply scalar_board_macro_execution_from_clocked_ram_postlude
      with (ram' := sys_ram sys) (waiting := true) (trace := trace).
    - exact Hschedule.
    - exact Hrun.
    - exact Hbuffer.
    - exact Hrel.
    - exact Hdev.
    - exact Hcache.
    - exact Hcontrols.
    - exact Hsoft. }
  assert (Hclocked : scalar_board_clocked_macro_execution wfi_board
      (input_step_no i) sys h s sys1 h1 final).
  { now apply scalar_board_clocked_macro_from_controls. }
  exists txns, tlb, ic, final, trace. split.
  - constructor.
    + exact Hsource.
    + change (sail_macro_observes_hart_outcome wfi_handle (input_step_no i)
        (input_exit_wait i) s (wfi_board_memory sys) true trace HWfiEntered).
      rewrite Hexit. exact Houtcome.
    + exact Hclocked.
    + exact Hinv_out.
    + exact Hcontrols.
  - rewrite Hexit.
    unfold sail_macro_step, sail_macro_program in Hrun |- *.
    destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
      as (after_step & result & tstep & tclock & Hstep & Hclock & ->).
    eapply sail_run_bind; [exact Hstep|].
    rewrite (Hticks result). exact Hclock.
Qed.

(** Source-side callback inputs used by the exact-boundary profile
    reflector.  They are precisely the non-fetch premises of the checked
    actual-sampled-fetch entry theorem. *)
Record scalar_exact_board_wfi_entry_source_callback
    (sys : SysState) (h : HartState) (s : ST.regstate) : Prop := {
  wfi_cb_not_waiting : hart_wait h = false;
  wfi_cb_no_irq : select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs wfi_board sys 0) (clint_mtime (sys_clint sys)) = None;
  wfi_cb_priv : hart_priv h = PrivM \/ hart_priv h = PrivS;
  wfi_cb_paging : hart_scalar_paging_profile h;
  wfi_cb_satp : hart_satp_mode_legal h;
  wfi_cb_pmp : sv39_pmp_addresses_legal (csr_pmp (hart_csr h));
  wfi_cb_coherent : icache_byte_matches_ram (sys_ram sys) (hart_icache h);
  wfi_cb_aligned : is_aligned (hart_pc h) W2 = true
}.

(** The actual callback matcher.  The scheduler admission contains only
    the observable WFI fetch and clock policy; this source callback is filled
    by the exact-boundary reachability/profile reflector at the integration
    site. *)
Theorem scalar_exact_board_wfi_entry_typed_matcher_callback `{FloatOps}
    ram disk sectors i sys h s waiting s1 mem1 trace :
  scalar_exact_board_fetch_fault_invariant ram disk sectors sys h s ->
  scalar_exact_board_wfi_entry_source_callback sys h s ->
  scalar_exact_board_wfi_entry_typed_admissible i s (wfi_board_memory sys) ->
  sail_macro_step wfi_handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (wfi_board_memory sys) waiting s1 mem1 trace ->
  exists sys1 h1 observation,
    mem1 = wfi_board_memory sys1 /\
    scalar_exact_board_ram_outcome_round ram disk sectors i sys h s waiting sys1 h1 s1 trace observation.
Proof.
  intros Hinv Hsource_cb Hadmit Hactual.
  destruct Hsource_cb as [Hwait Hnone Hpriv Hpaging Hsatp Hpmp Hcoherent Haligned].
  destruct Hadmit as (Hexit & Hticks & Hfetch).
  destruct (scalar_exact_board_wfi_entry_typed_round_from_fetch ram disk sectors i sys h s
      Hinv Hwait Hnone Hpriv Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hexit Hticks)
    as (txns & tlb & ic & final & canonical & Htyped & Hcanonical).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Hactual Hcanonical) as (Hwaiting & Hstate & Hmem & Htrace).
  subst waiting s1 trace mem1.
  exists (scalar_source_board_tick
      (scalar_source_board
        (enter_wfi (board_to_platform_cfg wfi_board 0)
          (set_icache (set_tlb h tlb) ic) 4) sys (sys_ram sys))),
    (enter_wfi (board_to_platform_cfg wfi_board 0)
      (set_icache (set_tlb h tlb) ic) 4),
    (mkHartMacroObservation HWfiEntered txns).
  split; [reflexivity|exact Htyped].
Qed.
