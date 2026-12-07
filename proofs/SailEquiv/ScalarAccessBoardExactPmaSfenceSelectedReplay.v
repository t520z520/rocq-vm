(** * Exact-PMA replay for certified SFENCE.VMA selector encodings *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull EcallEbreakEquiv_CDecode MacroSchedule XRegBridge
  ICacheBoundary JumpAlignment Sv39EquivSfenceExec
  ScalarAccessBoardSfenceAll ScalarAccessBoardSfenceSelected
  ScalarAccessBoardExactPmaSfence ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardInitialBare ScalarAccessBoardReachableProfile
  ScalarAccessBoardReachableFetch BoardCurrentPcAlignment
  ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require ActualResetRHart SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_sfence_decoder_read (event : SI.iEvent (fun _ => ST.exception)) : Prop :=
  match event with
  | SI.IEvent (SI.RegRead r _) _ => r = sail_r_misa
  | _ => False
  end.

(** The same raw word fixes both selectors. The generated decoder
    trace can be transferred to the fetched register state using MISA. *)
Definition scalar_exact_board_sfence_decoded s raw rs1 rs2 : Prop :=
  decode32 raw = Some (I_SFenceVMA rs1 rs2) /\
  exists decoder trace,
    ST.register_lookup sail_r_misa decoder = ST.register_lookup sail_r_misa s /\
    sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      decoder (scalar_sfence_selected_sail rs1 rs2) decoder trace /\
    Forall scalar_sfence_decoder_read trace.

Definition scalar_exact_board_sfence_selected_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  scalar_exact_board_sfence_permitted s /\
  (exists raw rs1 rs2 fetched trace,
    scalar_exact_board_sfence_decoded s raw rs1 rs2 /\
    (bv_unsigned rs1 <> 0 -> sv39_va_canonical (sail_xread s rs1) = true) /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_sfence_selected_round i sys h s :
  related sys h s ->
  scalar_exact_board_sfence_selected_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hdispatch & Hperm & raw & rs1 & rs2 & actual_fetched & actual_trace
      & Hdecs & Hva_canonical & Hactual).
  destruct Hdecs as (Hsource_decode & decoder & td & Hmisa & Hdecode & Hreads).
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hwait : hart_wait h = false).
  { exact (proj2 (proj2 (R_hart_wait h s Hhart)) Hactive). }
  pose proof (ScalarAccessBoardExactPmaSfence.scalar_exact_board_sfence_permission_reflect
    h s Hhart Hperm) as Hallowed.
  assert (Hcanonical : forall addr, sfence_va_selector h rs1 = Some addr ->
    sv39_va_canonical addr = true).
  { intros addr Hselector. unfold sfence_va_selector in Hselector.
    destruct (bool_decide (bv_unsigned rs1 = 0)) eqn:Hzero; [discriminate|].
    inversion Hselector; subst addr.
    rewrite (R_hart_xregs h s Hhart rs1).
    apply bool_decide_eq_false_1 in Hzero. exact (Hva_canonical Hzero). }
  assert (Hdecode_on_misa : forall sd,
    ST.register_lookup sail_r_misa sd = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      sd (scalar_sfence_selected_sail rs1 rs2) sd trace).
  { intros sd Hsame. exists td.
    eapply replay_register_reads; [exact Hdecode|].
    eapply Forall_impl; [|exact Hreads].
    intros [T event answer] Hevent.
    destruct event; cbn [scalar_sfence_decoder_read read_event_agrees] in *; try contradiction.
    now rewrite Hevent, Hmisa, Hsame. }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  pose proof Hreach as Hprofile. unfold scalar_board_reset_sys in Hprofile.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys h Hprofile Hlookup) as (_ & Hpaging & Hsatp & _ & Hpmp).
  destruct (reachable_board_current_pc_bit0_clear board ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys eq_refl Hprofile) as [_ Hpc].
  pose proof (scalar_pc_half_alignment_of_bit0_clear (hart_pc h) (Hpc 0%nat h Hlookup)) as Haligned.
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hpmp Hcoherent Haligned)
    as (txns & source & result & tlb & fetched & canonical & Htrace & Hmatch).
  destruct Hmatch as (Hsource & Hbus & Hagree & Hcanonical_run & _ & Hfetched_cache & Hframe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical_run Hactual) as (Hresult & _ & _).
  rewrite Hresult in Hagree, Hcanonical_run. inversion Hagree; subst.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 raw _ tlb ic (sys_ram sys) ltac:(lia)
    Hcoherent Hsource Hbus) as [Hicache _].
  rewrite Hsource_decode in Hsource.
  destruct (scalar_exact_board_sfence_selected_from_fetch 0x80000000 sys h s (input_step_no i)
    raw rs1 rs2 tlb ic txns Hboundary Hwait Hnone Hallowed Hcanonical Hdecode_on_misa
    (conj Hsource (conj Hbus (ex_intro _ fetched (ex_intro _ canonical
      (conj Hcanonical_run (conj Hfetched_cache Hframe)))))) Htrace)
      as (final & trace & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
  set (filtered := sfence_vma_filter (sfence_va_selector h rs1) (sfence_asid_selector h rs2) tlb).
  set (h' := set_sbuf (retire_to (set_icache (set_tlb h filtered) ic)
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - exact (conj Hicache Hexact).
Qed.

End Replay.
