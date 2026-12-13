(** * Replay a successful native CLINT store from its observed compressed encoding *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode FloatOps Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRunDeterminism SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  ScalarAccessExecuteStore ScalarAccessBoardMsipRoute ClintEquiv_TimerW4Store
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintNativeStoreRoute ScalarAccessBoardExactPmaTimerLoad
  ScalarAccessBoardExactPmaCompressedTimerStoreRound ScalarAccessBoardExactPmaCompressedTimerWordStoreRound
  ScalarAccessBoardExactPmaCompressedMsipStoreRound ScalarAccessBoardExactPmaCompressedMsipWordStoreRound
  ScalarAccessRvcOrdinaryStoreDecode ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredFetchWitness
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessPointerMask
  ScalarAccessBoardExactPmaTimerOutcome ScalarAccessBoardExactPmaDataOutcomeSchedule
  ScalarAccessBoardExactPmaMmioTraceReplay.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_compressed_clint_native_store_route h (half : word16) : Prop :=
  let encoding := rvc_ordinary_store_encoding half in
  let w := rvc_store_width encoding in
  let addr := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding)) in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  rvc_ordinary_store_bits half /\ eff = PrivM /\
  pmp_check (csr_pmp cs) eff addr w AccStore = true /\
  scalar_clint_window addr (width_bytes_Z w) /\
  exists native, sail_clint_register_width 0xC0000 (bv_unsigned addr - 0x02000000) w = Some native.

Definition scalar_exact_board_observed_compressed_clint_native_store_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s mem waiting trace HRetired /\
    forall info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) ->
      ST.instr_info_compressed info = true /\
      forall half, ST.instr_info_instbits info = bv_zero_extend 32 half ->
        scalar_exact_board_compressed_clint_native_store_route h half.

Theorem scalar_exact_board_observed_compressed_clint_native_store_outcome_matcher :
  scalar_exact_board_timer_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_compressed_clint_native_store_input.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hadmit) Hrun.
  destruct (Hadmit sys h waiting final final_mem trace eq_refl Hboundary Hrun) as (Hobserve & Hroute).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Hobserve, Hroute.
  destruct Hboundary as ((Hreach & Hcoherent & Hrelated) & Hpmm).
  destruct (scalar_exact_board_reachable_observed_retirement_fetch_bits
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    (conj Hreach (conj Hcoherent Hrelated)) Hrun Hobserve)
    as (Hwait & info & fetch_txns & tlb & ic & fetched & t_fetch & Htyped & _ & Horigin).
  destruct (Hroute info Htyped) as (Hcompressed & Hpolicy).
  destruct Horigin as [(raw & Hbase & _ & _) | (half & _ & Hbits & Hmatch)]; [congruence|].
  destruct (Hpolicy half Hbits) as (Hform & Hmachine & Hallow & Hwindow & native & Hregister).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace Hrelated Hwait Hrun Hobserve) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hrelated) as (Hpaging & Hsatp & Hstatus & Hlegal & _).
  assert (Heff : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccStore))
    by now rewrite Hmachine.
  set (encoding := rvc_ordinary_store_encoding half) in *.
  set (va := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding))) in *.
  set (value := read_xreg h (rvc_store_data_register encoding)).
  destruct (scalar_clint_native_store_route_from_register va (rvc_store_width encoding) native Hwindow Hregister)
    as [[Hwidth [Haddr | (compare & high & Haddr)]] | [Hwidth [Haddr | (timer & Haddr)]]];
    rewrite Haddr, Hwidth in Hallow.
  - destruct (scalar_exact_board_compressed_msip0_word_store_from_matched_fetch sys h s
      (input_step_no i) half tlb ic fetch_txns fetched t_fetch Hrelated Hwait Hnone Hform Hwidth
      Hmatch Hcoherent Haddr Hmachine Hstatus Hpaging Hsatp Heff Hlegal Hallow)
      as (expected & expected_trace & Hmmio & Hsource & Hrun_expected & _ & Hclock & Hnext & Hcache & Hcontrols).
    pose proof (ScalarExactBoardClintSoftwareWordWrite sys (scalar_store_payload W4 value)) as Heffect.
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hrun_expected)
      as (_ & Hend & Hmemory & _).
    subst expected.
    do 5 eexists. split; [shelve|]. constructor.
    + exact Hsource.
    + exact Heffect.
    + exact Hmmio.
    + reflexivity.
    + now rewrite Hexit.
    + exact Hclock.
    + split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)].
      split; [|exact (conj Hcache Hnext)].
      destruct Hclock as [[Hschedule _ _] _].
      eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - destruct (scalar_exact_board_compressed_w4_timer_store_from_matched_fetch sys h s
      (input_step_no i) half tlb ic fetch_txns fetched t_fetch compare high Hrelated Hwait Hnone Hform Hwidth
      Hmatch Hcoherent Haddr Hmachine Hstatus Hpaging Hsatp Heff Hlegal Hallow)
      as (expected & expected_trace & Hmmio & Hsource & Hrun_expected & _ & Hclock & Hnext & Hcache & Hcontrols).
    pose proof (ScalarExactBoardClintTimerWordWrite sys compare high (scalar_store_payload W4 value)) as Heffect.
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hrun_expected)
      as (_ & Hend & Hmemory & _).
    subst expected.
    do 5 eexists. split; [shelve|]. constructor.
    + exact Hsource.
    + exact Heffect.
    + exact Hmmio.
    + reflexivity.
    + now rewrite Hexit.
    + exact Hclock.
    + split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)].
      split; [|exact (conj Hcache Hnext)].
      destruct Hclock as [[Hschedule _ _] _].
      eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - destruct (scalar_exact_board_compressed_w8_msip0_store_from_matched_fetch sys h s
      (input_step_no i) half tlb ic fetch_txns fetched t_fetch Hrelated Hwait Hnone Hform Hwidth
      Hmatch Hcoherent Haddr Hmachine Hstatus Hpaging Hsatp Heff Hlegal Hallow)
      as (expected & expected_trace & Hmmio & Hsource & Hrun_expected & Hclock & Hnext & Hcache & Hcontrols).
    pose proof (ScalarExactBoardClintSoftwareWrite sys value) as Heffect.
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hrun_expected)
      as (_ & Hend & Hmemory & _).
    subst expected.
    do 5 eexists. split; [shelve|]. constructor.
    + exact Hsource.
    + exact Heffect.
    + exact Hmmio.
    + reflexivity.
    + now rewrite Hexit.
    + exact Hclock.
    + split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)].
      split; [|exact (conj Hcache Hnext)].
      destruct Hclock as [[Hschedule _ _] _].
      eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - destruct (scalar_exact_board_compressed_w8_timer_store_from_matched_fetch timer sys h s
      (input_step_no i) half tlb ic fetch_txns fetched t_fetch Hrelated Hwait Hnone Hform Hwidth
      Hmatch Hcoherent Haddr Hmachine Hstatus Hpaging Hsatp Heff Hlegal Hallow)
      as (expected & expected_trace & Hmmio & Hsource & Hrun_expected & Hclock & Hnext & Hcache & Hcontrols).
    assert (Heffect : scalar_exact_board_timer_effect sys (scalar_source_clint_timer_store_txn timer value)
      (scalar_source_write_clint_timer timer sys value)) by (destruct timer; constructor).
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hrun_expected)
      as (_ & Hend & Hmemory & _).
    subst expected.
    do 5 eexists. split; [shelve|]. constructor.
    + exact Hsource.
    + exact Heffect.
    + exact Hmmio.
    + destruct timer; reflexivity.
    + now rewrite Hexit.
    + exact Hclock.
    + split; [|exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)].
      split; [|exact (conj Hcache Hnext)].
      destruct Hclock as [[Hschedule _ _] _].
      eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  Unshelve.
  all: first [exact Hmemory | destruct timer; exact Hmemory].
Qed.

Theorem scalar_exact_board_observed_compressed_clint_native_store_mmio_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors
    scalar_exact_board_observed_compressed_clint_native_store_input.
Proof.
  apply scalar_exact_board_mmio_trace_matcher_from_data.
  intros i sys h s waiting final final_mem trace Hboundary Hadmit Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_native_store_outcome_matcher
    i sys h s waiting final final_mem trace Hboundary Hadmit Hrun)
    as (sys_data & sys' & h' & observation & txn & Hmem & Hround).
  exists sys', h', observation, (Some txn).
  split; [exact Hmem|]. split; [now destruct Hround|].
  eapply ScalarDataOutcomeTimer; exact Hround.
Qed.

End Replay.
