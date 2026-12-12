(** * Replay an observed lower-SIG compressed store access fault *)
From RocqVMProofs.SailEquiv Require Import JumpAlignment.
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SailRunDeterminism.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaReachableDataProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRetiredNoInterrupt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchCoherence.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardBoundaryComposition.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslatedSigLowerEdgeCompressedStoreMatched.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaObservedCompressedTrapFetchFocused.
From RocqVMProofs.SailEquiv Require Import ScalarAccessRvcOrdinaryStoreDecodedReplay.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).

Local Definition lower_sig_fetch_invariant `{FloatOps}
    initial_ram disk sectors sys h s : Prop :=
  clos_refl_trans SysState
    (fun before after => exists event,
      sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys /\
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) /\
  R_scalar_exact_board_boundary 0x80000000 sys h s.

Local Definition lower_sig_machine_boundary `{FloatOps}
    initial_ram disk sectors sys h s : Prop :=
  lower_sig_fetch_invariant initial_ram disk sectors sys h s /\
  scalar_pmm_disabled s PrivM.

Local Lemma lower_sig_silent_steps_reachable `{FloatOps} sys sys' :
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' ->
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after) sys sys'.
Proof.
  induction 1 as [before after Hstep | before | before middle after _ IHleft _ IHright].
  - apply rt_step. now exists EvSilent.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

Definition scalar_exact_board_observed_compressed_translated_sig_lower_edge_store_pma_fault_core_decode_focused_input
    `{FloatOps} initial_ram disk sectors i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    lower_sig_machine_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fault_priv context fault_pc,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      ST.instr_info_compressed info = true /\
      forall half, ST.instr_info_instbits info = bv_zero_extend 32 half ->
      exists w rs1 rs2 delta,
        decode16 half = Some (I_Store w rs1 rs2 delta) /\
        let cs := hart_csr h in
        let eff := effective_priv cs (hart_priv h) AccStore in
        let va := bv_add (read_xreg h rs1) delta in
        translation_active cs eff = true /\
        forall fetch_txns tlb ic fetched t_fetch,
          ScalarAccessBoardExactPmaFetchMatch.scalar_exact_board_fetch_match_witness h
            (sample_retirement_state (sail_mip_before_callback s))
            (sys_rom sys) (sys_ram sys) fetch_txns
            (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
            (ST.F_RVC half) tlb fetched t_fetch ->
          exists pa tlb_data walk,
            translate_addr_direct cfg cs tlb (hart_priv h) AccStore va walk
              (TransOk pa tlb_data) /\
            bv_unsigned pa < 0x0C000000 < bv_unsigned pa + width_bytes_Z w /\
            bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk
              (sys_ram sys) (sys_ram sys).

Theorem scalar_exact_board_observed_compressed_translated_sig_lower_edge_store_pma_fault_core_decode_focused
    `{FloatOps} initial_ram disk sectors i s mem :
  scalar_exact_board_observed_compressed_translated_sig_lower_edge_store_pma_fault_core_decode_focused_input
    initial_ram disk sectors i s mem ->
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    lower_sig_machine_boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists sys' h' obs fetch_txns walk va tlb_data ic,
      sys' = scalar_source_board_tick
        (scalar_source_board (apply_trap
          (set_icache (set_tlb h tlb_data) ic) false
          (exception_code ExcStoreAccessFault) va) sys (sys_ram sys)) /\
      h' = apply_trap (set_icache (set_tlb h tlb_data) ic) false
          (exception_code ExcStoreAccessFault) va /\
      final_mem = board_memory sys' /\
      clos_refl_trans SysState
        (fun before after => exists event, sys_step board before event after)
        (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys' /\
      icache_byte_matches_ram (sys_ram sys') (hart_icache h') /\
      R_scalar_exact_board_boundary 0x80000000 sys' h' final /\
      scalar_pmm_disabled final PrivM /\
      hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) bus h sys obs h' sys /\
      board_mmio_trace board (fetch_txns ++ walk) = [] /\
      obs = mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) va)
        (fetch_txns ++ walk) /\
      sail_macro_step handle (input_step_no i) false (fun _ => true)
        s mem false final mem trace /\
      sail_macro_observes_hart_outcome handle (input_step_no i) false s mem false trace
        (HTrap false (exception_code ExcStoreAccessFault) va) /\
      scalar_board_clocked_macro_execution board (input_step_no i) sys h s
        sys' h' final.
Proof.
  intros Hinput sys h waiting final final_mem trace Hmem Hboundary Hrun.
  destruct Hinput as (Hexit & Htick & Hadmit).
  destruct Hboundary as [[Hreach [Hcoherent Hexact]] Hpmm_machine].
  destruct (Hadmit sys h waiting final final_mem trace Hmem
    (conj (conj Hreach (conj Hcoherent Hexact)) Hpmm_machine) Hrun)
    as (info & fault_priv & context & fault_pc & Htyped & Hcompressed & Hroute_admit).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  subst mem.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
  set (trap := ST.ExceptionContext_trap context).
  set (cause := uint (Sail.exceptionType_bits_forwards trap)).
  set (address := Sail.tval (Sail.xtval_exception_value trap (ST.ExceptionContext_excinfo context))).
  assert (Hobserve : sail_macro_observes_hart_outcome handle (input_step_no i) false
    s (board_memory sys) waiting trace (HTrap false cause address)).
  { unfold sail_macro_observes_hart_outcome; rewrite Hactive.
    eexists. split; [exact Htyped|reflexivity]. }
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches_focused
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace cause address
    (ST.Trap (fault_priv, context, fault_pc)) info
    (conj Hreach (conj Hcoherent Hexact)) Hrun Hobserve
    ltac:(now rewrite Hactive) Hcompressed)
    as (Hwait & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatching & _).
  destruct (Hroute_admit half Hbits)
    as (w & rs1 & rs2 & delta & Hdecode & Hactive_page & Hroute_fetch).
  destruct (Hroute_fetch fetch_txns tlb ic fetched t_fetch Hmatching)
    as (pa & tlb_data & walk & Hsrc & Hedge & Hwalk).
  pose proof Hmatching as (_ & _ & _ & _ & _ & _ & Hframe).
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hexact) as Hmisa_s.
  assert (HC_fetched : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C
      (ST.register_lookup SailPostlude.sail_misa_reg fetched) = Z_to_bv 1 1).
    rewrite (Hframe SailPostlude.sail_misa_reg ltac:(discriminate)).
    change (Sail._get_Misa_C (ST.register_lookup IrqEquivTimerProfile.sail_r_misa
      (sample_retirement_state (sail_mip_before_callback s))) = Z_to_bv 1 1).
    rewrite ScalarAccessBoardMisaProfile.scalar_board_misa_at_retirement_sample, Hmisa_s. apply bv_eq. reflexivity. }
  destruct (rvc_ordinary_store_replay_from_source_decode reject_effects fetched half
      w rs1 rs2 delta Hdecode HC_fetched)
    as (imm & instruction & decode_trace & Hdelta & Hdecode_run & Hredirect).
  rewrite Hdelta in Hdecode, Hsrc.
  assert (Hcompressed_witness :
    decode16 half = Some (I_Store w rs1 rs2 (sext64 imm)) /\
    (exists decode_trace,
      sail_run (with_registers reject_effects) (Sail.ext_decode_compressed half)
        fetched instruction fetched decode_trace) /\
    Sail.execute instruction = ST.returnM (ST.ExecuteAs
      (ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w)))).
  { exact (conj Hdecode (conj (ex_intro _ decode_trace Hdecode_run) Hredirect)). }
  pose proof Hmatching as (Hsource_fetch & Hfetch_bus & _ & _ & _ & _ & _).
  pose proof (scalar_exact_board_fetch_trace_success h (sys_ram sys) fetch_txns _ Hsource_fetch Hfetch_bus)
    as Hfetch_ok.
  set (cs := hart_csr h).
  set (eff := effective_priv cs (hart_priv h) AccStore).
  set (va := bv_add (read_xreg h rs1) (sext64 imm)).
  set (code := exception_code ExcStoreAccessFault).
  set (htrap := apply_trap (set_icache (set_tlb h tlb_data) ic) false code va).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hexact)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s (input_step_no i) waiting
    final final_mem trace cause address Hexact Hwait Hrun Hobserve) as Hnone.
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intros _. exact Hpmm_machine. }
  destruct (scalar_exact_board_translated_sig_lower_edge_compressed_store_fault_from_fetch
    sys h s (input_step_no i) half w rs1 rs2 imm instruction tlb ic tlb_data fetch_txns
    walk fetched t_fetch pa Hexact Hwait Hnone Hfetch_ok Hcompressed_witness Hmatching
    Hpaging Hsatp Hstatus Hlegal Heffective_pmm Hedge Hsrc Hwalk Hactive_page Hepc Hsd
    (fun _ => Hstatus_bits) (Hvec code))
    as (expected & expected_trace & Hsource & Hcanonical & Hobserved & Hclock & Hnext &
      Hcontrols & Hwalk_mmio & Hfetch_walk_mmio & Hdet).
  destruct (Hdet waiting final final_mem trace Hrun)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  subst waiting final_mem expected expected_trace.
  (* Derive reachability and coherence directly from the clocked source schedule
     and the exact matched fetch; the matched round supplies exactness. *)
  pose proof (scalar_macro_execution_schedule _ _ _ _ _ _ _ _
    (scalar_clocked_macro_execution _ _ _ _ _ _ _ _ Hclock)) as Hsilent_schedule.
  pose proof (lower_sig_silent_steps_reachable sys sys_final Hsilent_schedule) as Hsilent_reach.
  assert (Hnext_reach : clos_refl_trans SysState
      (fun before after => exists event, sys_step board before event after)
      (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys_final).
  { eapply rt_trans; eassumption. }
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) fetch_txns 2 (zext32 half) (decode16 half) tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent
    Hsource_fetch Hfetch_bus)) as Hcoherent_fetch.
  assert (Htrap_cache : forall hs irq trap_code tval,
      hart_icache (apply_trap hs irq trap_code tval) = hart_icache hs).
  { intros hs irq trap_code tval. unfold apply_trap.
    destruct (take_trap (hart_csr hs) (hart_priv hs) (hart_pc hs)
      irq trap_code tval) as [[trap_mode trap_pc] trap_csr]. reflexivity. }
  assert (Hnext_coherent : icache_byte_matches_ram (sys_ram sys_final) (hart_icache htrap)).
  { unfold sys_final. simpl. unfold htrap. rewrite Htrap_cache. exact Hcoherent_fetch. }
  assert (Hnext_pmm : scalar_pmm_disabled final PrivM).
  { unfold scalar_pmm_disabled in *.
    rewrite (Hcontrols (ST.R_bitvector_64 ST.mseccfg)
      ltac:(unfold scalar_board_control_registers; simpl; tauto)).
    exact Hpmm_machine. }
  exists sys_final, htrap, (mkHartMacroObservation (HTrap false code va) (fetch_txns ++ walk)),
    fetch_txns, walk, va, tlb_data, ic.
  unfold sys_final, htrap, code, va in *.
  split; [reflexivity|].
  split; [reflexivity|].
  split.
  { unfold board_memory, scalar_source_board_tick,
      scalar_source_board. simpl. reflexivity. }
  split; [exact Hnext_reach|].
  split; [exact Hnext_coherent|].
  split; [exact Hnext|].
  split; [exact Hnext_pmm|].
  split; [exact Hsource|].
  split; [exact Hfetch_walk_mmio|].
  split; [reflexivity|].
  split; [exact Hcanonical|].
  split; [exact Hobserved|].
  exact Hclock.
Qed.
