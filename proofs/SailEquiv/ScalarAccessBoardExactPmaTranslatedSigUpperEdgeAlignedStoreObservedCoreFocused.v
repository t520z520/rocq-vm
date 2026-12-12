(** * Replay an observed aligned store access fault beyond the SIG window *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailMacroOutcome SailRunDeterminism SailPhysicalBus
  SailPostlude SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull
  BoundaryOutcomeAgreement SeqMacroOutcome BoardMmioTrace ICacheBoundary
  ScalarAccessBoardInitialBare ScalarAccessBoardClockSchedule ScalarAccessPointerMask
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaFetchMatch
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardControls MacroSchedule ScalarAccessRawLoadStoreDecodeInversion
  ScalarAccessBoardExactPmaObservedNoncompressedTrapFetchFocused
  ScalarAccessBoardExactPmaTranslatedSigUpperEdgeAlignedStoreMatched.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Lemma upper_store_silent_steps_reachable `{FloatOps} sys sys' :
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' ->
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after) sys sys'.
Proof.
  induction 1 as [before after Hstep | before | before middle after _ IHleft _ IHright].
  - apply rt_step. now exists EvSilent.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

Local Definition scalar_exact_board_reachable_fetch_boundary `{FloatOps}
    initial_ram disk sectors sys h s : Prop :=
  clos_refl_trans SysState
    (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys /\
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) /\
  R_scalar_exact_board_boundary 0x80000000 sys h s.

Theorem scalar_exact_board_observed_sig_upper_edge_aligned_store_core_focused
    `{FloatOps} initial_ram disk sectors sys h s step_no waiting final final_mem trace
    info fault_priv context fault_pc (w : AccessWidth) (rs1 rs2 : reg_id) (imm : bv 12) :
  scalar_exact_board_reachable_fetch_boundary initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s (board_memory sys)
    waiting final final_mem trace ->
  sail_macro_observation handle step_no false (ST.HART_ACTIVE tt)
    s (board_memory sys) waiting trace
    (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) ->
  ST.instr_info_compressed info = false ->
  decode32 (ST.instr_info_instbits info) = Some (I_Store w rs1 rs2 (sext64 imm)) ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  (forall fetch_bus tlb ic fetched t_fetch,
    scalar_exact_board_fetch_match_witness h
      (sample_retirement_state (sail_mip_before_callback s))
      (sys_rom sys) (sys_ram sys) fetch_bus
      (FetchOk 4 (MemComposition.encode_store w imm rs1 rs2)
        (decode32 (MemComposition.encode_store w imm rs1 rs2)) tlb ic)
      (ST.F_Base (MemComposition.encode_store w imm rs1 rs2)) tlb fetched t_fetch ->
    exists tlb_data walk,
      translate_addr_direct cfg (hart_csr h) tlb (hart_priv h) AccStore
        (bv_add (read_xreg h rs1) (sext64 imm)) walk
        (TransOk (Z_to_bv 64 0x0C000020) tlb_data) /\
      bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
        walk (sys_ram sys) (sys_ram sys)) ->
  ScalarPagingProfilePreservation.hart_scalar_paging_profile h ->
  SatpModePreservation.hart_satp_mode_legal h ->
  ScalarMstatusModePreservation.scalar_mstatus_mode_legal (csr_mstatus (hart_csr h)) ->
  Sv39EquivPmpScan.sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccStore) ->
  scalar_pmm_disabled s PrivM ->
  is_aligned (bv_add (read_xreg h rs1) (sext64 imm)) w = true ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccStore) = true ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  (let code := exception_code ExcStoreAccessFault in
   let delegated := (negb (bool_decide (hart_priv h = PrivM)) &&
      bv_bit (csr_medeleg (hart_csr h)) (Z.to_N code))%bool in
   let vec := if delegated then csr_stvec (hart_csr h) else csr_mtvec (hart_csr h) in
   (delegated = false -> bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
      bv_bit (csr_mstatus (hart_csr h)) 38 = false) /\
   (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  exists expected expected_trace fetch_bus ic tlb_data walk,
    sail_macro_step handle step_no false (fun _ => true)
      s (board_memory sys) false expected (board_memory sys) expected_trace /\
    sail_macro_observes_hart_outcome handle step_no false
      s (board_memory sys) false expected_trace
      (HTrap false (exception_code ExcStoreAccessFault)
        (bv_add (read_xreg h rs1) (sext64 imm))) /\
    waiting = false /\ final = expected /\ final_mem = board_memory sys /\ trace = expected_trace /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (bus_route_step board (MasterHart 0)) h sys
      (mkHartMacroObservation
        (HTrap false (exception_code ExcStoreAccessFault)
          (bv_add (read_xreg h rs1) (sext64 imm)))
        (fetch_bus ++ walk))
      (apply_trap (set_icache (set_tlb h tlb_data) ic) false
        (exception_code ExcStoreAccessFault)
        (bv_add (read_xreg h rs1) (sext64 imm))) sys /\
    scalar_board_clocked_macro_execution board step_no sys h s
      (scalar_source_board_tick
        (scalar_source_board
          (apply_trap (set_icache (set_tlb h tlb_data) ic) false
            (exception_code ExcStoreAccessFault)
            (bv_add (read_xreg h rs1) (sext64 imm))) sys (sys_ram sys)))
      (apply_trap (set_icache (set_tlb h tlb_data) ic) false
        (exception_code ExcStoreAccessFault)
        (bv_add (read_xreg h rs1) (sext64 imm))) expected /\
    R_scalar_exact_board_boundary 0x80000000
      (scalar_source_board_tick
        (scalar_source_board
          (apply_trap (set_icache (set_tlb h tlb_data) ic) false
            (exception_code ExcStoreAccessFault)
            (bv_add (read_xreg h rs1) (sext64 imm))) sys (sys_ram sys)))
      (apply_trap (set_icache (set_tlb h tlb_data) ic) false
        (exception_code ExcStoreAccessFault)
        (bv_add (read_xreg h rs1) (sext64 imm))) expected /\
    clos_refl_trans SysState
      (fun before after => exists event, sys_step board before event after)
      (scalar_board_reset_sys 0x80000000 initial_ram disk sectors)
      (scalar_source_board_tick
        (scalar_source_board
          (apply_trap (set_icache (set_tlb h tlb_data) ic) false
            (exception_code ExcStoreAccessFault)
            (bv_add (read_xreg h rs1) (sext64 imm))) sys (sys_ram sys))) /\
    icache_byte_matches_ram
      (sys_ram (scalar_source_board_tick
        (scalar_source_board
          (apply_trap (set_icache (set_tlb h tlb_data) ic) false
            (exception_code ExcStoreAccessFault)
            (bv_add (read_xreg h rs1) (sext64 imm))) sys (sys_ram sys))))
      (hart_icache (apply_trap (set_icache (set_tlb h tlb_data) ic) false
        (exception_code ExcStoreAccessFault)
        (bv_add (read_xreg h rs1) (sext64 imm)))) /\
    scalar_pmm_disabled expected PrivM /\
    board_mmio_trace board walk = [] /\
    board_mmio_trace board (fetch_bus ++ walk) = [].
Proof.
  intros Hreachable Hrun Htyped Hcompressed Hdecode Hnone Hwalks
    Hpaging Hsatp Hstatus Hlegal Hpmm Hpmm_machine Halign Hactive Hepc Hsd Hvector.
  destruct Hreachable as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_decode32_store_exact_immediate _ w rs1 rs2 imm Hdecode) as Hraw.
  pose proof (proj1 Htyped) as Hactive_state.
  set (trap := ST.ExceptionContext_trap context).
  set (cause := uint (Sail.exceptionType_bits_forwards trap)).
  set (address := Sail.tval (Sail.xtval_exception_value trap
    (ST.ExceptionContext_excinfo context))).
  assert (Hobserve : sail_macro_observes_hart_outcome handle step_no false
      s (board_memory sys) waiting trace (HTrap false cause address)).
  { unfold sail_macro_observes_hart_outcome. rewrite Hactive_state.
    eexists. split; [exact Htyped|reflexivity]. }
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive_state.
  assert (Htyped_focused :
      sail_macro_observation handle step_no false
        (ST.register_lookup SailPostlude.sail_hart_state_reg s)
        s (board_memory sys) waiting trace
        (observe_sail_macro_outcome
          (ST.register_lookup SailPostlude.sail_hart_state_reg s) false waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info)))).
  { rewrite Hactive_state. exact Htyped. }
  destruct (scalar_exact_board_reachable_observed_noncompressed_trap_fetch_matches_focused
      initial_ram disk sectors sys h s step_no waiting final final_mem trace cause address
      (ST.Trap (fault_priv, context, fault_pc)) info (MemComposition.encode_store w imm rs1 rs2)
      (conj Hreach (conj Hcoherent Hboundary)) Hrun Hobserve Htyped_focused Hcompressed Hraw)
    as (Hwait & fetch_bus & tlb & ic & fetched & t_fetch & Hmatching & Hfetch_ok).
  destruct (Hwalks fetch_bus tlb ic fetched t_fetch Hmatching)
    as (tlb_data & walk & Htranslate & Hwalk).
  pose proof (scalar_exact_board_translated_sig_upper_edge_aligned_store_fault_from_fetch
      sys h s step_no w imm rs1 rs2 tlb ic tlb_data fetch_bus walk fetched t_fetch
      Hboundary Hwait Hnone Hfetch_ok Hmatching Hpaging Hsatp Hstatus Hlegal Hpmm
      Halign Htranslate Hwalk Hactive Hepc Hsd
      (proj1 Hvector) (proj2 Hvector))
    as (expected & expected_trace & Hlabel & Hcanonical & Hobserved
      & Hclocked & Hfinal_boundary & Hcontrols & Hmmio_walk & Hmmio_all & _).
  destruct (sail_macro_step_deterministic handle step_no false (fun _ => true)
      s (board_memory sys) waiting final final_mem trace false expected
      (board_memory sys) expected_trace Hrun Hcanonical)
    as (Hwaiting & Hendpoint & Hmemory & Htrace).
  set (htrap := apply_trap (set_icache (set_tlb h tlb_data) ic) false
    (exception_code ExcStoreAccessFault)
    (bv_add (read_xreg h rs1) (sext64 imm))).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  pose proof (ScalarAccessBoardBoundaryComposition.scalar_macro_execution_schedule
    _ _ _ _ _ _ _ _
    (scalar_clocked_macro_execution _ _ _ _ _ _ _ _ Hclocked)) as Hsilent_schedule.
  pose proof (upper_store_silent_steps_reachable sys sys_final Hsilent_schedule)
    as Hsilent_reach.
  assert (Hnext_reach : clos_refl_trans SysState
      (fun before after => exists event, sys_step board before event after)
      (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys_final).
  { eapply rt_trans; eassumption. }
  pose proof Hmatching as (Hsource_fetch & Hfetch_bus & _).
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) fetch_bus 4 (MemComposition.encode_store w imm rs1 rs2)
    (decode32 (MemComposition.encode_store w imm rs1 rs2)) tlb ic (sys_ram sys)
    ltac:(lia) Hcoherent Hsource_fetch Hfetch_bus)) as Hcoherent_fetch.
  assert (Htrap_cache : forall hs irq trap_code tval,
      hart_icache (apply_trap hs irq trap_code tval) = hart_icache hs).
  { intros hs irq trap_code tval. unfold apply_trap.
    destruct (take_trap (hart_csr hs) (hart_priv hs) (hart_pc hs)
      irq trap_code tval) as [[trap_mode trap_pc] trap_csr]. reflexivity. }
  assert (Hnext_coherent : icache_byte_matches_ram (sys_ram sys_final) (hart_icache htrap)).
  { unfold sys_final. simpl. unfold htrap. rewrite Htrap_cache. exact Hcoherent_fetch. }
  assert (Hnext_pmm : scalar_pmm_disabled expected PrivM).
  { unfold scalar_pmm_disabled in *.
    rewrite (Hcontrols (ST.R_bitvector_64 ST.mseccfg)
      ltac:(unfold scalar_board_control_registers; simpl; tauto)).
    exact Hpmm_machine. }
  exists expected, expected_trace, fetch_bus, ic, tlb_data, walk.
  split; [exact Hcanonical|]. split; [exact Hobserved|].
  split; [exact Hwaiting|].
  split; [exact Hendpoint|].
  split; [exact Hmemory|].
  split; [exact Htrace|].
  split; [exact Hlabel|].
  split; [exact Hclocked|].
  split; [exact Hfinal_boundary|].
  split; [exact Hnext_reach|]. split; [exact Hnext_coherent|].
  split; [exact Hnext_pmm|]. exact (conj Hmmio_walk Hmmio_all).
Qed.
