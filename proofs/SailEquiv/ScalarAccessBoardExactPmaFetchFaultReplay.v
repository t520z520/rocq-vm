(** * Replay an actual exact-PMA fetch exception through the board clock *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro ClockBridge
  SailPhysicalBus SailScalarPhysicalBus IrqEquivUpdateFull ICacheBoundary
  SeqMacroOutcome BoundaryOutcomeAgreement
  ActualResetRHart ScalarAccessBoardInitialBare ScalarAccessBoardReachableProfile
  BoardCurrentPcAlignment BoardTrapVectorModes BoardMstatusGvaPreservation
  BoardMstatusSdPreservation ScalarMstatusModePreservation
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchFaultClocked
  ScalarAccessBoardFetchReplay ScalarAccessBoardReachableFetch
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule ScalarAccessOrdinaryTrapHandler.

Import ListNotations.
Open Scope Z_scope.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls.

Theorem scalar_exact_board_replay_reachable_fetch_fault_with_controls `{FloatOps}
    initial_ram disk sectors sys h s step_no ctx fetched_state fetch_trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  icache_byte_matches_ram ram (hart_icache h) ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Error ctx) fetched_state fetch_trace ->
  exists txns exc exception fva tlb' final trace,
    let outcome := HTrap false (exception_code exc) fva in
    let htrap := apply_trap (set_tlb h tlb') false (exception_code exc) fva in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    scalar_address_exception exc exception /\
    ctx = scalar_address_exception_context exception fva /\
    fetch_instr_direct cfg h txns (FetchFault exc fva tlb') /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime ram mem handle sampled bus Hreach Hboundary Hwait Hnone Hcoherent Hactual.
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
  unfold scalar_board_reset_sys in Hreach.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys h Hreach Hlookup) as (_ & Hpaging & Hsatp & _ & Hpmp).
  destruct (reachable_board_current_pc_bit0_clear board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys eq_refl Hreach) as [_ Hpc].
  pose proof (scalar_pc_half_alignment_of_bit0_clear (hart_pc h) (Hpc 0%nat h Hlookup)) as Haligned.
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hpmp Hcoherent Haligned)
    as (txns & source & result & tlb' & fetched & canonical & Htrace & Hmatch).
  destruct Hmatch as (Hsource & Hbus & Hshape & Hfetch & Hhart & Hcache & Hframe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hfetch Hactual)
    as (Hresult & _ & _).
  rewrite Hresult in Hfetch, Hshape.
  assert (Hexact : exists exc exception fva,
    source = FetchFault exc fva tlb' /\
    ctx = scalar_address_exception_context exception fva /\
    scalar_address_exception exc exception).
  { inversion Hshape as [| | exc va fetched_tlb exception Hkind]; subst.
    exists exc, exception, va. split; [reflexivity|]. split; [reflexivity|exact Hkind]. }
  destruct Hexact as (exc & exception & fva & -> & Hctx & Hkind).
  rewrite Hctx in Hfetch.
  pose proof (reachable_board_current_pc_legal board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys 0%nat h eq_refl Hreach Hlookup) as Hepc.
  pose proof (reachable_system_mstatus_sd_synced board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hsd.
  destruct (reachable_system_scalar_mstatus_mode_legal board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as [Hmpv _].
  pose proof (reachable_board_hart_gva_clear board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hgva.
  destruct (reachable_system_trap_vector_modes_supported board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys Hreach 0%nat h Hlookup) as [HMvec HSvec].
  destruct (scalar_exact_board_fetch_fault_clocked_from_callback_with_controls 0x80000000
    sys h s step_no txns exc exception fva tlb' Hboundary Hwait Hnone Hkind
    ltac:(intros _ _ _; split; [exact Hsource|]; split; [exact Hbus|];
      exists fetched, canonical; exact (conj Hfetch (conj Hhart (conj Hcache Hframe))))
    Htrace Hepc Hsd ltac:(intros _; exact (conj Hmpv Hgva))
    ltac:(destruct (_ && _); [now apply stvec_mode_supported_values |
      now apply mtvec_mode_supported_values]))
    as (final & trace & Hmain & Hmacro & Houtcome & Hclocked & Hexact_final & Hcontrols).
  exists txns, exc, exception, fva, tlb', final, trace.
  exact (conj Hkind (conj Hctx (conj Hsource
    (conj Hmain (conj Hmacro (conj Houtcome (conj Hclocked (conj Hexact_final Hcontrols)))))))).
Qed.

(** The fixed clock policy also identifies an externally supplied Sail
    macro's endpoint and observation with the paired source trap round. *)
Corollary scalar_exact_board_replay_actual_fetch_fault_macro_with_controls `{FloatOps}
    initial_ram disk sectors sys h s step_no ctx fetched_state fetch_trace
    waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  icache_byte_matches_ram ram (hart_icache h) ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Error ctx) fetched_state fetch_trace ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  waiting = false /\ final_mem = mem /\
  exists txns exc exception fva tlb',
    let outcome := HTrap false (exception_code exc) fva in
    let htrap := apply_trap (set_tlb h tlb') false (exception_code exc) fva in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    scalar_address_exception exc exception /\
    ctx = scalar_address_exception_context exception fva /\
    fetch_instr_direct cfg h txns (FetchFault exc fva tlb') /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime ram mem handle sampled bus Hreach Hboundary Hwait Hnone Hcoherent
    Hfetch Hactual.
  destruct (scalar_exact_board_replay_reachable_fetch_fault_with_controls initial_ram disk sectors
    sys h s step_no ctx fetched_state fetch_trace Hreach Hboundary Hwait Hnone Hcoherent Hfetch)
    as (txns & exc & exception & fva & tlb' & paired_final & paired_trace
      & Hkind & Hctx & Hsource & Hmain & Hmacro & Houtcome & Hclocked & Hexact_final & Hcontrols).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hmacro)
    as (Hwaiting & -> & Hmem & ->).
  split; [exact Hwaiting|]. split; [exact Hmem|].
  exists txns, exc, exception, fva, tlb'.
  exact (conj Hkind (conj Hctx (conj Hsource (conj Hmain
    (conj Houtcome (conj Hclocked (conj Hexact_final Hcontrols))))))).
Qed.

Theorem scalar_exact_board_replay_reachable_fetch_fault `{FloatOps}
    initial_ram disk sectors sys h s step_no ctx fetched_state fetch_trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  icache_byte_matches_ram ram (hart_icache h) ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Error ctx) fetched_state fetch_trace ->
  exists txns exc exception fva tlb' final trace,
    let outcome := HTrap false (exception_code exc) fva in
    let htrap := apply_trap (set_tlb h tlb') false (exception_code exc) fva in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    scalar_address_exception exc exception /\
    ctx = scalar_address_exception_context exception fva /\
    fetch_instr_direct cfg h txns (FetchFault exc fva tlb') /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  intros board cfg irqs mtime ram mem handle sampled bus Hreach Hboundary Hwait Hnone Hcoherent Hactual.
  destruct (scalar_exact_board_replay_reachable_fetch_fault_with_controls initial_ram disk sectors
    sys h s step_no ctx fetched_state fetch_trace Hreach Hboundary Hwait Hnone Hcoherent Hactual)
    as (txns & exc & exception & fva & tlb' & final & trace
      & Hkind & Hctx & Hsource & Hmain & Hmacro & Houtcome & Hclocked & Hexact_final & _).
  exists txns, exc, exception, fva, tlb', final, trace.
  exact (conj Hkind (conj Hctx (conj Hsource
    (conj Hmain (conj Hmacro (conj Houtcome (conj Hclocked Hexact_final))))))).
Qed.

Corollary scalar_exact_board_replay_actual_fetch_fault_macro `{FloatOps}
    initial_ram disk sectors sys h s step_no ctx fetched_state fetch_trace
    waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  icache_byte_matches_ram ram (hart_icache h) ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Error ctx) fetched_state fetch_trace ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  waiting = false /\ final_mem = mem /\
  exists txns exc exception fva tlb',
    let outcome := HTrap false (exception_code exc) fva in
    let htrap := apply_trap (set_tlb h tlb') false (exception_code exc) fva in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    scalar_address_exception exc exception /\
    ctx = scalar_address_exception_context exception fva /\
    fetch_instr_direct cfg h txns (FetchFault exc fva tlb') /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation outcome txns) htrap ram /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace outcome /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  intros board cfg irqs mtime ram mem handle sampled bus Hreach Hboundary Hwait Hnone Hcoherent Hfetch Hactual.
  destruct (scalar_exact_board_replay_actual_fetch_fault_macro_with_controls initial_ram disk sectors
    sys h s step_no ctx fetched_state fetch_trace waiting final final_mem trace
    Hreach Hboundary Hwait Hnone Hcoherent Hfetch Hactual)
    as (Hwaiting & Hmem & txns & exc & exception & fva & tlb'
      & Hkind & Hctx & Hsource & Hmain & Houtcome & Hclocked & Hexact_final & _).
  split; [exact Hwaiting|]. split; [exact Hmem|].
  exists txns, exc, exception, fva, tlb'.
  exact (conj Hkind (conj Hctx (conj Hsource (conj Hmain
    (conj Houtcome (conj Hclocked Hexact_final)))))).
Qed.
