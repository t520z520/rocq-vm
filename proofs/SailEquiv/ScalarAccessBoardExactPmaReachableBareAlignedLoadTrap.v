(** * Close an observed reachable Bare aligned LOAD protection trap *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MemComposition
  ScalarAccessPointerMask ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaEncodedLoadTrapInversion
  ScalarAccessBoardExactPmaAlignedLoadPmpTrap ScalarAccessAlignedSource
  SailRunDeterminism ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaRamOutcomeAdapters ScalarAccessSourceGeometry ScalarAccessBoardExactPmaRamRoundInvariant
  ScalarAccessBoardTraceRegisterFrame ScalarAccessBoardControls ScalarAccessBoardExactPmaTrapControlFromBoundary
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reachable_bare_aligned_load_protection_trap_from_source_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no w (signed : bool) (imm : bv 12) rs rd
    tlb ic fetch_txns waiting final final_mem trace cause trap_address :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let handle := sail_scalar_physical_effects board in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let raw := encode_load w signed imm rs rd in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  (w = W8 -> signed = true) ->
  fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus fetch_txns ram ram ->
  scalar_pmm_disabled s PrivM ->
  is_aligned va w = true ->
  translation_active cs eff = false ->
  (pmp_check (csr_pmp cs) eff va w AccLoad = false \/
   pma_check_access cfg va w AccLoad false false = None) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  exists trapped sys',
    cause = exception_code ExcLoadAccessFault /\ trap_address = va /\ waiting = false /\
    final_mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w []
      (LoadFault ExcLoadAccessFault va tlb) /\
    hart_tlb trapped = tlb /\ hart_icache trapped = ic /\ sys_ram sys' = ram /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) fetch_txns) trapped ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys' trapped final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' trapped final /\
    (Forall (sail_event_preserves_register (ST.R_bitvector_64 ST.mseccfg)) trace ->
     scalar_board_controls_preserved s final).
Proof.
  intros board cfg bus handle rom ram mem raw cs priv eff va Hinvariant Hwait Hwidth
    Hfetch Hfetch_bus Hmachine Haligned Hbare Hdenied Hactual Hobserve.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Hfetch_aligned & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no waiting final
    final_mem trace cause trap_address Hboundary Hwait Hactual Hobserve) as Hnone.
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule sys h s
    fetch_txns raw tlb ic ram Hboundary Hpaging Hsatp Hlegal Hcoherent Hfetch_aligned Hfetch Hfetch_bus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hfetch Hfetch_bus) as Hsafe.
  assert (Htranslate : translate_addr_direct cfg cs tlb priv AccLoad va [] (TransOk va tlb))
    by (apply TransDirect_Bare; exact Hbare).
  assert (Hwalk : bus_txns_step bus [] ram ram) by constructor.
  destruct (scalar_exact_board_aligned_load_protection_trap_from_fetch sys h s step_no w signed imm rs rd
    tlb ic va tlb fetch_txns [] fetched t_fetch Hwidth Hboundary Hwait Hnone Hsafe Hmatch
    Hpaging Hsatp Hstatus Hlegal (Hpmm eff (fun _ => Hmachine)) Haligned Htranslate Hwalk Hdenied
    Hepc Hsd (fun _ => Hstatus_bits) (Hvec (exception_code ExcLoadAccessFault)))
    as (kfinal & ktrace & Hsource & Hrun & Hlabel & Hclock & Hboundary').
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
    as (Hwaiting & Hend & Hmemory & Htrace).
  subst kfinal ktrace waiting.
  assert (Houtcome : HTrap false cause trap_address = HTrap false (exception_code ExcLoadAccessFault) va).
  { exact (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hobserve Hlabel). }
  assert (Hcause : cause = exception_code ExcLoadAccessFault) by congruence.
  assert (Htarget : trap_address = va) by congruence.
  set (trapped := apply_trap (set_icache (set_tlb h tlb) ic)
    false (exception_code ExcLoadAccessFault) va).
  set (sys' := scalar_source_board_tick (scalar_source_board trapped sys ram)).
  assert (Hcache : hart_tlb trapped = tlb /\ hart_icache trapped = ic).
  { unfold trapped, apply_trap, take_trap. cbn beta zeta.
    destruct (negb _ && _)%bool; now split. }
  destruct Hcache as (Htlb & Hic).
  assert (Hram : sys_ram sys' = ram) by reflexivity.
  assert (Hload : load_scalar_using translate_addr_direct cfg cs priv [] tlb va w []
      (LoadFault ExcLoadAccessFault va tlb)).
  { unfold load_scalar_using. rewrite Haligned, Bool.andb_false_r.
    rewrite split_access_chunks_aligned by now apply ScalarAccessAlignedSource.scalar_aligned_remainder.
    apply LoadChunks_Fault. eapply LoadChunk_PmpPmaFault; eassumption. }
  pose proof (scalar_exact_board_reachable_ram_round_invariant initial_ram disk sectors
    sys h s step_no sys' trapped final ram fetch_txns [] 4 raw (decode32 raw) tlb ic
    (HTrap false (exception_code ExcLoadAccessFault) va) Hinvariant Hfetch Hfetch_bus Hsource Hic Hram
    (fun _ Hcoherent => Hcoherent) Hclock Hboundary') as Hnext.
  exists trapped, sys'.
  split; [exact Hcause|]. split; [exact Htarget|]. split; [reflexivity|]. split; [exact Hmemory|].
  split; [exact Hload|]. split; [exact Htlb|]. split; [exact Hic|]. split; [exact Hram|].
  split.
  - rewrite Houtcome. now rewrite app_nil_r in Hsource.
  - split; [exact Hclock|]. split; [exact Hnext|]. intro Hframe.
    exact (scalar_exact_board_ordinary_trap_controls_from_actual_trace 0x80000000
      sys h s step_no sys' final tlb ic false (exception_code ExcLoadAccessFault) va false final_mem trace
      Hboundary Hboundary' Hclock Hactual Hframe).
Qed.
