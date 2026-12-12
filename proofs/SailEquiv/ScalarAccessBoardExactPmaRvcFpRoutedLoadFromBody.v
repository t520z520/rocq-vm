(** * Source replay for a compressed floating-point load with served data *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro ClockBridge IrqEquivUpdateFull
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement SeqMacroOutcome
  ScalarAccessFpLoadExecution ScalarAccessBoardExactPmaFpSplitLoadBody ScalarAccessActiveRvc
  ScalarAccessBoardExactPmaObservedFpTranslatedRoutedLoad ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchMatch ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaTranslatedRangePairLoadBody
  ScalarAccessRvcFpEnabledDecode ScalarAccessDirectTranslationCache ScalarPagingProfilePreservation
  SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessPointerMask
  ScalarAccessBoardControls ICacheBoundary ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro
  BoardMmioTrace.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_rvc_fp_routed_load_from_body `{FloatOps}
    sys h s step_no half rs rd (imm : bv 12)
    tlb1 ic1 tlb2 matches fetch_txns fetched t_fetch waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let fmt := Fp64 in
  let w := W8 in
  decode16 half = Some (I_FLoad Fp64 rd rs (sext64 imm)) ->
  fp_enabled cs = true ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) (ST.F_RVC half) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  icache_byte_matches_ram ram (hart_icache h) ->
  scalar_exact_board_translated_range_pair_body sys (set_icache (set_tlb h tlb1) ic1)
    w imm rs tlb2 matches ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  exists bytes data devices,
  matches bytes data devices /\
  let value := scalar_fp_load_bytes_value fmt bytes in
  let txns := fetch_txns ++ data in
  let retired := retire_to (write_freg (set_icache (set_tlb h tlb2) ic1) rd
    value) (bv_add_Z (hart_pc h) 2) in
  let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
    h sys (mkHartMacroObservation HRetired txns) retired sys /\
  board_mmio_trace board txns  = devices /\
  waiting = false /\ final_mem = mem /\
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired /\
  scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
  R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
  scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff fmt w
    Hsource Hfp Hboundary Hwait Hnone Hmatched.
  destruct (scalar_exact_board_fetched_rvc_fp_load_decode sys h s _ _ tlb1 fetched t_fetch
    half rd rs imm Hboundary Hmatched Hfp Hsource) as (HC & compressed & Hdecode & Hexecute).
  rewrite Hsource in Hmatched.
  eapply (scalar_exact_board_observed_translated_routed_fp_load_reflects_at
    sys h s step_no (zext32 half) 2 (ST.F_RVC half) fmt imm rs rd
    tlb1 ic1 tlb2 matches fetch_txns fetched t_fetch waiting final final_mem trace);
    try eassumption.
  intros sampled body t_irq t_exec _ _ Hlanding Hirq Hreenter Hfetch Hexec.
  destruct (sail_scalar_run_hart_active_rvc_redirect board mem sampled fetched step_no half
    compressed (scalar_sail_fp_load fmt imm rs rd) _ body false
    t_irq [] t_fetch t_exec HC Hdecode Hexecute
    Hirq Hreenter Hfetch Hlanding Hexec) as (t_active & Hactive).
  do 2 eexists. exact Hactive.
Qed.
