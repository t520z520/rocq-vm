(** * Matched compressed load trap at the translated SIG lower edge *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaCompressedTranslatedLoadAccessFaultReplay.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchMatch
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessUpdateMip
  SailBoardInputs ClockBridge IrqEquivUpdateFull
  ScalarAccessBoardControls ScalarAccessBoardCachePostlude ScalarAccessBoardClockSchedule
  ScalarAccessPointerMask ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation Sv39EquivPmpScan BoardMmioTrace
  ScalarAccessBoardExactPmaTranslatedSigLowerEdgeLoadBody.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_translated_sig_lower_edge_compressed_load_fault_from_fetch
    `{FloatOps} sys h s step_no (half : word16) (w : AccessWidth) (rs rd : reg_id) (imm : mword 12)
    (instruction : ST.instruction) tlb ic tlb_data fetch_bus fetched t_fetch pa walk :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := bus_route_step board (MasterHart 0) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let redirected := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, false, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := zext32 half in
  let exc := ExcLoadAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h tlb_data) ic in
  let htrap := apply_trap h_data false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  (decode16 half = Some (I_Load w true rd rs (sext64 imm)) /\
   (exists decode_trace,
      sail_run (with_registers reject_effects) (Sail.ext_decode_compressed half)
        fetched instruction fetched decode_trace) /\
   Sail.execute instruction = ST.returnM (ST.ExecuteAs redirected)) ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  Forall scalar_ram_load_store_success fetch_bus ->
  scalar_exact_board_fetch_match_witness h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 2 raw (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  bv_unsigned pa < 0x0C000000 < bv_unsigned pa + width_bytes_Z w ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk
    (TransOk pa tlb_data) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    board_mmio_trace board walk = [] /\
    board_mmio_trace board (fetch_bus ++ walk) = [] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h sys
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) htrap sys /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    scalar_board_controls_preserved s final /\
    forall actual_wait actual_final actual_mem actual_trace,
      sail_macro_step handle step_no false (fun _ => true) s mem
        actual_wait actual_final actual_mem actual_trace ->
      actual_wait = false /\ actual_final = final /\
      actual_mem = mem /\ actual_trace = trace.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff redirected va raw exc code
    delegated vec h_read h_data htrap sys_final Hcompressed Hboundary Hwait Hnone Hfetch_ok Hfetch
    Hpaging Hsatp Hstatus Hpmp Hpmm Hedge Hactive Htranslate Hwalk Hepc Hsd Hmachine Hvec.
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  set (matches := fun data (devices : list BusTxn) => data = walk /\ devices = []).
  pose proof (scalar_exact_board_translated_sig_lower_edge_load_fault_body
    h_read sys va pa walk tlb_data w Hedge Hactive Htranslate Hsingle Hwalk Hpaging Hsatp Hpmp)
    as Hbody.
  destruct (scalar_exact_board_compressed_translated_load_access_fault_from_fetch
    sys h s step_no half w rs rd imm instruction tlb ic tlb_data fetch_bus fetched t_fetch va matches
    Hcompressed Hboundary Hwait Hnone Hfetch_ok Hfetch Hpaging Hsatp Hstatus Hpmp Hpmm
    Hbody Hepc Hsd Hmachine Hvec)
    as (final & trace & data_trace & devices & [Hdata Hdevices] & Hprojection &
      Hsource & Hsail & Hobserve & Hclock & Hnext & Hcontrols).
  subst data_trace devices.
  pose proof Hfetch as (_ & Hfetch_bus & _).
  pose proof (scalar_successful_ram_transactions_routable board fetch_bus ram ram
    Hfetch_ok Hfetch_bus) as Hroutable.
  assert (Hfetch_range :
    Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_bus).
  { eapply Forall_impl; [|exact Hroutable]. intros txn Htxn. exact (proj1 Htxn). }
  pose proof (sail_board_ram_traffic_projects_empty 0x80000000 fetch_bus Hfetch_range)
    as Hfetch_mmio.
  change (board_mmio_trace board fetch_bus = []) in Hfetch_mmio.
  exists final, trace.
  split; [exact Hprojection|].
  split.
  { change (board_mmio_trace board (fetch_bus ++ walk) = []).
    rewrite (board_mmio_trace_app board fetch_bus walk), Hfetch_mmio.
    exact Hprojection. }
  split; [exact Hsource|].
  split; [exact Hsail|].
  split; [exact Hobserve|].
  split; [exact Hclock|].
  split; [exact Hnext|].
  split; [exact Hcontrols|].
  intros actual_wait actual_final actual_mem actual_trace Hactual.
  exact (sail_macro_step_deterministic handle step_no false (fun _ => true) s mem
    actual_wait actual_final actual_mem actual_trace false final mem trace Hactual Hsail).
Qed.
