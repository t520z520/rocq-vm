(** * Matched-fetch round for a misaligned load crossing the lower SIG edge *)
From Stdlib Require Import List ZArith.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro SailPhysicalBus
  SailScalarPhysicalBus MemComposition SeqMacroOutcome BoundaryOutcomeAgreement ClockBridge
  BoardMmioTrace ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessPaging SatpModePreservation ScalarPagingProfilePreservation ScalarMstatusModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan ScalarAccessUpdateMip IrqEquivUpdateFull
  ScalarAccessSourceBoardMacro ScalarAccessBoardControls ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultRound
  ScalarAccessBoardExactPmaTranslatedSigLowerEdgeLoadBody.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_translated_sig_lower_edge_load_fault_from_fetch `{FloatOps}
    sys h s step_no (signed : bool) (imm : bv 12) (rs rd : reg_id) (w : AccessWidth)
    tlb ic tlb_data fetch_bus fetched t_fetch pa walk :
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
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := encode_load w signed imm rs rd in
  let exc := ExcLoadAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h tlb_data) ic in
  let htrap := apply_trap h_data false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  (w = W8 -> signed = true) ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  Forall scalar_ram_load_store_success fetch_bus ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  bv_unsigned pa < 0x0C000000 < bv_unsigned pa + width_bytes_Z w ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) ->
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
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw exc code
    delegated vec h_read h_data htrap sys_final Hsign Hboundary Hwait Hnone Hfetch_ok
    Hfetch Hpaging Hsatp Hstatus Hpmp Hpmm Hedge Hactive Htranslate Hwalk Hepc Hsd Hmachine Hvec.
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  pose proof (scalar_exact_board_translated_sig_lower_edge_load_fault_body
    h_read sys va pa walk tlb_data w Hedge Hactive Htranslate Hsingle Hwalk Hpaging Hsatp Hpmp)
    as Hbody.
  destruct (scalar_exact_board_translated_load_access_fault_from_fetch sys h s step_no
    signed imm rs rd w tlb ic tlb_data fetch_bus fetched t_fetch va _
    Hsign Hboundary Hwait Hnone Hfetch_ok Hfetch Hpaging Hsatp Hstatus
    Hpmp Hpmm Hbody Hepc Hsd Hmachine Hvec)
    as (final & trace & data & devices & [-> ->] & Hresult).
  destruct Hresult as (Hwalk_mmio & Hsource & Hsail & Hobserve & Hclock & Hnext & Hcontrols).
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
  split; [exact Hwalk_mmio |].
  split.
  { change (board_mmio_trace board (fetch_bus ++ walk) = []).
    rewrite (board_mmio_trace_app board fetch_bus walk), Hfetch_mmio.
    exact Hwalk_mmio. }
  split; [exact Hsource |].
  split; [exact Hsail |].
  split; [exact Hobserve |].
  split; [exact Hclock |].
  split; [exact Hnext |].
  split; [exact Hcontrols |].
  intros actual_wait actual_final actual_mem actual_trace Hactual.
  exact (sail_macro_step_deterministic handle step_no false (fun _ => true) s mem
    actual_wait actual_final actual_mem actual_trace false final mem trace Hactual Hsail).
Qed.
