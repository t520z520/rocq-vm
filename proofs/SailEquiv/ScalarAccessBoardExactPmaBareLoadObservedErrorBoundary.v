(** * Join an actual Bare LOAD error phase to its exact boundary trap replay *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome HartStateEquiv PmpEquiv ClockBridge PCBridge
  BoundaryOutcomeAgreement
  Sv39EquivPmpScan MemComposition ScalarAccessPaging ScalarAccessOrdinaryTrapHandler
  ScalarAccessSourceBoardMacro ScalarAccessTrapHandler
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPma
  IrqEquivUpdateFull
  ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaBareLoadDenialRound ScalarAccessBoardExactPmaBareLoadErrorReflect
  ScalarAccessBoardClockSchedule
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessPointerMask.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

(** PMA-denied singleton phase, tied to the exact fetched LOAD body. Q611's
    error reflection supplies the failed source read; the established Bare
    replay supplies the clocked exact-boundary trap transition. *)
Theorem scalar_exact_board_bare_single_fragment_pma_error_observed_boundary `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) (rs rd : reg_id)
    tlb ic fetch_bus fetched t_fetch reported phase_final phase_trace :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := encode_load w signed imm rs rd in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let width := width_bytes_Z w in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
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
  is_aligned va w = false ->
  translation_active cs eff = false ->
  pma_check_range cfg va width AccLoad false false = None ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (let code := exception_code ExcLoadAccessFault in
   let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
   delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (let code := exception_code ExcLoadAccessFault in
   let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
   let vec := if delegated then csr_stvec cs else csr_mtvec cs in
   bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  scalar_paging_registers cs eff entry ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) entry =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs entry ->
  pma_check_range cfg va width AccLoad false false = None ->
  sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
    (entry, mem) (Values.Err reported) phase_final phase_trace ->
  exists data_bus final trace sys_final htrap (reads : list BusTxn),
    Forall scalar_ram_load_store_success data_bus /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) va)
        (fetch_bus ++ data_bus)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace
      (HTrap false (exception_code ExcLoadAccessFault) va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w reads
      (LoadFault ExcLoadAccessFault va tlb) /\
    phase_final = (entry, mem) /\
    reported = ST.Trap (ST.register_lookup sail_priv_reg entry,
      scalar_address_exception_context (ST.E_Load_Access_Fault tt) va, sail_pc entry).
Proof.
  intros irqs mtime rom ram mem cs priv eff va raw entry width ai Hwidth Hboundary Hwait
    Hnone Hfetchbus Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hmisaligned Hbare Hpma Hepc Hsd
    Hmachine Hvec Hentry_paging Hentry_table Hentry_pmp Hentry_pma Hphase.
  assert (Hroute : scalar_exact_board_bare_load_denial_route cfg cs eff va w va).
  { left. split; [reflexivity|exact Hpma]. }
  destruct (scalar_exact_board_bare_single_fragment_load_pma_error_reflects
    0x80000000 cs priv tlb entry rom ram va w reported phase_final phase_trace
    ltac:(lia) Hmisaligned Hentry_paging Hbare Hentry_table Hentry_pmp Hlegal Hpma Hphase)
    as (reads & canonical_trace & Hsource & Hphase_final & Hreported & Hphase_trace).
  destruct (scalar_exact_board_bare_load_denial_from_fetch sys h s step_no w signed imm rs rd
    tlb ic va fetch_bus fetched t_fetch Hwidth Hboundary Hwait Hnone Hfetchbus Hfetch
    Hpaging Hsatp Hstatus Hlegal Hpmm Hmisaligned Hbare Hroute Hepc Hsd Hmachine Hvec)
    as (data_bus & final & trace & Hdata_ok & Hsource_macro & Hsail_step & Hsail_observes
      & Hclocked & Hexact).
  set (htrap := apply_trap (set_icache (set_tlb h tlb) ic)
    false (exception_code ExcLoadAccessFault) va).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  exists data_bus, final, trace, sys_final, htrap, reads.
  exact (conj Hdata_ok
    (conj Hsource_macro
      (conj Hsail_step
        (conj Hsail_observes
          (conj Hclocked
            (conj Hexact (conj Hsource (conj Hphase_final Hreported)))))))).
Qed.
