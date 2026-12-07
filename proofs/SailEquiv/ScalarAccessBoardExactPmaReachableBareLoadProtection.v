(** * Reach the exact Bare LOAD protection replay from generated vmem_read *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv
  MemComposition ScalarAccessPointerMask ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation PmpEquiv ScalarAccessBoardExactPmaLoadSetupInversion
  Sv39EquivPmpScan ScalarAccessPaging
  ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPma
  ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaFetchTotal IrqEquivUpdateFull
  SailIrqUpdate ScalarAccessUpdateMip
  ScalarAccessBoardExactPmaBareLoadGeneratedPhase
  ScalarAccessBoardExactPmaBareLoadObservedErrorBoundary ScalarAccessBoardClockSchedule
  ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaEncodedLoadTrapInversion
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamRoundInvariant
  ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaBareLoadGeneratedPhaseEndpoint
  ScalarAccessBoardExactPmaBareLoadDenialRound ScalarAccessBoardExactPmaBareLoadErrorReflect.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

(** An actual generated virtual LOAD error is enough to expose the physical
    error phase consumed by the exact source/board trap replay.  The body-state
    profile premises make the setup inversion explicit at the sampled body. *)
Theorem scalar_exact_board_reachable_bare_single_fragment_load_protection
    `{FloatOps} initial_ram disk sectors sys h s step_no w (signed : bool)
    (imm : bv 12) (rs rd : reg_id) tlb ic fetch_bus fetched t_fetch
    actual_final actual_mem actual_trace :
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
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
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
  R_hart (set_tlb h tlb) entry ->
  hart_scalar_paging_profile (set_tlb h tlb) ->
  hart_satp_mode_legal (set_tlb h tlb) ->
  scalar_mstatus_mode_legal (csr_mstatus (hart_csr (set_tlb h tlb))) ->
  scalar_pmm_disabled entry (effective_priv (hart_csr (set_tlb h tlb))
    (hart_priv (set_tlb h tlb)) AccLoad) ->
  scalar_virtual_ranges (translation_active (hart_csr (set_tlb h tlb))
    (effective_priv (hart_csr (set_tlb h tlb)) (hart_priv (set_tlb h tlb)) AccLoad)) va w =
      [(va, width_bytes w)] ->
  sail_macro_step handle step_no false (fun _ => true) s mem false
    actual_final actual_mem actual_trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem false actual_trace
    (HTrap false (exception_code ExcLoadAccessFault) va) ->
  exists data_bus final trace sys_final htrap (reads : list BusTxn),
    Forall scalar_ram_load_store_success data_bus /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) va)
        (fetch_bus ++ data_bus)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace
      (HTrap false (exception_code ExcLoadAccessFault) va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w reads
      (LoadFault ExcLoadAccessFault va tlb) /\
    actual_final = final /\
    actual_mem = mem /\
    actual_trace = trace /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final htrap final /\
    exists reported, reported = ST.Trap (ST.register_lookup sail_priv_reg entry,
      scalar_address_exception_context (ST.E_Load_Access_Fault tt) va, sail_pc entry).
Proof.
  intros irqs mtime rom ram mem cs priv eff va raw entry width ai Hwidth Hinvariant Hwait
    Hnone Hfetchbus Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hmisaligned Hbare Hpma Hepc Hsd
    Hmachine Hvec Hentry_paging Hentry_table Hentry_pmp Hentry_pma Hbody_hart Hbody_paging
    Hbody_satp Hbody_status Hbody_pmm Hranges Hactual Hobserve.
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_encoded_load_trap_has_virtual_error
    sys h s step_no w signed imm rs rd tlb ic fetch_bus fetched t_fetch false
    actual_final actual_mem actual_trace (exception_code ExcLoadAccessFault) va
    Hboundary Hwait Hwidth Hfetch Hpaging Hsatp Hstatus Hpmm Hactual Hobserve)
    as (fault_priv & context & fault_pc & executed & t_virtual & Hvirtual & _).
  destruct (scalar_exact_board_load_error_has_generated_address_phase_exact_endpoint
    0x80000000 (set_tlb h tlb) entry mem w rs (@to_sail_word 12%Z imm)
    (ST.Trap (fault_priv, context, fault_pc)) executed t_virtual
    Hbody_hart Hbody_paging Hbody_satp Hbody_status Hbody_pmm Hranges Hvirtual)
    as (reported & actual_trace' & t_info & t_addr & Hphase & _ & _).
  assert (Hroute : scalar_exact_board_bare_load_denial_route cfg cs eff va w va).
  { left. split; [reflexivity|exact Hpma]. }
  destruct (scalar_exact_board_bare_single_fragment_load_pma_error_reflects
    0x80000000 cs priv tlb entry rom ram va w reported executed actual_trace'
    ltac:(vm_compute; split; [reflexivity|intros Hsize_bad; discriminate])
    Hmisaligned Hentry_paging Hbare Hentry_table Hentry_pmp Hlegal Hpma Hphase)
    as (reads & canonical_trace & Hload & Hphase_final & Hreported & _).
  destruct (scalar_exact_board_bare_load_denial_from_fetch sys h s step_no w signed imm rs rd
    tlb ic va fetch_bus fetched t_fetch Hwidth Hboundary Hwait Hnone Hfetchbus Hfetch
    Hpaging Hsatp Hstatus Hlegal Hpmm Hmisaligned Hbare Hroute Hepc Hsd Hmachine Hvec)
    as (data_bus & final & trace & Hdata_ok & Hsource_macro & Hsail_step & Hsail_observes
      & Hclocked & Hexact).
  set (htrap := apply_trap (set_icache (set_tlb h tlb) ic)
    false (exception_code ExcLoadAccessFault) va).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram)).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hsail_step)
    as (_ & Hend & Hmemory & Htrace).
  subst actual_final actual_mem actual_trace.
  unfold scalar_exact_board_fetch_match in Hfetch.
  destruct Hfetch as (Hfetch_direct & Hfetch_bus & _ & _ & Hfetch_hart & Hcache & _).
  assert (Hic : hart_icache htrap = ic).
  { unfold htrap, apply_trap, take_trap. cbn beta zeta. destruct (negb _ && _)%bool; reflexivity. }
  assert (Hram : sys_ram sys_final = ram) by reflexivity.
  assert (Hinvariant : scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s)
    by (split; [exact Hreach|split; assumption]).
  pose proof (scalar_exact_board_reachable_ram_round_invariant initial_ram disk sectors
    sys h s step_no sys_final htrap final ram fetch_bus data_bus 4 raw (decode32 raw) tlb ic
    (HTrap false (exception_code ExcLoadAccessFault) va) Hinvariant Hfetch_direct Hfetch_bus
    Hsource_macro Hic Hram (fun _ Hcoh => Hcoh) Hclocked Hexact) as Hnext.
  exists data_bus, final, trace, sys_final, htrap, reads.
  split; [exact Hdata_ok|].
  split; [exact Hsource_macro|].
  split; [exact Hsail_step|].
  split; [exact Hsail_observes|].
  split; [exact Hclocked|].
  split; [exact Hexact|].
  split; [exact Hload|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [exact Hnext|].
  exists reported. exact Hreported.
Qed.
