(** * Derive a reachable Bare misaligned LOAD protection replay from fetch *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessOrdinaryTrapHandler
  ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaReachableBareLoadProtection ScalarAccessBoardExactPmaRamRoundInvariant
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardClockSchedule
  ClockBridge MemComposition
  PCBridge ScalarAccessBoardExactPmaTrapControlFromBoundary ScalarAccessBoardExactPmaDispatchStoreProtection
  IrqEquivUpdateFull
  ScalarAccessSourceGeometry ScalarAccessPaging ScalarAccessBoardTraceRegisterFrame ScalarAccessBoardControls
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardTranslationProfile
  ScalarAccessPointerMask
  HartStateEquiv PrivEquiv_MretSretMacro PmpEquiv ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation ScalarAccessBoardExactPma.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.

(** Given a real fetched instruction and its observed synchronous access fault,
    derive the sampled body profile, entry controls and absent-interrupt fact,
    then reuse the checked misaligned protection closure. *)
Theorem scalar_exact_board_reachable_bare_misaligned_load_protection_from_source_fetch
    `{FloatOps} initial_ram disk sectors sys h s step_no w (signed : bool)
    (imm : bv 12) (rs rd : reg_id) tlb ic fetch_bus fetched t_fetch
    actual_final actual_mem actual_trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  (w = W8 -> signed = true) ->
  scalar_exact_board_fetch_match h
    (sample_retirement_state (sail_mip_before_callback s)) (sys_rom sys) (sys_ram sys)
    fetch_bus (FetchOk 4 (encode_load w signed imm rs rd)
      (decode32 (encode_load w signed imm rs rd)) tlb ic)
    (ST.F_Base (encode_load w signed imm rs rd)) tlb fetched t_fetch ->
  scalar_pmm_disabled s PrivM ->
  is_aligned va w = false ->
  translation_active cs eff = false ->
  pma_check_range cfg va (width_bytes_Z w) AccLoad false false = None ->
  sail_macro_step handle step_no false (fun _ => true) s
    (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false
    actual_final actual_mem actual_trace ->
  sail_macro_observes_hart_outcome handle step_no false s
    (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false actual_trace
    (HTrap false (exception_code ExcLoadAccessFault) va) ->
  exists data_bus final trace sys_final htrap (reads : list BusTxn),
    Forall scalar_ram_load_store_success data_bus /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation (HTrap false (exception_code ExcLoadAccessFault) va)
        (fetch_bus ++ data_bus)) htrap (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true) s
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false final
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) trace /\
    sail_macro_observes_hart_outcome handle step_no false s
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) false trace
      (HTrap false (exception_code ExcLoadAccessFault) va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w reads
      (LoadFault ExcLoadAccessFault va tlb) /\
    actual_final = final /\ actual_mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) /\
    actual_trace = trace /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final htrap final /\
    exists reported, reported = ST.Trap (ST.register_lookup sail_priv_reg
      (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)),
      scalar_address_exception_context (ST.E_Load_Access_Fault tt) va,
      sail_pc (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4))).
Proof.
  intros cs priv eff va Hinvariant Hwait Hwidth Hfetch Hmachine Hmisaligned Hbare Hpma
    Hactual Hobserve.
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Hpc_even & Hepc & Hsd & Hstatus_bits_profile
      & Hvec_profile & Hpmm_profile).
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { exact (Hpmm_profile eff (fun _ => Hmachine)). }
  pose proof Hfetch as Hfetch_original.
  unfold scalar_exact_board_fetch_match in Hfetch_original.
  destruct Hfetch_original as (Hsource_fetch & Hfetch_bus & _ & _ & Hfetched_hart & Hcache & Hfetch_frame).
  pose proof (scalar_exact_board_fetch_trace_success h (sys_ram sys) fetch_bus _ Hsource_fetch Hfetch_bus)
    as Hfetchbus.
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no false
    actual_final actual_mem actual_trace (exception_code ExcLoadAccessFault) va
    Hboundary Hwait Hactual Hobserve) as Hnone.
  set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  assert (Hbody_hart : R_hart (set_tlb h tlb) entry).
  { unfold entry. apply R_hart_put_sail_nextpc. exact Hfetched_hart. }
  pose proof (scalar_board_controls_through_translation s fetched entry Hfetch_frame
    ltac:(reflexivity)) as Hentry_frame.
  assert (Hcontrols : scalar_exact_board_sv39_controls 0x80000000 entry).
  { eapply scalar_exact_board_sv39_controls_frame;
      [|exact (scalar_exact_boundary_controls _ _ _ _ Hboundary)].
    intros r Hin. apply Hentry_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_frame Heffective_pmm)
    as Hbody_pmm.
  assert (Hbody_paging : hart_scalar_paging_profile (set_tlb h tlb))
    by (change (hart_scalar_paging_profile h); exact Hpaging).
  assert (Hbody_satp : hart_satp_mode_legal (set_tlb h tlb))
    by (change (hart_satp_mode_legal h); exact Hsatp).
  assert (Hbody_status : scalar_mstatus_mode_legal
      (csr_mstatus (hart_csr (set_tlb h tlb))))
    by (change (scalar_mstatus_mode_legal (csr_mstatus cs)); exact Hstatus).
  assert (Hentry_paging : scalar_paging_registers cs eff entry).
  { pose proof (scalar_paging_registers_from_hart (set_tlb h tlb) entry eff Hbody_hart
      Hbody_paging Hbody_satp) as Hregs. now change (scalar_paging_registers cs eff entry) in Hregs. }
  assert (Hentry_table : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) entry =
      scalar_exact_board_pma_regions 0x80000000).
  { exact (scalar_exact_board_sv39_pma _ _ Hcontrols). }
  assert (Hentry_pmp : R_pmp cs entry) by (now apply R_hart_pmp with (h := set_tlb h tlb)).
  assert (Hentry_pma : pma_check_range cfg va (width_bytes_Z w) AccLoad false false = None)
    by exact Hpma.
  assert (Hranges : scalar_virtual_ranges (translation_active (hart_csr (set_tlb h tlb))
      (effective_priv (hart_csr (set_tlb h tlb)) (hart_priv (set_tlb h tlb)) AccLoad)) va w =
      [(va, width_bytes w)]).
  { cbn [set_tlb hart_csr hart_priv].
    change (scalar_virtual_ranges (translation_active cs eff) va w =
      [(va, width_bytes w)]).
    rewrite Hbare.
    destruct (sail_scalar_virtual_ranges_agree va false w) as (first & second & _ & Hplan).
    rewrite Hplan. reflexivity. }
  pose proof (scalar_exact_board_reachable_bare_single_fragment_load_protection
    initial_ram disk sectors sys h s step_no w signed imm rs rd tlb ic fetch_bus fetched t_fetch
    actual_final actual_mem actual_trace Hwidth (conj Hreach (conj Hcoherent Hboundary)) Hwait
    Hnone Hfetchbus Hfetch Hpaging Hsatp Hstatus Hlegal Heffective_pmm Hmisaligned Hbare Hpma
    Hepc Hsd (fun _ => Hstatus_bits_profile) (Hvec_profile (exception_code ExcLoadAccessFault))
    Hentry_paging Hentry_table Hentry_pmp Hentry_pma Hbody_hart Hbody_paging Hbody_satp
    Hbody_status Hbody_pmm Hranges Hactual Hobserve) as Hresult.
  exact Hresult.
Qed.
