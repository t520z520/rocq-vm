(** * Full controls for actual reachable Bare misaligned LOAD PMP traps *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailIrqUpdate SeqMacroOutcome BoundaryOutcomeAgreement MemComposition
  ScalarAccessPointerMask ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaEncodedLoadTrapInversion
  ScalarAccessBoardExactPmaAlignedLoadPmpTrap ScalarAccessAlignedSource
  SailRunDeterminism ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaRamOutcomeAdapters ScalarAccessSourceRamTrace ScalarAccessSourceGeometry ScalarAccessBoardExactPmaRamRoundInvariant
  ScalarAccessBoardTraceRegisterFrame ScalarAccessBoardControls ScalarAccessBoardExactPmaTrapControlFromBoundary IrqEquivUpdateFull
  ScalarAccessBoardSourceWalk ScalarAccessPaging ScalarAccessBoardExactPmaTranslationReflect
  HartStateEquiv PmpEquiv PCBridge ClockBridge FenceEquiv PrivEquiv_MretSretMacro
  ScalarAccessBoardTranslationProfile ScalarPagingProfilePreservation
  ScalarAccessBoardExactPmaEncodedLoadTrapControls ScalarAccessBoardExactPmaBareLoadGeneratedPhaseEndpoint
  ScalarAccessBoardExactPmaBareLoadDenial RamChunks ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardTrapExcinstOffset ScalarAccessBoardLrScMisaligned ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule.

Import ListNotations.
Open Scope Z_scope.

(** The canonical Bare PMA denial phase identifies the generated address
    error at the exact VA. The ordinary trap postlude then preserves every
    board control through retirement. *)
Theorem scalar_exact_board_reachable_bare_misaligned_load_pmp_controls_from_source_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no w (signed : bool) (imm : bv 12) rs rd
    tlb ic fetch_bus fetched t_fetch fault final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  (w = W8 -> signed = true) ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 4 (encode_load w signed imm rs rd)
      (decode32 (encode_load w signed imm rs rd)) tlb ic)
    (ST.F_Base (encode_load w signed imm rs rd)) tlb fetched t_fetch ->
  scalar_pmm_disabled s PrivM ->
  is_aligned va w = false ->
  translation_active cs eff = false ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) va (width_bytes w) = true ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad va (width_bytes w) pma_ram_attrs) = Some fault ->
  sail_macro_step handle step_no false (fun _ => true) s mem false final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem false trace
    (HTrap false (exception_code ExcLoadAccessFault) fault) ->
  exists reads prefix_len,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w reads
      (LoadFault ExcLoadAccessFault fault tlb) /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) reads ram ram /\
    Forall scalar_ram_load_store_success reads /\
    flat_map data_read_bytes reads = addressed_bytes va (mem_read_bytes ram va prefix_len) /\
    (prefix_len <= width_bytes w)%nat /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg handle rom ram mem cs priv eff va Hinvariant Hwait Hwidth Hmatch
    Hmachine Hmisaligned Hbare Hrange Hdenied Hactual Hobserve.
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Hpc_even & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { exact (Hpmm eff (fun _ => Hmachine)). }
  destruct (scalar_exact_board_encoded_load_trap_has_virtual_error sys h s step_no w signed imm rs rd
    tlb ic fetch_bus fetched t_fetch false final final_mem trace
    (exception_code ExcLoadAccessFault) fault Hboundary Hwait Hwidth Hmatch Hpaging Hsatp Hstatus
    Heffective_pmm Hactual Hobserve)
    as (fault_priv & context & fault_pc & executed & t_virtual & Hvirtual & Hlabel).
  set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  pose proof Hmatch as (_ & _ & _ & _ & Hfetched & Hcache & Hfetch_frame).
  assert (Hentry : R_hart (set_tlb h tlb) entry)
    by (apply R_hart_put_sail_nextpc; exact Hfetched).
  pose proof (scalar_board_controls_through_translation s fetched entry Hfetch_frame
    ltac:(reflexivity)) as Hentry_frame.
  assert (Hcontrols : scalar_exact_board_sv39_controls 0x80000000 entry).
  { eapply scalar_exact_board_sv39_controls_frame;
      [|exact (scalar_exact_boundary_controls _ _ _ _ Hboundary)].
    intros r Hin. apply Hentry_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_frame Heffective_pmm) as Hpmm_entry.
  assert (Hsingle : scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]).
  { rewrite Hbare.
    destruct (sail_scalar_virtual_ranges_agree va false w) as (first & second & _ & Hplan).
    rewrite Hplan. reflexivity. }
  destruct (scalar_exact_board_load_error_has_generated_address_phase_exact_endpoint
    0x80000000 (set_tlb h tlb) entry mem w rs imm
    (ST.Trap (fault_priv, context, fault_pc)) executed t_virtual
    Hentry Hpaging Hsatp Hstatus Hpmm_entry Hsingle Hvirtual)
    as (error & t_fragment & t_info & t_addr & Hfragment & Hoff & _).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_paging_registers_from_hart (set_tlb h tlb) entry eff Hentry Hpaging Hsatp)
    as Hprofile.
  destruct (scalar_exact_board_bare_single_fragment_load_pmp_denied
    0x80000000 cs priv tlb entry rom ram va fault w Hsize Hmisaligned Hprofile Hbare
    (scalar_exact_board_sv39_pma _ _ Hcontrols)
    (scalar_exact_board_sv39_htif _ _ Hcontrols) (R_hart_pmp _ _ Hentry) Hlegal
    (ltac:(exact Hrange)) Hdenied)
    as (reads & prefix_len & canonical_trace & Hload & Hbus & Hsuccess & Hbytes & Hprefix & Hcanonical).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hfragment Hcanonical)
    as (Herror & Hexecuted & _).
  set (original := scalar_address_exception_context (ST.E_Load_Access_Fault tt) fault).
  assert (Hraw : error = ST.Trap (ST.register_lookup sail_priv_reg entry, original, sail_pc entry)).
  { now injection Herror. }
  change (ST.Trap (fault_priv, context, fault_pc) =
    Sail.with_excinst_offset error (ST.Virtaddr va)) in Hoff.
  rewrite Hraw in Hoff.
  assert (Hpriv : fault_priv = ST.register_lookup sail_priv_reg entry) by now injection Hoff.
  assert (Hpc : fault_pc = sail_pc entry) by now injection Hoff.
  assert (Hoffset : ST.Trap (ST.register_lookup sail_priv_reg entry, context, sail_pc entry) =
    Sail.with_excinst_offset
      (ST.Trap (ST.register_lookup sail_priv_reg entry, original, sail_pc entry))
      (ST.Virtaddr va)).
  { rewrite Hpriv, Hpc in Hoff. exact Hoff. }
  rewrite Hpriv, Hpc, Hexecuted in Hvirtual.
  pose proof (scalar_exact_board_encoded_load_trap_controls_from_body sys h s step_no w signed imm rs rd
    tlb ic fetch_bus fetched t_fetch tlb entry ExcLoadAccessFault (ST.E_Load_Access_Fault tt) fault context
    t_virtual false final final_mem trace Hboundary Hwait Hwidth Hmatch Hpaging Hsatp Hstatus Heffective_pmm
    ScalarAccessLoad Hentry (fun _ _ => eq_refl) Hepc Hsd (fun _ => Hstatus_bits)
    (Hvec (exception_code ExcLoadAccessFault)) Hoffset Hvirtual Hactual Hobserve) as Hcontrols_final.
  exists reads, prefix_len.
  exact (conj Hload (conj Hbus (conj Hsuccess (conj Hbytes (conj Hprefix Hcontrols_final))))).
Qed.
