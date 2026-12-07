(** * Recover a served source fault from a paged singleton compressed LOAD *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  HartStateEquiv PmpEquiv PCBridge ClockBridge FenceEquiv
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessOrdinaryTrapHandler
  ScalarAccessMisalignedRam ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaCompressedLoadRamExecutionReflect
  ScalarAccessBoardExactPmaObservedSingletonLoadTranslationTrap
  ScalarAccessBoardExactPmaPagedLoadFragmentErrorReflect
  ScalarAccessBoardExactPmaSplitLoadRangeFaultReflect
  ScalarAccessBoardExactPmaLoadFragmentFaultTrace ScalarAccessBoardExactPmaAlignedLoadFragmentFaultSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_compressed_singleton_load_fault_from_actual
    h s rom ram rs (imm : mword 12) w outcome final trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let len := width_bytes w in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  scalar_compressed_load_split_start h va w = None ->
  translation_active cs eff = true ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true) ->
  sail_run handle
    (Sail.vmem_read (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) false false false)
    (s, mem) (Values.Err outcome) final trace ->
  exists exc target data_tlb data_txns translated exception walk t_fragment,
    scalar_address_exception exc exception /\
    outcome = Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg translated,
      scalar_address_exception_context exception target, sail_pc translated)) (ST.Virtaddr va) /\
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w data_txns
      (LoadFault exc target data_tlb) /\
    bus_txns_step bus data_txns ram ram /\
    Forall scalar_ram_load_store_success data_txns /\
    final = (translated, mem) /\
    R_hart (set_tlb h data_tlb) translated /\
    R_scalar_direct_translation_cache data_tlb translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r s) /\
    scalar_exact_board_load_fragment_route cs priv (hart_tlb h) va len
      data_txns exc target data_tlb walk /\
    sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr va) (width_bytes_Z w)
        (ST.Load ST.Data) ai false false false) (s, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_address_exception_context exception target, sail_pc translated))) final t_fragment.
Proof.
  intros cs priv eff va len mem ai Hgeometry Hactive Hhart Hcache Hpaging Hsatp
    Hstatus Hpmm Hcontrols Hlegal Hroute Hrun.
  pose proof (scalar_compressed_load_singleton_ranges h va w Hgeometry) as Hsingle.
  destruct (scalar_exact_board_singleton_load_virtual_fault_fragment h
    s rom ram rs imm w outcome final trace Hhart Hpaging Hsatp Hstatus Hpmm Hsingle Hrun)
    as (error & t_info & t_addr & t_pre & t_page & t_fragment & Hfragment & Hoff & _).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hlen : (1 <= len <= 8)%nat) by (destruct w; cbv [len width_bytes]; lia).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  destruct (scalar_exact_board_paged_load_fragment_error_reflects_with_body_frame 0x80000000
    h s rom ram va len [] ai error final t_fragment Hsize Hlen Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal eq_refl Hgva Hactive Hroute Hfragment)
    as (data_txns & walk & exc & target & data_tlb & translated & context & t_translate &
      _ & Hload & Hdata & Hfinal & Hrel & Htranslated_cache & Herr & _ & Hcause & Hframe &
      exception & Hkind & Hcontext).
  assert (Hphase : scalar_exact_board_load_fragment_route cs priv (hart_tlb h) va len
      data_txns exc target data_tlb walk).
  { destruct Hcause as [(Htrans & Htlb & _ & Htxns)|
      (pa & Haccess & Htrans & _ & _ & Hphysical)].
    - left. exact (conj Htrans (conj Htlb Htxns)).
    - right. exists pa. exact (conj Haccess (conj Htrans Hphysical)). }
  pose proof Hcontrols as [Htable _ _ _ _].
  pose proof (scalar_exact_board_load_fragment_fault_trace_success s ram cs priv (hart_tlb h)
    va len [] data_txns exc target data_tlb walk Hlen Htable Hphase Hload Hdata) as Hsafe.
  assert (Hsource : load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h)
      va w data_txns (LoadFault exc target data_tlb)).
  { destruct (is_aligned va w) eqn:Halign.
    - exact (scalar_exact_board_aligned_load_fragment_fault_is_scalar s ram cs priv (hart_tlb h)
        va w data_txns exc target data_tlb walk Halign Htable Hphase Hload Hdata).
    - apply (proj2 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
        (hart_tlb h) va w data_txns (LoadFault exc target data_tlb) eq_refl Halign)).
      change (scalar_read_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
        (scalar_virtual_ranges (translation_active cs eff) va w) data_txns (LoadFault exc target data_tlb)).
      change (scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)]) in Hsingle.
      rewrite Hsingle. exact Hload. }
  rewrite Herr, Hcontext in Hoff, Hfragment.
  exists exc, target, data_tlb, data_txns, translated, exception, walk, t_fragment.
  exact (conj Hkind (conj Hoff (conj Hsource (conj Hdata (conj Hsafe
    (conj Hfinal (conj Hrel (conj Htranslated_cache (conj Hframe (conj Hphase Hfragment)))))))))).
Qed.
