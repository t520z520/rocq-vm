(** * Recover a served source page fault from a computed split LOAD run *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  HartStateEquiv PmpEquiv PCBridge ClockBridge BoundaryOutcomeAgreement
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaRamRange ScalarAccessVirtualRamReadSplit RamChunks
  ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect
  FenceEquiv ScalarAccessMisalignedRam ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaCompressedLoadRamExecutionReflect
  ScalarAccessBoardExactPmaSplitLoadRangeFaultReflect
  ScalarAccessBoardExactPmaObservedSplitLoadTranslationTrap.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_compressed_split_load_page_fault_from_actual
    h s rom ram (va : vaddr) w ai first error final trace fault_priv reported fault_pc observed_target :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory rom ram in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let lo := Z.to_nat first in
  let hi := Z.to_nat second in
  scalar_compressed_load_split_start h va w = Some first ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  (forall pa data low_end low_trace,
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
      (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok (ST.Physaddr pa, data)) low_end low_trace ->
    0x80000000 <= bv_unsigned pa) ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa first AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa lo = true) ->
  (forall pa_low mid_tlb walk_low reads_low,
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
    scalar_read_ranges translate_addr_direct cfg cs priv [] (hart_tlb h) [(va, lo)]
      (walk_low ++ reads_low) (LoadOk (mem_read_bytes ram pa_low lo) mid_tlb) ->
    bus_txns_step bus (walk_low ++ reads_low) ram ram ->
    forall pa walk tlb',
    translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa second AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa hi = true) ->
  sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Err error) final trace ->
  ST.Trap (fault_priv, reported, fault_pc) = Sail.with_excinst_offset error (ST.Virtaddr va) ->
  sail_exception_outcome reported = HTrap false (exception_code ExcLoadPageFault) observed_target ->
  exists data_tlb data_txns translated,
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w data_txns
      (LoadFault ExcLoadPageFault observed_target data_tlb) /\
    bus_txns_step bus data_txns ram ram /\
    final = (translated, mem) /\
    R_hart (set_tlb h data_tlb) translated /\
    R_scalar_direct_translation_cache data_tlb translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r s).
Proof.
  intros cs priv eff mem width second va_high lo hi Hgeometry Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Hinfo Hgva Hallow_low Hroute_low Hroute_high Hrun Hoff Hobserved.
  destruct (scalar_compressed_load_split_geometry h va w first Hgeometry)
    as (Hpaged & Hbounds & Hsplit).
  destruct (scalar_exact_board_split_load_range_fault_reflects_with_body_frame
    h s rom ram va w ai first error final trace Hbounds Hsplit Hpaged Hhart Hcache Hpaging
    Hsatp Hcontrols Hlegal Hinfo Hgva Hallow_low Hroute_low Hroute_high Hrun)
    as (exc & target & data_tlb & data_txns & translated & context & tpre & tpaging &
      Hfinal & Hrel & Htranslated_cache & Herr & Hraw_label & Hranges & Hbus & _ & Hframe & _).
  pose proof (ScalarAccessBoardExactPmaObservedSplitLoadTranslationTrap.scalar_split_load_fault_reported_label
    va target exc error (ST.register_lookup sail_priv_reg translated) context (sail_pc translated)
    fault_priv reported fault_pc Herr Hraw_label Hoff) as Hlabel.
  rewrite Hobserved in Hlabel. injection Hlabel as Hcode Htarget.
  assert (Hexc : exc = ExcLoadPageFault) by (destruct exc; discriminate || reflexivity).
  subst exc target.
  assert (Hmisaligned : is_aligned va w = false).
  { unfold scalar_compressed_load_split_start in Hgeometry. cbn beta zeta in Hgeometry.
    destruct (is_aligned va w); [discriminate Hgeometry | reflexivity]. }
  destruct (sail_scalar_virtual_ranges_agree va true w) as (low & high & Hcomputed & Hplan).
  change (translation_active cs eff = true) in Hpaged.
  rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  fold width second in Hplan.
  assert (Hhigh : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
  rewrite Hhigh in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hsource_plan :
    scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccLoad)) va w =
      [(va, lo); (va_high, hi)]).
  { change (scalar_virtual_ranges (translation_active cs eff) va w = [(va, lo); (va_high, hi)]).
    rewrite Hpaged. exact Hplan. }
  exists data_tlb, data_txns, translated. split.
  - apply (proj2 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
      va w data_txns (LoadFault ExcLoadPageFault observed_target data_tlb) eq_refl Hmisaligned)).
    now rewrite Hsource_plan.
  - exact (conj Hbus (conj Hfinal (conj Hrel (conj Htranslated_cache Hframe)))).
Qed.
