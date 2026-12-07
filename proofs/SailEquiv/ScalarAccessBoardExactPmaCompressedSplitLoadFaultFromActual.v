(** * Recover a served source fault from a computed split LOAD run *)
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
  ScalarAccessBoardExactPmaObservedSplitLoadTranslationTrap
  ScalarAccessBoardExactPmaSuccessfulLoadFragmentRoute ScalarAccessOrdinaryTrapHandler
  ScalarAccessSourceRamTrace ScalarAccessReadRangeSuccessTrace
  ScalarAccessBoardExactPmaLoadFragmentFaultTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_compressed_split_load_fault_from_actual
    h s rom ram (va : vaddr) w ai first error final trace fault_priv reported fault_pc :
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
  exists exc target data_tlb data_txns translated exception,
    sail_exception_outcome reported = HTrap false (exception_code exc) target /\
    scalar_address_exception exc exception /\
    ST.Trap (fault_priv, reported, fault_pc) = Sail.with_excinst_offset
      (ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_address_exception_context exception target, sail_pc translated)) (ST.Virtaddr va) /\
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w data_txns
      (LoadFault exc target data_tlb) /\
    bus_txns_step bus data_txns ram ram /\
    Forall scalar_ram_load_store_success data_txns /\
    final = (translated, mem) /\
    R_hart (set_tlb h data_tlb) translated /\
    R_scalar_direct_translation_cache data_tlb translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r s) /\
    ((exists low_trace walk,
      scalar_exact_board_load_fragment_route cs priv (hart_tlb h) va lo data_txns exc target data_tlb walk /\
      sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
        (ST.Load ST.Data) ai false false false) (s, mem) (Values.Err error) final low_trace) \/
     (exists pa_low (value : mword (8 * first)) mid_regs mid_tlb low_trace high_trace
        walk_low reads_low walk_high data_high,
      translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
      data_txns = (walk_low ++ reads_low) ++ data_high /\
      scalar_exact_board_load_fragment_route cs priv mid_tlb va_high hi data_high exc target data_tlb walk_high /\
      sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
        (ST.Load ST.Data) ai false false false)
        (s, mem) (Values.Ok (ST.Physaddr pa_low, value)) (mid_regs, mem) low_trace /\
      sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va_high) second
        (ST.Load ST.Data) ai false false false) (mid_regs, mem) (Values.Err error) final high_trace)).
Proof.
  intros cs priv eff mem width second va_high lo hi Hgeometry Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Hinfo Hgva Hroute_low Hroute_high Hrun Hoff.
  destruct (scalar_compressed_load_split_geometry h va w first Hgeometry)
    as (Hpaged & Hbounds & Hsplit).
  change (translation_active cs eff = true) in Hpaged.
  change (0 < first < width) in Hbounds.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hlo_nat : Z.of_nat lo = first) by (unfold lo; apply Z2Nat.id; lia).
  assert (Hhi_nat : Z.of_nat hi = second) by (unfold hi; apply Z2Nat.id; unfold second; lia).
  assert (Hlo : (1 <= lo <= 8)%nat) by (split; apply Nat2Z.inj_le; rewrite Hlo_nat; lia).
  assert (Hhi : (1 <= hi <= 8)%nat)
    by (split; apply Nat2Z.inj_le; rewrite Hhi_nat; unfold second; lia).
  assert (Hallow_low : forall pa low low_end low_trace,
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
      (ST.Load ST.Data) ai false false false) (s, mem)
      (Values.Ok (ST.Physaddr pa, low)) low_end low_trace -> 0x80000000 <= bv_unsigned pa).
  { intros pa low low_end low_trace Hlow.
    exact (proj1 (scalar_exact_board_successful_load_fragment_ram_base_from_pma_route
      0x80000000 h s rom ram va pa first ai low low_end low_trace ltac:(lia) ltac:(lia)
      Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo (Hroute_low pa) Hlow)). }
  destruct (scalar_exact_board_split_load_range_fault_reflects_with_body_frame
    h s rom ram va w ai first error final trace Hbounds Hsplit Hpaged Hhart Hcache Hpaging
    Hsatp Hcontrols Hlegal Hinfo Hgva Hallow_low Hroute_low Hroute_high Hrun)
    as (exc & target & data_tlb & data_txns & translated & context & tpre & tpaging &
      Hfinal & Hrel & Htranslated_cache & Herr & Hraw_label & Hranges & Hbus &
      Hphase & Hframe & exception & Hkind & Hcontext).
  pose proof (ScalarAccessBoardExactPmaObservedSplitLoadTranslationTrap.scalar_split_load_fault_reported_label
    va target exc error (ST.register_lookup sail_priv_reg translated) context (sail_pc translated)
    fault_priv reported fault_pc Herr Hraw_label Hoff) as Hlabel.
  assert (Hoffset : ST.Trap (fault_priv, reported, fault_pc) = Sail.with_excinst_offset
    (ST.Trap (ST.register_lookup sail_priv_reg translated,
      scalar_address_exception_context exception target, sail_pc translated)) (ST.Virtaddr va)).
  { now rewrite <- Hcontext, <- Herr. }
  assert (Hmisaligned : is_aligned va w = false).
  { unfold scalar_compressed_load_split_start in Hgeometry. cbn beta zeta in Hgeometry.
    destruct (is_aligned va w); [discriminate Hgeometry | reflexivity]. }
  destruct (sail_scalar_virtual_ranges_agree va true w) as (low & high & Hcomputed & Hplan).
  rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  fold width second in Hplan.
  assert (Hhigh : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
  rewrite Hhigh in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hsource_plan :
    scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccLoad)) va w =
      [(va, lo); (va_high, hi)]).
  { change (scalar_virtual_ranges (translation_active cs eff) va w = [(va, lo); (va_high, hi)]).
    rewrite Hpaged. exact Hplan. }
  assert (Hload : load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w
      data_txns (LoadFault exc target data_tlb)).
  { apply (proj2 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
      va w data_txns (LoadFault exc target data_tlb) eq_refl Hmisaligned)).
    now rewrite Hsource_plan. }
  pose proof Hcontrols as [Htable _ _ _ _].
  exists exc, target, data_tlb, data_txns, translated, exception.
  refine (conj Hlabel (conj Hkind (conj Hoffset (conj Hload (conj Hbus
    (conj _ (conj Hfinal (conj Hrel (conj Htranslated_cache (conj Hframe _)))))))))).
  - destruct Hphase as [(tlow & walk & Hkind_low & _ & _) |
      (pa_low & value & mid_regs & mid_tlb & walk_low & reads_low & walk_high & data_high & tlow & thigh &
        Hlow & _ & Hhigh_bus & Hkind_high & _ & Htxns & _ & _ & Hsource_low & Hsource_high)].
    + exact (scalar_exact_board_load_fragment_fault_trace_success s ram cs priv (hart_tlb h)
        va lo [(va_high, hi)] data_txns exc target data_tlb walk Hlo Htable Hkind_low Hranges Hbus).
    + rewrite Htxns. apply Forall_app. split.
      * exact (scalar_direct_read_ranges_success_trace cfg cs priv [] (hart_tlb h) [(va, lo)]
          (walk_low ++ reads_low) (mem_read_bytes ram pa_low lo) mid_tlb Hsource_low).
      * exact (scalar_exact_board_load_fragment_fault_trace_success s ram cs priv mid_tlb
          va_high hi [] data_high exc target data_tlb walk_high Hhi Htable
          Hkind_high Hsource_high Hhigh_bus).
  - destruct Hphase as [(tlow & walk & Hkind_low & _ & Hactual_low) |
      (pa_low & value & mid_regs & mid_tlb & walk_low & reads_low & walk_high & data_high & tlow & thigh &
        Hlow & _ & _ & Hkind_high & _ & Htxns & Hactual_low & Hactual_high & _)].
    + left. exists tlow, walk. exact (conj Hkind_low Hactual_low).
    + right. exists pa_low, value, mid_regs, mid_tlb, tlow, thigh, walk_low, reads_low, walk_high, data_high.
      exact (conj Hlow (conj Htxns (conj Hkind_high (conj Hactual_low Hactual_high)))).
Qed.
