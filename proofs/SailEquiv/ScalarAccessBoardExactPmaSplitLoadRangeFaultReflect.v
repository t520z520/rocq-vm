(** * Reflect an actual split LOAD into its complete served source range fault *)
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
  ScalarAccessBoardExactPmaPagedLoadFragmentErrorReflect ScalarAccessOrdinaryTrapHandler FenceEquiv.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_load_fragment_route cs priv tlb va len txns exc target data_tlb walk : Prop :=
  (translate_addr_direct cfg cs tlb priv AccLoad va walk (TransFault exc) /\
    data_tlb = tlb /\ txns = walk) \/
  (exists pa,
    exc = ExcLoadAccessFault /\
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa data_tlb) /\
    ((pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None /\ target = va /\ txns = walk) \/
     exists fault reads,
       scalar_first_denied (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa len pma_ram_attrs) = Some fault /\
       target = scalar_fault_address va pa fault /\ txns = walk ++ reads /\
       sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true)).

Theorem scalar_exact_board_split_load_range_fault_reflects_with_body_frame
    h s rom ram (va : vaddr) w ai first error final trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory rom ram in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let lo := Z.to_nat first in
  let hi := Z.to_nat second in
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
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
  exists exc target data_tlb data_txns translated context tpre tpaging,
    final = (translated, mem) /\
    R_hart (set_tlb h data_tlb) translated /\
    R_scalar_direct_translation_cache data_tlb translated /\
    error = ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated) /\
    sail_exception_outcome context = HTrap false (exception_code exc) target /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] (hart_tlb h) [(va, lo); (va_high, hi)]
      data_txns (LoadFault exc target data_tlb) /\
    bus_txns_step bus data_txns ram ram /\
    ((exists tlow walk,
      scalar_exact_board_load_fragment_route cs priv (hart_tlb h) va lo data_txns exc target data_tlb walk /\
      trace = tpre ++ tpaging ++ tlow /\
      sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
        (ST.Load ST.Data) ai false false false) (s, mem) (Values.Err error) final tlow) \/
     (exists pa_low (low : mword (8 * first)) mid_regs mid_tlb walk_low reads_low walk_high reads_high tlow thigh,
      translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
      bus_txns_step bus (walk_low ++ reads_low) ram ram /\
      bus_txns_step bus reads_high ram ram /\
      scalar_exact_board_load_fragment_route cs priv mid_tlb va_high hi reads_high exc target data_tlb walk_high /\
      trace = tpre ++ tpaging ++ tlow ++ thigh /\
      data_txns = (walk_low ++ reads_low) ++ reads_high /\
      sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
        (ST.Load ST.Data) ai false false false)
        (s, mem) (Values.Ok (ST.Physaddr pa_low, low)) (mid_regs, mem) tlow /\
      sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va_high) second
        (ST.Load ST.Data) ai false false false)
        (mid_regs, mem) (Values.Err error) final thigh /\
      scalar_read_ranges translate_addr_direct cfg cs priv [] (hart_tlb h) [(va, lo)]
        (walk_low ++ reads_low) (LoadOk (mem_read_bytes ram pa_low lo) mid_tlb) /\
      scalar_read_ranges translate_addr_direct cfg cs priv [] mid_tlb [(va_high, hi)]
        reads_high (LoadFault exc target data_tlb))) /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r s) /\
    (exists exception, scalar_address_exception exc exception /\
      context = scalar_address_exception_context exception target).
Proof.
  intros cs priv eff mem width second va_high lo hi Hbounds Hsplit Hactive Hhart Hcache Hpaging
    Hsatp Hcontrols Hlegal Hinfo Hgva Hallow_low Hroute_low Hroute_high Hrun.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hlo_nat : Z.of_nat lo = first) by (unfold lo; apply Z2Nat.id; lia).
  assert (Hhi_nat : Z.of_nat hi = second) by (unfold hi; apply Z2Nat.id; unfold second; lia).
  assert (Hlo : (1 <= lo <= 8)%nat) by (split; apply Nat2Z.inj_le; rewrite Hlo_nat; lia).
  assert (Hhi : (1 <= hi <= 8)%nat) by (split; apply Nat2Z.inj_le; rewrite Hhi_nat; unfold second; lia).
  destruct (scalar_exact_board_split_load_read_addr_fault_reflects h s rom ram va w ai
    first error final trace Hbounds Hsplit Hactive Hhart Hcache Hpaging Hsatp Hcontrols Hlegal
    Hinfo Hallow_low Hrun) as (tpre & tpaging & _ & _ &
    [(tlow & Htrace & Hlow & _) |
     (pa_low & low & mid_regs & mid_tlb & walk_low & reads_low & tlow & thigh & Htrace & Hlow & Hhigh
       & Htrans_low & Hsource_low & Hbus_low & Hmid_rel & Hmid_cache & Hframe & _)]).
  - pose proof Hlow as Hlow_nat. rewrite <- Hlo_nat in Hlow_nat.
    destruct (scalar_exact_board_paged_load_fragment_error_reflects_with_body_frame 0x80000000 h s rom ram
      va lo [(va_high, hi)] ai error final tlow Hsize Hlo Hhart Hcache Hpaging Hsatp Hcontrols Hlegal
      Hinfo Hgva Hactive ltac:(rewrite Hlo_nat; exact Hroute_low) Hlow_nat)
      as (txns & walk & exc & target & data_tlb & translated & context & ttranslate & _ & Hranges &
        Hbus & Hfinal & Hrel & Hcache' & Herr & Hlabel & Hroute & Hfinal_frame & Hcontext).
    exists exc, target, data_tlb, txns, translated, context, tpre, tpaging.
    split; [exact Hfinal|]. split; [exact Hrel|]. split; [exact Hcache'|].
    split; [exact Herr|]. split; [exact Hlabel|]. split; [exact Hranges|]. split; [exact Hbus|].
    split; [|exact (conj Hfinal_frame Hcontext)].
    left. exists tlow, walk. split.
    { destruct Hroute as [(Htrans & Htlb & _ & Htxns)| (pa & Hexc & Htrans & _ & _ & Hfail)].
      - left. exact (conj Htrans (conj Htlb Htxns)).
      - right. exists pa. exact (conj Hexc (conj Htrans Hfail)). }
    exact (conj Htrace Hlow).
  - pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 s mid_regs
      Hframe Hcontrols) as Hcontrols_high.
    pose proof Hhigh as Hhigh_nat.
    change (sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va_high) second
      (ST.Load ST.Data) ai false false false) (mid_regs, mem) (Values.Err error) final thigh) in Hhigh_nat.
    rewrite <- Hhi_nat in Hhigh_nat.
    destruct (scalar_exact_board_paged_load_fragment_error_reflects_with_body_frame 0x80000000 (set_tlb h mid_tlb)
      mid_regs rom ram va_high hi [] ai error final thigh Hsize Hhi Hmid_rel Hmid_cache Hpaging Hsatp
      Hcontrols_high Hlegal Hinfo Hgva Hactive ltac:(rewrite Hhi_nat; exact (Hroute_high pa_low mid_tlb walk_low reads_low Htrans_low Hsource_low Hbus_low)) Hhigh_nat)
      as (txns & walk & exc & target & data_tlb & translated & context & ttranslate & _ & Hranges &
        Hbus & Hfinal & Hrel & Hcache' & Herr & Hlabel & Hroute & Hfinal_frame & Hcontext).
    exists exc, target, data_tlb, ((walk_low ++ reads_low) ++ txns), translated, context, tpre, tpaging.
    split; [exact Hfinal|]. split; [exact Hrel|]. split; [exact Hcache'|].
    split; [exact Herr|]. split; [exact Hlabel|]. split.
    { exact (ScalarAccessVirtualRamReadSplit.scalar_read_ranges_cons_success
        translate_addr_direct cfg cs priv [] (hart_tlb h) mid_tlb va lo (walk_low ++ reads_low)
        (mem_read_bytes ram pa_low lo) [(va_high, hi)] txns _ Hsource_low Hranges). }
    split.
    { exact (bus_txns_step_append bus (walk_low ++ reads_low) txns ram ram ram Hbus_low Hbus). }
    split.
    2: { split; [|exact Hcontext].
         intros r Hneq. rewrite Hfinal_frame by exact Hneq. exact (Hframe r Hneq). }
    right. exists pa_low, low, mid_regs, mid_tlb, walk_low, reads_low, walk, txns, tlow, thigh.
    split; [exact Htrans_low|]. split; [exact Hbus_low|]. split; [exact Hbus|]. split.
    { destruct Hroute as [(Htrans & Htlb & _ & Htxns)| (pa & Hexc & Htrans & _ & _ & Hfail)].
      - left. exact (conj Htrans (conj Htlb Htxns)).
      - right. exists pa. exact (conj Hexc (conj Htrans Hfail)). }
    exact (conj Htrace (conj eq_refl (conj Hlow (conj Hhigh (conj Hsource_low Hranges))))).
Qed.

Theorem scalar_exact_board_split_load_range_fault_reflects
    h s rom ram (va : vaddr) w ai first error final trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory rom ram in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let lo := Z.to_nat first in
  let hi := Z.to_nat second in
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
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
  exists exc target data_tlb data_txns translated context tpre tpaging,
    final = (translated, mem) /\
    R_hart (set_tlb h data_tlb) translated /\
    R_scalar_direct_translation_cache data_tlb translated /\
    error = ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated) /\
    sail_exception_outcome context = HTrap false (exception_code exc) target /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] (hart_tlb h) [(va, lo); (va_high, hi)]
      data_txns (LoadFault exc target data_tlb) /\
    bus_txns_step bus data_txns ram ram /\
    ((exists tlow walk,
      scalar_exact_board_load_fragment_route cs priv (hart_tlb h) va lo data_txns exc target data_tlb walk /\
      trace = tpre ++ tpaging ++ tlow /\
      sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
        (ST.Load ST.Data) ai false false false) (s, mem) (Values.Err error) final tlow) \/
     (exists pa_low (low : mword (8 * first)) mid_regs mid_tlb walk_low reads_low walk_high reads_high tlow thigh,
      translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
      bus_txns_step bus (walk_low ++ reads_low) ram ram /\
      bus_txns_step bus reads_high ram ram /\
      scalar_exact_board_load_fragment_route cs priv mid_tlb va_high hi reads_high exc target data_tlb walk_high /\
      trace = tpre ++ tpaging ++ tlow ++ thigh /\
      data_txns = (walk_low ++ reads_low) ++ reads_high /\
      sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
        (ST.Load ST.Data) ai false false false)
        (s, mem) (Values.Ok (ST.Physaddr pa_low, low)) (mid_regs, mem) tlow /\
      sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va_high) second
        (ST.Load ST.Data) ai false false false)
        (mid_regs, mem) (Values.Err error) final thigh /\
      scalar_read_ranges translate_addr_direct cfg cs priv [] (hart_tlb h) [(va, lo)]
        (walk_low ++ reads_low) (LoadOk (mem_read_bytes ram pa_low lo) mid_tlb) /\
      scalar_read_ranges translate_addr_direct cfg cs priv [] mid_tlb [(va_high, hi)]
        reads_high (LoadFault exc target data_tlb))).
Proof.
  intros cs priv eff mem width second va_high lo hi Hbounds Hsplit Hactive Hhart Hcache Hpaging
    Hsatp Hcontrols Hlegal Hinfo Hgva Hallow_low Hroute_low Hroute_high Hrun.
  destruct (scalar_exact_board_split_load_range_fault_reflects_with_body_frame h s rom ram va w ai
    first error final trace Hbounds Hsplit Hactive Hhart Hcache Hpaging Hsatp Hcontrols Hlegal
    Hinfo Hgva Hallow_low Hroute_low Hroute_high Hrun)
    as (exc & target & data_tlb & data_txns & translated & context & tpre & tpaging &
      Hfinal & Hrelated & Hcache' & Herr & Hlabel & Hload & Hbus & Hphase & _).
  exists exc, target, data_tlb, data_txns, translated, context, tpre, tpaging.
  exact (conj Hfinal (conj Hrelated (conj Hcache' (conj Herr (conj Hlabel
    (conj Hload (conj Hbus Hphase))))))).
Qed.
