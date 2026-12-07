(** * Reflect an actual generated singleton RAM LOAD with no subrun supplied *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv ScalarAccessPaging PmpEquiv
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaRam
  ScalarAccessBoardExactPmaMisalignedRamLoad ScalarAccessMisalignedRam
  ScalarAccessReadRangeSuccessTrace ScalarAccessSourceRamTrace
  ScalarPagingProfilePreservation SatpModePreservation ScalarAccessBoardExactPma
  ScalarAccessReadRam ScalarAccessSourceGeometry MemComposition
  ScalarAccessReadRunInversion ScalarAccessVirtualReadInversion FenceEquiv
  ScalarAccessBoardExactPmaRamReadChecks ScalarAccessBoardExactPmaSuccessfulReadRamSpan.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_single_fragment_misaligned_ram_load_reflects
    h s rom ram (va : vaddr) w ai (payload : mword (8 * width_bytes_Z w)) final trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let paged := translation_active cs eff in
  let mem := mkSailPhysicalMemory rom ram in
  let len := width_bytes w in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = false ->
  scalar_virtual_ranges paged va w = [(va, len)] ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  (forall walk pa tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok payload) final trace ->
  exists pa tlb' walk reads translated translate_trace,
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt))
      (translated, mem) translate_trace /\
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) translate_trace = walk /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r s) /\
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w (walk ++ reads)
      (LoadOk (mem_read_bytes ram pa len) tlb') /\
    bus_txns_step bus (walk ++ reads) ram ram /\
    Forall scalar_ram_load_store_success (walk ++ reads) /\
    payload = scalar_ram_read_payload ram pa len /\
    final = (translated, mem) /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated.
Proof.
  intros cs priv eff paged mem len Hhart Hcache Hpaging Hsatp Hcontrols Hlegal
    Hmisaligned Hranges Hinfo Hphysical Hrun.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s
    (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp))
    as [paging_trace Hpaging_run].
  rewrite <- Hinfo in Hpaging_run.
  destruct (sail_scalar_virtual_ranges_agree va paged w) as (first & second & Hsplit & Hplan).
  assert (Hsingle : (paged && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite Hranges in Hplan.
    destruct (paged && (0 <? second)); [discriminate Hplan|reflexivity]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as [pre Hpre].
  destruct (sail_vmem_read_addr_single_fragment_success_inversion
    board (ST.Virtaddr va) w ai payload (s, mem) final current paged first second pre paging_trace trace
    Hpre ltac:(apply MemComposition.memory_trigger_before_disabled)
    eq_refl Hsplit Hsingle Hpaging_run
    ltac:(intros; apply MemComposition.memory_trigger_after_disabled) Hrun)
    as (physical & read_trace & Hdata).
  destruct (scalar_translate_and_read_success_translation handle _ _ _ _ _ _ _ _ Hdata)
    as ([translated mem'] & pbmt & meta & translate_trace & data_trace & Htranslate & Hmemread & Htraces).
  destruct physical as [pa].
  rewrite Hinfo in Htranslate.
  destruct (scalar_exact_board_translation_reflects 0x80000000 0 h s rom ram AccLoad va
    (Values.Ok (ST.Physaddr pa, pbmt, meta)) (translated, mem') translate_trace
    Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Sv39PermLoad Htranslate)
    as (walk & outcome & Hsource & Hwalk & Hptw & Hout).
  destruct outcome as [actual_pa tlb'|exc]; cbn beta iota zeta in Hout.
  - destruct Hout as (Haddress & Hmemory & Htranslated & Htranslated_cache & Hframe).
    inversion Haddress; subst actual_pa pbmt meta.
    change (mem' = mem) in Hmemory. subst mem'.
    pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 s translated Hframe Hcontrols)
      as [Htable Hhtif _ _ _].
    assert (Hlen : (1 <= len <= 8)%nat) by (destruct w; cbv [len width_bytes]; lia).
    rewrite Hinfo in Hmemread.
    pose proof (R_hart_pmp _ _ Htranslated) as Hpmp.
    destruct (scalar_exact_board_successful_data_read_ram_span
      0x80000000 cs translated rom ram pa len eff payload final data_trace
      Hsize Hlen (Hphysical walk pa tlb' Hsource Hwalk) Htable Hpmp Hlegal Hmemread)
      as (_ & Hrange).
    pose proof (scalar_exact_board_successful_ram_read_checks
      0x80000000 cs priv (hart_tlb h) tlb' translated rom ram va pa len walk
      payload final data_trace Hsize Hlen Htable Hhtif Hpmp
      Hlegal Hrange Hsource Hmemread) as Hallowed.
    destruct (scalar_exact_board_single_fragment_misaligned_ram_load
      0x80000000 cs priv (hart_tlb h) tlb' s translated rom ram va pa w ai walk
      paging_trace translate_trace
      Hsize Hmisaligned Hranges Hinfo Hpaging_run Hsource Hwalk Htranslate
      Htable Hhtif (R_hart_pmp _ _ Htranslated) Hlegal Hallowed Hrange)
      as (reads & canonical_trace & _ & Hload & Hbus & Hcanonical).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
      as (Hpayload & Hfinal & _).
    injection Hpayload as Hpayload.
    pose proof (proj1 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      (hart_tlb h) va w (walk ++ reads) (LoadOk (mem_read_bytes ram pa len) tlb')
      eq_refl Hmisaligned) Hload) as Hread_ranges.
    change (scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)]) in Hranges.
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
      (scalar_virtual_ranges (translation_active cs eff) va w) (walk ++ reads)
      (LoadOk (mem_read_bytes ram pa len) tlb')) in Hread_ranges.
    rewrite Hranges in Hread_ranges.
    pose proof (scalar_direct_read_ranges_success_trace cfg cs priv [] (hart_tlb h)
      [(va, len)] (walk ++ reads) (mem_read_bytes ram pa len) tlb' Hread_ranges) as Hsuccess.
    exists pa, tlb', walk, reads, translated, translate_trace.
    split; [exact Htranslate|]. split; [exact Hsource|]. split; [exact Hptw|].
    split; [exact Hframe|].
    split; [exact Hload|]. split; [exact Hbus|]. split; [exact Hsuccess|].
    split; [exact Hpayload|]. split; [exact Hfinal|].
    exact (conj Htranslated Htranslated_cache).
  - destruct Hout as (context & fault & Herror & _). discriminate.
Qed.
