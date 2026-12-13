(** * Aligned LOAD reflection from the start address of the served translation *)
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
  ScalarAccessAlignedVirtualLoad RamChunks ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaRamReadChecks ScalarAccessBoardExactPmaSuccessfulReadRamSpan
  ScalarAccessTranslatedAlignment
  ScalarPagingProfilePreservation SatpModePreservation ScalarAccessBoardExactPma
  ScalarAccessReadRam ScalarAccessSourceGeometry MemComposition
  ScalarAccessReadRunInversion ScalarAccessVirtualReadInversion FenceEquiv.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_aligned_ram_load_reflects_from_ram_base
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
  is_aligned va w = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  (forall walk pa tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok payload) final trace ->
  exists pa tlb' walk translated translate_trace,
    let txn := ram_read_txn ram RData (pa, w) in
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt))
      (translated, mem) translate_trace /\
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) translate_trace = walk /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r s) /\
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w (walk ++ [txn])
      (LoadOk (mem_read_bytes ram pa len) tlb') /\
    bus_txns_step bus (walk ++ [txn]) ram ram /\
    Forall scalar_ram_load_store_success (walk ++ [txn]) /\
    payload = scalar_ram_read_payload ram pa len /\
    final = (translated, mem) /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated.
Proof.
  intros cs priv eff paged mem len Hhart Hcache Hpaging Hsatp Hcontrols Hlegal
    Haligned Hinfo Hram_base Hrun.
  pose proof (scalar_virtual_ranges_aligned va w paged Haligned) as Hranges.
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
  rewrite Hinfo in Htranslate, Hmemread.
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
    pose proof (translate_addr_direct_success_preserves_alignment cfg cs (hart_tlb h)
      priv AccLoad va walk pa tlb' w Hsource Haligned) as Hpa.
    assert (Hlen : (1 <= len <= 8)%nat) by (destruct w; cbv [len width_bytes]; lia).
    pose proof (Hram_base walk pa tlb' Hsource Hwalk) as Hbase.
    destruct (scalar_exact_board_successful_data_read_ram_span
      0x80000000 cs translated rom ram pa len eff payload final data_trace
      Hsize Hlen Hbase Htable (R_hart_pmp _ _ Htranslated) Hlegal Hmemread)
      as (_ & Hrange).
    pose proof (scalar_exact_board_successful_ram_read_checks
      0x80000000 cs priv (hart_tlb h) tlb' translated rom ram va pa len walk
      payload final data_trace Hsize Hlen Htable Hhtif (R_hart_pmp _ _ Htranslated)
      Hlegal Hrange Hsource Hmemread) as Hallowed.
    destruct (scalar_exact_board_ram_data_permissions 0x80000000 translated pa w false
      Hsize Hrange Htable) as (Hpma & Hsail_pma & Hnowrap & Hclint & Hsig).
    destruct (scalar_aligned_virtual_ram_load_agrees board cfg translate_addr_direct
      cs priv (hart_tlb h) tlb' s translated rom ram va pa w ai pma_ram_attrs walk
      paging_trace translate_trace Haligned Hpa Hinfo Hpaging_run Hsource Hwalk Htranslate
      Hsail_pma Hpma eq_refl (R_hart_pmp _ _ Htranslated) Hlegal Hallowed
      Hrange Hnowrap Hhtif Hclint Hsig)
      as (canonical_trace & Hload & Hbus & Hcanonical).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
      as (Hpayload & Hfinal & _).
    injection Hpayload as Hpayload.
    assert (Hsuccess : Forall scalar_ram_load_store_success (walk ++ [ram_read_txn ram RData (pa, w)])).
    { apply Forall_app. split.
      - exact (scalar_direct_success_translation_load_store_trace
          cfg cs (hart_tlb h) priv AccLoad va walk pa tlb' Hsource).
      - constructor; [apply scalar_ram_read_txn_success|constructor]. }
    exists pa, tlb', walk, translated, translate_trace.
    split; [exact Htranslate|]. split; [exact Hsource|]. split; [exact Hptw|].
    split; [exact Hframe|].
    split; [exact Hload|]. split; [exact Hbus|]. split; [exact Hsuccess|].
    split; [exact Hpayload|]. split; [exact Hfinal|].
    exact (conj Htranslated Htranslated_cache).
  - destruct Hout as (context & fault & Herror & _). discriminate.
Qed.
