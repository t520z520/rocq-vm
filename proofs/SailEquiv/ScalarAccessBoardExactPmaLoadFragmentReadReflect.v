(** * Reflect an actual successful generated RAM LOAD fragment *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus RamChunks HartStateEquiv PmpEquiv
  ScalarAccessPaging ScalarAccessDirectTranslationCache Sv39EquivPmpScan Sv39EquivWalkBody
  ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaRamRange
  ScalarAccessTranslatedRamRead ScalarAccessReadRam ScalarAccessReadRunInversion ScalarAccessReadRangeSuccessTrace
  ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaRamReadChecks FenceEquiv.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

(** Reflect the translation embedded in an actual successful
    `translate_and_read_value` fragment, then pair its arbitrary byte count
    with a successful source range.  Physical containment and PMP allowance
    are explicit premises at the generated address. *)
Theorem scalar_exact_board_load_fragment_read_reflects
    h s rom ram (va : vaddr) (pa : paddr) (len : nat) ai
    (payload : mword (8 * Z.of_nat len)) final trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory rom ram in
  0 < 0x80000000 <= 0x80000000 ->
  (1 <= len <= 8)%nat ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
  sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va) (Z.of_nat len)
      (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (ST.Physaddr pa, payload)) final trace ->
  exists s' tlb' walk reads,
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] (hart_tlb h) [(va, len)]
      (walk ++ reads) (LoadOk (mem_read_bytes ram pa len) tlb') /\
    bus_txns_step bus (walk ++ reads) ram ram /\
    Forall scalar_ram_load_store_success (walk ++ reads) /\
    payload = scalar_ram_read_payload ram pa len /\
    final = (s', mem) /\
    R_hart (set_tlb h tlb') s' /\
    R_scalar_direct_translation_cache tlb' s' /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r s' = ST.register_lookup r s).
Proof.
  intros cs priv eff mem Hsize Hlen Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo
    Hallowed Hrange Hactual.
  destruct (scalar_translate_and_read_success_translation handle (ST.Virtaddr va)
    (Z.of_nat len) ai (s, mem) final trace (ST.Physaddr pa) payload Hactual)
    as (sail_translated & pbmt & meta & translate_trace & read_trace & Htranslate & Hread & Htraces).
  rewrite Hinfo in Htranslate.
  change (sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (pmp_sail_access AccLoad) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, pbmt, meta)) sail_translated translate_trace)
    in Htranslate.
  destruct (scalar_exact_board_translation_reflects 0x80000000 0 h s rom ram AccLoad va
    (Values.Ok (ST.Physaddr pa, pbmt, meta)) sail_translated translate_trace
    Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Sv39PermLoad Htranslate)
    as (walk & outcome & Hsource & Hwalkbus & Hptw & Hout).
  destruct outcome as [source_pa tlb'|exc]; cbn beta iota zeta in Hout.
  - destruct Hout as (Haddress & Hmemory & Htranslated & Htranslated_cache & Hframe).
    inversion Haddress; subst source_pa pbmt meta.
    destruct sail_translated as [s' mem'].
    cbn in Hmemory. subst mem'.
    pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 s s' Hframe Hcontrols)
      as [Htable Hhtif _ _ _].
    pose proof (R_hart_pmp _ _ Htranslated) as Hpmp.
    destruct (scalar_exact_board_ram_range_permissions 0x80000000 s' pa len false
      Hsize Hlen Hrange Htable) as (Hpma & Hpma_data & Hnowrap & Hclint & Hsig).
    destruct (scalar_translated_ram_range_agrees board cfg translate_addr_direct cs priv
      (hart_tlb h) tlb' s s' rom ram va pa len ai pma_ram_attrs walk translate_trace
      Hlen Hinfo Hsource Htranslate Hpma_data Hpma eq_refl Hpmp Hlegal Hallowed Hrange
      Hnowrap Hhtif Hclint Hsig) as (reads & sail_reads & Hsource_range & Hread_bus & Hcanonical).
    assert (Hsource_bus : bus_txns_step bus (walk ++ reads) ram ram).
    { exact (bus_txns_step_append bus walk reads ram ram ram Hwalkbus Hread_bus). }
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hcanonical)
      as (Hvalue & Hend & _).
    inversion Hvalue; subst payload.
    pose proof (scalar_direct_read_ranges_success_trace cfg cs priv [] (hart_tlb h)
      [(va, len)] (walk ++ reads) (mem_read_bytes ram pa len) tlb' Hsource_range) as Hsuccess.
    exists s', tlb', walk, reads.
    split; [exact Hsource|]. split; [exact Hsource_range|].
    split; [exact Hsource_bus|]. split; [exact Hsuccess|].
    split; [reflexivity|]. split; [exact Hend|].
    split; [exact Htranslated|]. split; [exact Htranslated_cache|exact Hframe].
  - destruct Hout as (context & fault & Herror & _ & _ & _ & _ & _ & _ & _).
    discriminate.
Qed.

(** A successful actual RAM read already certifies that every generated
    fragment check passed.  This entry point needs only RAM containment at the
    address observed in the actual result; it derives the source PMP premise
    through the exact-board read-check theorem and delegates to the kernel
    above. *)
Theorem scalar_exact_board_load_fragment_read_reflects_from_containment
    h s rom ram (va : vaddr) (pa : paddr) (len : nat) ai
    (payload : mword (8 * Z.of_nat len)) final trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory rom ram in
  0 < 0x80000000 <= 0x80000000 ->
  (1 <= len <= 8)%nat ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
  sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va) (Z.of_nat len)
      (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (ST.Physaddr pa, payload)) final trace ->
  exists s' tlb' walk reads,
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] (hart_tlb h) [(va, len)]
      (walk ++ reads) (LoadOk (mem_read_bytes ram pa len) tlb') /\
    bus_txns_step bus (walk ++ reads) ram ram /\
    Forall scalar_ram_load_store_success (walk ++ reads) /\
    payload = scalar_ram_read_payload ram pa len /\
    final = (s', mem) /\
    R_hart (set_tlb h tlb') s' /\
    R_scalar_direct_translation_cache tlb' s' /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r s' = ST.register_lookup r s).
Proof.
  intros cs priv eff mem Hsize Hlen Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo
    Hrange Hactual.
  destruct (scalar_translate_and_read_success_translation handle (ST.Virtaddr va)
    (Z.of_nat len) ai (s, mem) final trace (ST.Physaddr pa) payload Hactual)
    as (sail_translated & pbmt & meta & translate_trace & read_trace & Htranslate & Hread & Htraces).
  rewrite Hinfo in Htranslate, Hread.
  change (sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (pmp_sail_access AccLoad) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, pbmt, meta)) sail_translated translate_trace)
    in Htranslate.
  destruct (scalar_exact_board_translation_reflects 0x80000000 0 h s rom ram AccLoad va
    (Values.Ok (ST.Physaddr pa, pbmt, meta)) sail_translated translate_trace
    Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Sv39PermLoad Htranslate)
    as (walk & outcome & Hsource & Hwalkbus & Hptw & Hout).
  destruct outcome as [source_pa tlb'|exc]; cbn beta iota zeta in Hout.
  - destruct Hout as (Haddress & Hmemory & Htranslated & Htranslated_cache & Hframe).
    inversion Haddress; subst source_pa pbmt meta.
    destruct sail_translated as [s' mem'].
    cbn in Hmemory. subst mem'.
    pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 s s' Hframe Hcontrols)
      as [Htable Hhtif _ _ _].
    pose proof (R_hart_pmp _ _ Htranslated) as Hpmp.
    assert (Hsource_read : sail_run handle
      (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
        (ST.Physaddr pa) (Z.of_nat len) false false false)
      (s', mem) (Values.Ok payload) final read_trace).
    { exact Hread. }
    pose proof (scalar_exact_board_successful_ram_read_checks 0x80000000 cs priv
      (hart_tlb h) tlb' s' rom ram va pa len walk payload final read_trace
      Hsize Hlen Htable Hhtif Hpmp Hlegal Hrange Hsource Hsource_read) as Hallowed.
    exact (scalar_exact_board_load_fragment_read_reflects h s rom ram va pa len ai payload final trace
      Hsize Hlen Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo Hallowed Hrange Hactual).
  - destruct Hout as (context & fault & Herror & _ & _ & _ & _ & _ & _ & _).
    discriminate.
Qed.
