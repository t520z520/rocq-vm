(** * Reflect an actual successful generated RAM STORE fragment *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus RamChunks HartStateEquiv PmpEquiv
  ScalarAccessPaging ScalarAccessDirectTranslationCache Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaRamRange
  ScalarAccessTranslatedRamWrite ScalarAccessWriteRunInversion FenceEquiv.

Import ListNotations.
Open Scope Z_scope.

(** The translation fragment supplies the physical address even though the
    generated store result only reports whether it wrote. The source walk
    reads pre-store RAM, then the store buffer drains into the exact generated
    post-store RAM. *)
Theorem scalar_exact_board_store_fragment_write_reflects
    ram_size h s rom ram (va : vaddr) (pa : paddr) (len : nat) ai
    (data : mword (8 * Z.of_nat len)) pbmt translated translate_trace reported final trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory rom ram in
  let bytes := bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned data) in
  let buffer := sbuf_enqueue_bytes_aux pa bytes in
  let final_ram := mem_write_bytes ram pa bytes in
  0 < ram_size <= 0x80000000 ->
  (1 <= len <= 8)%nat ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls ram_size s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  (forall walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None /\
    sail_physical_byte_range base size pa len = true) ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Ok (ST.Physaddr pa, pbmt, tt)) translated translate_trace ->
  sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) (Z.of_nat len) data
      (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Ok reported) final trace ->
  exists s' tlb' walk writes_trace,
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') /\
    Sv39EquivWalkRun.ptw_read_txns base size translate_trace = walk /\
    bus_txns_step bus walk ram ram /\
    scalar_write_ranges translate_addr_direct cfg cs priv [] (hart_tlb h) [(va, len)]
      bytes walk (StoreOk buffer tlb') /\
    bus_txns_step bus (scalar_drain_txns buffer) ram final_ram /\
    bus_txns_step bus (walk ++ scalar_drain_txns buffer) ram final_ram /\
    pbmt = ST.PBMT_PMA /\
    translated = (s', mem) /\
    reported = true /\
    final = (s', mkSailPhysicalMemory rom final_ram) /\
    trace = translate_trace ++ writes_trace /\
    R_hart (set_tlb h tlb') s' /\
    R_scalar_direct_translation_cache tlb' s' /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r s' = ST.register_lookup r s).
Proof.
  intros board cfg handle base size bus cs priv eff mem bytes buffer final_ram
    Hsize Hlen Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo Hroute
    Htranslate Hactual.
  rewrite Hinfo in Htranslate.
  destruct (scalar_exact_board_translation_reflects ram_size 0 h s rom ram AccStore va
    (Values.Ok (ST.Physaddr pa, pbmt, tt)) translated translate_trace
    Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Sv39PermStore Htranslate)
    as (walk & outcome & Hsource & Hwalkbus & Hptw & Hout).
  destruct outcome as [source_pa tlb'|exc]; cbn beta iota zeta in Hout.
  - destruct Hout as (Haddress & Hmemory & Htranslated & Htranslated_cache & Hframe).
    inversion Haddress; subst source_pa pbmt.
    destruct translated as [s' mem'].
    cbn in Hmemory. subst mem'.
    pose proof (scalar_exact_board_sv39_controls_after_translation ram_size s s' Hframe Hcontrols)
      as [Htable Hhtif _ _ _].
    destruct (Hroute walk tlb' Hsource Hwalkbus) as [Hallowed Hrange].
    destruct (scalar_exact_board_ram_range_permissions ram_size s' pa len true
      Hsize Hlen Hrange Htable) as (Hpma & Hpma_data & Hnowrap & Hclint & Hsig).
    destruct (scalar_translated_ram_store_range_agrees board cfg translate_addr_direct cs priv
      (hart_tlb h) tlb' s s' rom ram va pa len data ai pma_ram_attrs walk translate_trace
      Hlen Hinfo Hsource Htranslate Hpma_data Hpma eq_refl (R_hart_pmp _ _ Htranslated)
      Hlegal Hallowed Hrange Hnowrap Hhtif Hclint Hsig)
      as (writes_trace & Hsource_range & Hwrite_bus & Hcanonical).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hcanonical)
      as (Hreported & Hend & Htrace).
    injection Hreported as Hreported.
    exists s', tlb', walk, writes_trace.
    split; [exact Hsource|]. split; [exact Hptw|]. split; [exact Hwalkbus|].
    split; [exact Hsource_range|]. split; [exact Hwrite_bus|].
    split; [exact (bus_txns_step_append bus walk (scalar_drain_txns buffer)
      ram ram final_ram Hwalkbus Hwrite_bus)|].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Hreported|].
    split; [exact Hend|]. split; [exact Htrace|].
    split; [exact Htranslated|]. split; [exact Htranslated_cache|exact Hframe].
  - destruct Hout as (context & fault & Herror & _). discriminate.
Qed.

(** Invert the actual generated write to obtain its translation. The
    physical route premise applies only to source walks served by this RAM. *)
Theorem scalar_exact_board_observed_store_fragment_write_reflects
    ram_size h s rom ram (va : vaddr) (len : nat) ai
    (data : mword (8 * Z.of_nat len)) reported final trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory rom ram in
  let bytes := bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned data) in
  0 < ram_size <= 0x80000000 ->
  (1 <= len <= 8)%nat ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls ram_size s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None /\
    sail_physical_byte_range base size pa len = true) ->
  sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) (Z.of_nat len) data
      (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Ok reported) final trace ->
  exists pa s' tlb' walk translate_trace writes_trace,
    let buffer := sbuf_enqueue_bytes_aux pa bytes in
    let final_ram := mem_write_bytes ram pa bytes in
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) translate_trace /\
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') /\
    Sv39EquivWalkRun.ptw_read_txns base size translate_trace = walk /\
    bus_txns_step bus walk ram ram /\
    scalar_write_ranges translate_addr_direct cfg cs priv [] (hart_tlb h) [(va, len)]
      bytes walk (StoreOk buffer tlb') /\
    bus_txns_step bus (scalar_drain_txns buffer) ram final_ram /\
    bus_txns_step bus (walk ++ scalar_drain_txns buffer) ram final_ram /\
    reported = true /\
    final = (s', mkSailPhysicalMemory rom final_ram) /\
    trace = translate_trace ++ writes_trace /\
    R_hart (set_tlb h tlb') s' /\
    R_scalar_direct_translation_cache tlb' s' /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r s' = ST.register_lookup r s).
Proof.
  intros board cfg handle base size bus cs priv eff mem bytes
    Hsize Hlen Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo Hroute Hactual.
  destruct (scalar_translate_and_write_success_subruns handle (ST.Virtaddr va)
    (Z.of_nat len) data ai (s, mem) final trace reported Hactual)
    as (physical & pbmt & translated & addressed & translate_trace & addr_trace & value_trace &
      Htranslate & Haddress & Hvalue & Htraces).
  destruct physical as [pa].
  destruct (scalar_exact_board_store_fragment_write_reflects ram_size h s rom ram va pa len
    ai data pbmt translated translate_trace reported final trace
    Hsize Hlen Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo (Hroute pa) Htranslate Hactual)
    as (s' & tlb' & walk & writes_trace & Hsource & Hptw & Hwalkbus & Hstore & Hdrain &
      Hbus & Hpbmt & Hstate & Hreported & Hend & Htrace & Hrelated & Hcache' & Hframe).
  subst pbmt translated.
  rewrite Hinfo in Htranslate.
  exists pa, s', tlb', walk, translate_trace, writes_trace.
  split; [exact Htranslate|]. split; [exact Hsource|]. split; [exact Hptw|].
  split; [exact Hwalkbus|]. split; [exact Hstore|]. split; [exact Hdrain|].
  split; [exact Hbus|]. split; [exact Hreported|]. split; [exact Hend|].
  split; [exact Htrace|]. split; [exact Hrelated|]. split; assumption.
Qed.
