(** * Reflect a contained successful generated RAM STORE fragment *)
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
  ScalarAccessWriteRunInversion ScalarAccessBoardExactPmaRamWriteChecks
  ScalarAccessBoardExactPmaStoreFragmentWriteReflect
  ScalarAccessSourceTranslationDeterminism FenceEquiv.

Import ListNotations.
Open Scope Z_scope.

(** Source containment applies only to translations served by the current
    RAM. The successful generated address phase certifies the remaining
    source checks at the physical address it actually used. *)
Theorem scalar_exact_board_observed_store_fragment_route_checks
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
    sail_physical_byte_range base size pa len = true) ->
  sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) (Z.of_nat len) data
      (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Ok reported) final trace ->
  forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None.
Proof.
  intros board cfg handle base size bus cs priv eff mem
    Hsize Hlen Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo Hcontained Hactual.
  destruct (scalar_translate_and_write_success_subruns handle (ST.Virtaddr va)
    (Z.of_nat len) data ai (s, mem) final trace reported Hactual)
    as (physical & pbmt & translated & addressed & translate_trace & addr_trace & value_trace &
      Htranslate & Haddress & _ & _).
  destruct physical as [pa].
  pose proof Htranslate as Htranslated_addr.
  rewrite Hinfo in Htranslated_addr, Haddress.
  destruct (scalar_exact_board_translation_reflects ram_size 0 h s rom ram AccStore va
    (Values.Ok (ST.Physaddr pa, pbmt, tt)) translated translate_trace
    Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Sv39PermStore Htranslated_addr)
    as (translated_walk & translated_outcome & Htranslated_source & Htranslated_walk & _ & Hout).
  destruct translated_outcome as [source_pa translated_tlb|exc]; cbn beta iota zeta in Hout.
  - destruct Hout as (Hpa & Hmem & Htranslated & _ & Hframe).
    inversion Hpa; subst source_pa pbmt.
    destruct translated as [translated_regs translated_mem].
    cbn in Hmem. subst translated_mem.
    pose proof (scalar_exact_board_sv39_controls_after_translation ram_size s translated_regs Hframe Hcontrols)
      as [Htable Hhtif _ _ _].
    pose proof (Hcontained pa translated_walk translated_tlb Htranslated_source Htranslated_walk) as Hrange.
    pose proof (scalar_exact_board_successful_ram_write_checks ram_size cs priv (hart_tlb h)
      translated_tlb translated_regs rom ram va pa len translated_walk addressed addr_trace
      Hsize Hlen Htable Hhtif (R_hart_pmp _ _ Htranslated) Hlegal Hrange Htranslated_source Haddress)
      as Hchecks.
    intros other_pa other_walk other_tlb Hother Hother_walk.
    destruct (scalar_source_direct_translation_ram_deterministic base size ram cfg cs
      (hart_tlb h) priv AccStore va translated_walk (TransOk pa translated_tlb)
      other_walk (TransOk other_pa other_tlb)
      Htranslated_source Hother Htranslated_walk Hother_walk) as [_ Hsame].
    injection Hsame as Hpa_eq Htlb_eq. now subst other_pa.
  - destruct Hout as (context & fault & Herror & _). discriminate.
Qed.

(** Containment alone supplies the physical route premise. *)
Theorem scalar_exact_board_observed_store_fragment_write_reflects_from_containment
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
    Hsize Hlen Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo Hcontained Hactual.
  pose proof (scalar_exact_board_observed_store_fragment_route_checks
    ram_size h s rom ram va len ai data reported final trace
    Hsize Hlen Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo Hcontained Hactual) as Hchecks.
  exact (scalar_exact_board_observed_store_fragment_write_reflects
    ram_size h s rom ram va len ai data reported final trace
    Hsize Hlen Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo
    (fun pa walk tlb' Hsource Hbus => conj (Hchecks pa walk tlb' Hsource Hbus)
      (Hcontained pa walk tlb' Hsource Hbus)) Hactual).
Qed.
