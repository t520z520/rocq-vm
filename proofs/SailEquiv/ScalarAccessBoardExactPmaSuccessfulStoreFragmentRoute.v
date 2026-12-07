(** * A successful generated STORE fragment certifies source PMA acceptance *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv FenceEquiv
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaStoreFragmentDenial ScalarAccessWriteRunInversion
  ScalarAccessSourceTranslationDeterminism.

Open Scope Z_scope.

Theorem sail_exact_board_store_fragment_ea_success_implies_pma_acceptance
    ram_size cs s rom ram eff pa width final trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  0 < ram_size <= 0x80000000 ->
  0 < width <= 8 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions ram_size ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_run handle
    (Sail.mem_write_ea (ST.Physaddr pa) width (pmp_sail_priv eff)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (s, mem) (Values.Ok tt) final trace ->
  exists attrs, pma_check_range cfg pa width AccStore false false = Some attrs.
Proof.
  intros board cfg mem handle Hsize Hwidth Htable Hpmp Hlegal Hactual.
  destruct (pma_check_range cfg pa width AccStore false false) as [attrs|] eqn:Hpma.
  - now exists attrs.
  - destruct (sail_exact_board_store_fragment_pma_denied ram_size rom ram cs s eff pa width
      Hsize Hwidth Htable Hpma Hpmp Hlegal) as (denied_trace & Hdenied).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hdenied) as (Hresult & _ & _).
    discriminate Hresult.
Qed.

(** The accepted-RAM policy is needed only for a PMA-accepted address.
    Source translations served by the same RAM name the same physical
    address as the actual successful generated fragment. *)
Theorem scalar_exact_board_successful_store_fragment_routes_in_ram
    ram_size h s rom ram (va : vaddr) width ai
    (data : mword (8 * width)) reported final trace :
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
  0 < width <= 8 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls ram_size s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  (forall pa walk tlb' attrs,
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa width AccStore false false = Some attrs ->
    sail_physical_byte_range base size pa (Z.to_nat width) = true) ->
  sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) width data
      (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Ok reported) final trace ->
  forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    sail_physical_byte_range base size pa (Z.to_nat width) = true /\
    base <= bv_unsigned pa.
Proof.
  intros board cfg handle base size bus cs priv eff mem
    Hsize Hwidth Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo Hcontained Hactual.
  destruct (scalar_translate_and_write_success_subruns handle (ST.Virtaddr va)
    width data ai (s, mem) final trace reported Hactual)
    as (physical & pbmt & translated & addressed & translate_trace & addr_trace & value_trace &
      Htranslate & Haddress & _ & _).
  destruct physical as [pa].
  rewrite Hinfo in Htranslate, Haddress.
  destruct (scalar_exact_board_translation_reflects ram_size 0 h s rom ram AccStore va
    (Values.Ok (ST.Physaddr pa, pbmt, tt)) translated translate_trace
    Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Sv39PermStore Htranslate)
    as (translated_walk & [source_pa translated_tlb|exc] & Hsource & Hwalk & _ & Hout).
  2: { destruct Hout as (context & fault & Herror & _). discriminate Herror. }
  destruct Hout as (Hpa & Hmem & Htranslated & _ & Hframe).
  inversion Hpa; subst source_pa pbmt.
  destruct translated as [translated_regs translated_mem].
  cbn in Hmem. subst translated_mem.
  pose proof (scalar_exact_board_sv39_controls_after_translation ram_size s translated_regs Hframe Hcontrols)
    as [Htable _ _ _ _].
  destruct (sail_exact_board_store_fragment_ea_success_implies_pma_acceptance ram_size cs
    translated_regs rom ram eff pa width addressed addr_trace Hsize Hwidth Htable
    (R_hart_pmp _ _ Htranslated) Hlegal Haddress) as [attrs Hpma].
  pose proof (Hcontained pa translated_walk translated_tlb attrs Hsource Hwalk Hpma) as Hrange.
  assert (Hbase : base <= bv_unsigned pa).
  { unfold sail_physical_byte_range in Hrange. apply bool_decide_eq_true_1 in Hrange.
    exact (proj1 Hrange). }
  intros other_pa other_walk other_tlb Hother Hother_walk.
  destruct (scalar_source_direct_translation_ram_deterministic base size ram cfg cs
    (hart_tlb h) priv AccStore va translated_walk (TransOk pa translated_tlb)
    other_walk (TransOk other_pa other_tlb)
    Hsource Hother Hwalk Hother_walk) as [_ Hsame].
  injection Hsame as Hpa_eq Htlb_eq. subst other_pa. exact (conj Hrange Hbase).
Qed.
