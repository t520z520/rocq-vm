(** * A successful generated LOAD excludes its served fragment PMA denial *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv
  ScalarPagingProfilePreservation SatpModePreservation ScalarAccessDirectTranslationCache
  Sv39EquivPmpScan Sv39EquivWalkBody ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessReadRunInversion ScalarAccessBoardExactPmaLoadFragmentDenial
  ScalarAccessVirtualPmaDenial.

Open Scope Z_scope.

Theorem scalar_exact_board_successful_load_fragment_ram_base_from_pma_route
    ram_size h s rom ram (va : vaddr) (pa : paddr) width ai
    (payload : mword (8 * width)) final trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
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
  (forall walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa width AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat width) = true) ->
  sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) width
    (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (ST.Physaddr pa, payload)) final trace ->
  0x80000000 <= bv_unsigned pa /\
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat width) = true.
Proof.
  intros board cfg handle bus cs priv eff mem Hsize Hwidth Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Hinfo Hroute Hfragment.
  destruct (scalar_translate_and_read_success_translation handle (ST.Virtaddr va)
    width ai (s, mem) final trace (ST.Physaddr pa) payload Hfragment)
    as (translated & pbmt & metadata & t_translate & t_read & Htranslated & Hread & _).
  rewrite Hinfo in Htranslated, Hread.
  destruct (scalar_exact_board_translation_reflects ram_size 0 h s rom ram AccLoad va
    (Values.Ok (ST.Physaddr pa, pbmt, metadata)) translated t_translate
    Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Sv39PermLoad Htranslated)
    as (walk & outcome & Hsource & Hwalk & _ & Hout).
  destruct outcome as [source_pa tlb'|exc]; cbn beta iota zeta in Hout.
  2: { destruct Hout as (context & fault & Herror & _). discriminate Herror. }
  destruct Hout as (Haddr & Hmemory & Hrelated & Hcache' & Hframe).
  inversion Haddr; subst source_pa pbmt metadata.
  destruct translated as [regs memory].
  cbn in Hmemory. subst memory.
  destruct (Hroute walk tlb' Hsource Hwalk) as [Hdenied|Hrange].
  - pose proof (scalar_exact_board_sv39_controls_after_translation ram_size s regs Hframe Hcontrols)
      as [Htable _ _ _ _].
    destruct (sail_exact_board_load_fragment_pma_denied ram_size rom ram cs regs eff pa width
      Hsize Hwidth Htable Hdenied (R_hart_pmp _ _ Hrelated) Hlegal) as (t_checked & Hchecked).
    destruct (ScalarAccessVirtualPmaDenial.scalar_mem_read_fault_from_checked
      handle (pmp_sail_priv eff) pa width (regs, mem) (regs, mem) t_checked Hchecked)
      as (t_denied & Hread_denied).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hread Hread_denied) as (Hresult & _ & _).
    discriminate Hresult.
  - split; [|exact Hrange].
    unfold sail_physical_byte_range in Hrange.
    apply bool_decide_eq_true_1 in Hrange as [Hbase _].
    exact Hbase.
Qed.
