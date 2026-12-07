(** * Exact PMP denial of a translated RAM STORE fragment *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  HartStateEquiv ClockBridge PCBridge MemComposition
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed Sv39EquivPmpScan ScalarAccessPmpScan
  ScalarAccessFaultAddress ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessSailPmaFault ScalarAccessPmaRangeComposition ScalarAccessVirtualPmaDenial
  ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad ScalarAccessMisalignedRam
  ScalarAccessVirtualWrite ScalarAccessVirtualSplitStoreLowFault ScalarAccessSourceRamTrace
  ScalarAccessAlignedStorePmpRun ScalarAccessBoardExactPmaRamRange ScalarAccessPmpRangeFault
  ScalarAccessBoardExactPmaBareLoadDenial.
From stdpp Require Import decidable.

Import ListNotations.
Open Scope Z_scope.

(** The exception at the first priority check is independent of the PMP
    decision. Both outcomes return a store access fault at the fragment PA. *)
Theorem scalar_exact_board_translated_store_fragment_pmp_denied
    ram_size cs priv tlb tlb' s translated rom ram va pa fault width ai
    (data : mword (8 * width)) walk ttrans tfaultpage :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let len := Z.to_nat width in
  let eff := effective_priv cs priv AccStore in
  let target := scalar_fault_address va pa fault in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  0 < ram_size <= 0x80000000 ->
  0 < width <= 8 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = Some fault ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) (translation_active cs eff) (translated, mem) tfaultpage ->
  exists trace,
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some pma_ram_attrs /\
    sail_run handle
      (Sail.translate_and_write_value (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros board cfg mem handle len eff target ctx outcome Hsize Hwidth Htable Hhtif Hpriv Hgva Hpmp Hlegal
    Hrange Hdenied Hsource Htranslate Hfaultpage.
  assert (Hlen_int : Z.of_nat len = width) by (unfold len; apply Z2Nat.id; lia).
  assert (Hlen : (1 <= len <= 8)%nat) by (split; apply Nat2Z.inj_le; rewrite Hlen_int; lia).
  destruct (scalar_exact_board_ram_range_permissions ram_size translated pa len true
    Hsize Hlen Hrange Htable) as (Hpma & _ & Hnowrap & Hclint & Hsig).
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. unfold sail_physical_byte_range in Hrange.
    apply bool_decide_eq_true_1 in Hrange as [Hlo Hhi]. apply bool_decide_true.
    change (bv_unsigned pa + Z.of_nat len <= 0x80000000 + ram_size) in Hhi.
    change (bv_unsigned pa < 72057594037927936). lia. }
  pose proof (proj1 (scalar_exact_board_pma_tables_agree ram_size Hsize)) as Hregions.
  rewrite <- Htable in Hregions.
  destruct (scalar_store_pmp_range_fault_agrees board cfg translate_addr_direct cs priv tlb tlb'
    translated rom ram va pa fault len pma_ram_attrs [] walk Hlen Hsource Hpma eq_refl Hdenied
    Hregions Hpmp Hlegal Hvalid Hnowrap Hhtif Hclint Hsig) as (tannounce & _ & Hannounce).
  cbv zeta in Hannounce. fold eff mem in Hannounce.
  rewrite Hlen_int in Hannounce.
  rewrite <- Hpriv in Htranslate, Hannounce.
  assert (Haddr : exists taddr, sail_run handle
      (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr fault))
      (translated, mem) target (translated, mem) taddr).
  { destruct (translation_active cs eff) eqn:Hpaged.
    - exists tfaultpage. exact (sail_scalar_fault_address_paged handle ai va pa fault
        (translated, mem) tfaultpage Hfaultpage).
    - assert (Hpa : pa = va).
      { clear Hlen_int. inversion Hsource; subst; [reflexivity| |].
        all: match goal with
        | Hactive : translation_active _ _ = true |- _ =>
            assert (Hnot : translation_active cs eff <> true) by congruence;
            exact (False_rect _ (Hnot Hactive))
        end. }
      subst pa. unfold target. rewrite scalar_bare_load_chunk_fault_address.
      exact (sail_bare_load_fragment_fault_address board translated mem ai va fault tfaultpage Hfaultpage). }
  destruct Haddr as [taddr Haddr].
  assert (Hctx : Sail.mem_exception_context (ST.E_SAMO_Access_Fault tt) target ai = ctx).
  { exact (scalar_fault_mem_context false false target ai Hgva). }
  assert (Herror : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) target ai)
    (translated, mem) outcome (translated, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, sail_priv_reg, sail_pc.
    rewrite Hctx. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Herror as (ttrap & Htrap).
  exists (ttrans ++ tannounce ++ taddr ++ ttrap). split; [exact Hpma|].
  exact (sail_translate_and_write_scalar_announce_fault handle va pa fault width data ai
    ST.PBMT_PMA tt (ST.E_SAMO_Access_Fault tt) target outcome (s, mem)
    (translated, mem) (translated, mem) (translated, mem) (translated, mem)
    ttrans tannounce taddr ttrap Htranslate Hannounce Haddr Htrap).
Qed.
