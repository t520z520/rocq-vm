(** * Aligned virtual accesses denied by the exact board PMA table *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  HartStateEquiv ClockBridge PCBridge Sv39EquivPmpScan MemComposition
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessFaultAddress
  ScalarAccessTrapHandler
  ScalarAccessAlignedSource ScalarAccessAlignedRange ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaFault ScalarAccessAlignedLoadPmpRun
  ScalarAccessAlignedStorePmpRun ScalarAccessVirtualPmaDenial.

Open Scope Z_scope.

Theorem scalar_exact_pma_virtual_aligned_load_fault
    ram_size cs priv tlb tlb' s translated rom ram
    (va pa : paddr) (w : AccessWidth) ai walk tpage ttrans tfaultpage :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let eff := effective_priv cs priv AccLoad in
  let width := width_bytes_Z w in
  0 < ram_size <= 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  pma_check_access cfg pa w AccLoad false false = None ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) (translation_active cs eff) (s, mem) tpage ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
      (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt))
    (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) (translation_active cs eff) (translated, mem) tfaultpage ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists trace,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk
      (LoadFault ExcLoadAccessFault va tlb') /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_fault_context true false va (Sail.zeros' 5), sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros board cfg mem handle eff width Hsize Htable Hpriv Hgva Halign Hsource Hpma
    Hpage Htranslate Hfaultpage Hpmp Hlegal.
  assert (Hsource_fault : load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk
      (LoadFault ExcLoadAccessFault va tlb')).
  { unfold load_scalar_using. rewrite Halign, andb_false_r, split_access_chunks_aligned.
    - apply LoadChunks_Fault. eapply LoadChunk_PmpPmaFault; [exact Hsource|now right].
    - now apply ScalarAccessAlignedSource.scalar_aligned_remainder. }
  destruct (sail_load_pma_denied_on_exact_board_all_addresses ram_size rom ram cs translated eff pa w
      Hsize Htable Hpma Hpmp Hlegal) as (tchecked & Hchecked).
  destruct (ScalarAccessVirtualPmaDenial.scalar_mem_read_fault_from_checked
      handle (pmp_sail_priv eff) pa width (translated, mem) (translated, mem) tchecked Hchecked)
    as (tread & Hread).
  rewrite <- Hpriv in Hread.
  assert (Haddr : exists taddr, sail_run handle
      (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr pa))
      (translated, mem) va (translated, mem) taddr).
  { destruct (translation_active cs eff) eqn:Hpaged.
    - pose proof (sail_scalar_fault_address_paged handle ai va pa pa
        (translated, mem) tfaultpage Hfaultpage) as Hfaultaddr.
      unfold scalar_fault_address in Hfaultaddr.
      rewrite Z.sub_diag, bv_add_Z_0 in Hfaultaddr. eauto.
    - assert (Hpa : pa = va).
      { inversion Hsource; subst; [reflexivity| |].
        all: match goal with
        | Hactive : translation_active _ _ = true |- _ =>
            assert (Hnot : translation_active cs eff <> true) by congruence;
            exact (False_rect _ (Hnot Hactive))
        end. }
      subst pa.
      eapply (sail_bare_aligned_load_fault_address board translated mem ai va tfaultpage).
      exact Hfaultpage. }
  destruct Haddr as (taddr & Haddress).
  destruct (sail_vmem_read_aligned_load_pmp_denied board s translated rom ram va pa w ai
      (translation_active cs eff) tpage ttrans tread taddr Halign Hgva Hpage Htranslate Hread Haddress)
    as (trace & Hvirtual).
  exists trace. split; [exact Hsource_fault|exact Hvirtual].
Qed.

Theorem scalar_exact_pma_virtual_aligned_store_fault
    ram_size cs priv sbuf tlb tlb' s translated rom ram
    (va pa : paddr) (w : AccessWidth)
    (value : mword (8 * width_bytes_Z w)) ai walk tpage ttrans tfaultpage :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z w in
  let bytes := bv_to_little_endian width 8 (bv_unsigned value) in
  0 < ram_size <= 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  pma_check_access cfg pa w AccStore false false = None ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) (translation_active cs eff) (s, mem) tpage ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data)
      (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt))
    (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) (translation_active cs eff) (translated, mem) tfaultpage ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists trace,
    store_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w bytes walk
      (StoreFault ExcStoreAccessFault va sbuf tlb') /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width value (ST.Store ST.Data) ai false false false)
      (s, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
        scalar_fault_context false false va (Sail.zeros' 5), sail_pc translated)))
      (translated, mem) trace.
Proof.
  intros board cfg mem handle eff width bytes Hsize Htable Hpriv Hgva Halign Hsource Hpma
    Hpage Htranslate Hfaultpage Hpmp Hlegal.
  assert (Hsource_fault : store_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w bytes walk
      (StoreFault ExcStoreAccessFault va sbuf tlb')).
  { unfold store_scalar_using. rewrite Halign, andb_false_r, split_access_chunks_aligned.
    - apply StoreChunks_Fault. eapply StoreChunk_PmpPmaFault; [exact Hsource|now right].
    - now apply ScalarAccessAlignedSource.scalar_aligned_remainder. }
  destruct (sail_store_pma_denied_on_exact_board_all_addresses ram_size rom ram cs translated eff pa w
      Hsize Htable Hpma Hpmp Hlegal) as (tannounce & Hannounce).
  rewrite <- Hpriv in Hannounce.
  assert (Haddr : exists taddr, sail_run handle
      (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr pa))
      (translated, mem) va (translated, mem) taddr).
  { destruct (translation_active cs eff) eqn:Hpaged.
    - pose proof (sail_scalar_fault_address_paged handle ai va pa pa
        (translated, mem) tfaultpage Hfaultpage) as Hfaultaddr.
      unfold scalar_fault_address in Hfaultaddr.
      rewrite Z.sub_diag, bv_add_Z_0 in Hfaultaddr. eauto.
    - assert (Hpa : pa = va).
      { inversion Hsource; subst; [reflexivity| |].
        all: match goal with
        | Hactive : translation_active _ _ = true |- _ =>
            assert (Hnot : translation_active cs eff <> true) by congruence;
            exact (False_rect _ (Hnot Hactive))
        end. }
      subst pa.
      eapply (sail_bare_aligned_store_fault_address board translated mem ai va tfaultpage).
      exact Hfaultpage. }
  destruct Haddr as (taddr & Haddress).
  destruct (sail_vmem_write_aligned_store_pmp_denied board s translated rom ram va pa w value ai
      (translation_active cs eff) tpage ttrans tannounce taddr Halign Hgva Hpage Htranslate Hannounce Haddress)
    as (trace & Hvirtual).
  exists trace. split; [exact Hsource_fault|exact Hvirtual].
Qed.
