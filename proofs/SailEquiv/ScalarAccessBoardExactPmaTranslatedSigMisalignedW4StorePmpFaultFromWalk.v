(** * First PMP denial in an unaligned SIG W4 store after a real page walk *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan Sv39EquivWalkRun
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation FenceEquiv
  ScalarAccessBoardExactPma ScalarAccessExecuteStore ScalarAccessDirectTranslationCache
  ScalarAccessStoreMacro ScalarAccessVirtualWrite MemComposition ScalarAccessSourceTranslation
  ScalarAccessSourceBoardMacro RamChunks BoardMmioTrace Sv39EquivWalkBody
  ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardSigHartFrame SailBoardInputs ClintEquiv_Profile SigEquiv IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBareLoadDenial
  ScalarAccessFaultAddress ScalarAccessSourceTranslationDeterminism
  ScalarAccessOrdinaryTrapHandler ScalarAccessAlignedVirtualLoad ClockBridge PCBridge
  ScalarAccessBoardExactPmaTranslatedSigMisalignedStoreGeometry
  ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaTranslatedSigMisalignedStorePmpW4Plan
  ScalarAccessBoardExactPmaTranslatedSigMisalignedStorePmpW4Physical
  ScalarAccessBoardExactPmaTranslatedStoreFirstAnnounceFaultVirtual
  ScalarAccessBoardExactPmaTranslatedSigMisalignedStorePmpFaultVirtual
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore
  ScalarAccessTrapHandler
  ScalarAccessBoardExactPmaTranslatedSigMisalignedStoreFaultSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_sig_misaligned_w4_store_first_pmp_fault_from_walk
    va pa fault (source : word64) h pre tlb' walk sys :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let target := scalar_fault_address va pa fault in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target in
  is_aligned va W4 = false ->
  range_contains sail_sig_base sail_sig_size pa W4 = true ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa 4 pma_mmio_attrs) = Some fault ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  R_hart h pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) pre = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated ttrans trace,
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans = walk /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r pre) /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) 4 (scalar_store_payload W4 source)
        (ST.Store ST.Data) ai false false false)
      (pre, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated)))
      (translated, mem) trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W4 (word_to_le_bytes W4 source)
      walk (StoreFault ExcStoreAccessFault target [] tlb') /\
    bus_txns_step bus walk sys sys.
Proof.
  intros cs priv tlb eff mem ai target context Halign Hrange Hdenied Htranslation Hram
    Hsingle Hhart Hcache Hpaging Hsatp Hcontrols Hid Hlegal.
  destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by (split; [reflexivity | apply Z.le_refl]).
  pose proof (scalar_paging_registers_from_hart h pre eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h pre (sys_rom sys)
    (sys_ram sys) AccStore va walk pa tlb' Hhart Hcache Hprofile Sv39PermStore
    (fun _ => Hukte) Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va pre (sys_ram sys)
      (scalar_exact_board_pte_pma_regions 0x80000000 0 pre Hsize Hpma)
      (R_hart_pmp _ _ Hhart) Hlegal Hhtif) Htranslation Hram)
    as (translated & ttrans & Htranslate & Hptw & Htranslated & Hdata_cache & Hframe).
  assert (Htranslated_id : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) translated = Z_to_bv 64 0).
  { rewrite Hframe by discriminate. exact Hid. }
  assert (Htranslated_pma : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hframe by discriminate. exact Hpma. }
  assert (Hpalign : is_aligned pa W4 = false).
  { rewrite (scalar_exact_board_translated_alignment_eq cs priv AccStore tlb
      va walk pa tlb' W4 Htranslation). exact Halign. }
  destruct (scalar_exact_board_sig_misaligned_w4_store_first_pmp_fault_physical
    pa cs priv sys translated fault Hrange Hpalign Htranslated_id Htranslated_pma
    (R_hart_pmp _ _ Htranslated) Hlegal Hdenied) as (tannounce & Hannounce).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff pre Hprofile) as (tpaging & Hpaging_run).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff translated
    (scalar_paging_registers_from_hart (set_tlb h tlb') translated eff Htranslated Hpaging Hsatp))
    as (tfaultpaging & Hfaultpaging).
  assert (Htarget : scalar_fault_address va pa fault = target) by reflexivity.
  assert (Haddress : exists taddress, sail_run handle
    (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr fault))
    (translated, mem) target (translated, mem) taddress).
  { destruct (translation_active cs eff) eqn:Hactive.
    - exists tfaultpaging. exact (sail_scalar_fault_address_paged handle ai va pa fault
        (translated, mem) tfaultpaging Hfaultpaging).
    - assert (Hsame : pa = va).
      { destruct (scalar_source_direct_translation_ram_deterministic
          (vb_ram_base board) (vb_ram_size board) (sys_ram sys) cfg cs tlb priv AccStore va
          walk (TransOk pa tlb') [] (TransOk va tlb)
          Htranslation (TransDirect_Bare cfg cs tlb priv AccStore va Hactive) Hram ltac:(constructor))
          as [_ Hresult]. now inversion Hresult. }
      unfold target. rewrite Hsame, scalar_bare_load_chunk_fault_address.
      exact (sail_bare_load_fragment_fault_address board translated mem ai va fault
        tfaultpaging Hfaultpaging). }
  destruct Haddress as (taddress & Haddress).
  assert (Hgva : Sail.access_is_gva ai = false).
  { unfold ai, Sail.access_is_gva. destruct eff; reflexivity. }
  assert (Hcontext : Sail.mem_exception_context (ST.E_SAMO_Access_Fault tt) target ai = context).
  { unfold Sail.mem_exception_context, context, scalar_address_exception_context.
    rewrite Hgva. reflexivity. }
  assert (Htrap : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) target ai)
    (translated, mem)
    (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated))
    (translated, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, sail_priv_reg, sail_pc.
    rewrite Hcontext. eexists. econstructor; [reflexivity|].
    econstructor; [reflexivity|constructor]. }
  destruct Htrap as (ttrap & Htrap).
  pose proof (scalar_translated_sig_aperture_store_single_virtual_range cfg cs priv tlb va walk pa tlb'
    W4 (translation_active cs eff) Htranslation Hrange) as Hplan.
  destruct (sail_scalar_virtual_ranges_agree va (translation_active cs eff) W4)
    as (first & second & Hsplit & Hshape).
  assert (Hsingle_fragment : (translation_active cs eff && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite Hplan in Hshape.
    destruct (translation_active cs eff), (true && (0 <? second))%bool;
      cbn in Hshape; try discriminate; reflexivity. }
  assert (Hbefore : Sail.match_memory_trigger_before
    (ST.register_lookup sail_priv_reg pre)
    (ST.TriggerStore (@existT Z (fun n => (mword 64 * mword (8 * n) * Z)%type)
      4 (Sail.bits_of_virtaddr (ST.Virtaddr va), scalar_store_payload W4 source, 4)))
    (Sail.access_is_gva ai) = ST.returnM None).
  { apply MemComposition.memory_trigger_before_disabled. }
  assert (Hmisaligned : Sail.plat_misaligned_exception (ST.Store ST.Data) false = None).
  { reflexivity. }
  assert (Hpriv : exists tpriv, sail_run handle
    (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) (pre, mem)
    (ST.register_lookup sail_priv_reg pre) (pre, mem) tpriv).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpriv as (tpriv & Hpriv).
  destruct (@sail_vmem_write_addr_single_fragment_announce_fault handle
    ltac:(intros T e [regs physical]; reflexivity) va pa fault W4 source ai pre translated mem
    (translation_active cs eff) first second tpriv tpaging ttrans tannounce taddress ttrap
    Hbefore Hmisaligned Hsplit Hsingle_fragment Hpriv Hpaging_run Htranslate Hannounce Haddress Htrap)
    as (trace & Hrun).
  pose proof (scalar_direct_success_translation_load_store_trace cfg cs tlb priv
    AccStore va walk pa tlb' Htranslation) as Hsafe.
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 walk sys (sys_ram sys) Hsingle
    (scalar_successful_ram_transactions_routable board _ _ _ Hsafe Hram) Hram) as Hroute.
  replace (scalar_source_board_ram sys (sys_ram sys)) with sys in Hroute by (destruct sys; reflexivity).
  pose proof (scalar_exact_board_translated_sig_misaligned_store_fault_source
    va pa W4 source cs priv tlb tlb' walk sys sys Halign Hrange
    ltac:(intro Hnone;
      change (scalar_first_denied
        (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa
          (width_bytes W4) pma_mmio_attrs) = None) in Hnone;
      change (scalar_first_denied
        (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa
          (width_bytes W4) pma_mmio_attrs) = Some fault) in Hdenied;
      rewrite Hdenied in Hnone; discriminate)
    Htranslation Hroute) as Hsource.
  unfold eff in Hdenied.
  change (scalar_first_denied
    (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa
      (width_bytes W4) pma_mmio_attrs) = Some fault) in Hdenied.
  cbv beta zeta in Hsource. rewrite Hdenied in Hsource.
  rewrite app_nil_r in Hsource.
  exists translated, ttrans, trace.
  exact (conj Hptw (conj Htranslated (conj Hdata_cache
    (conj Hframe (conj Hrun (conj (proj1 Hsource) (proj1 (proj2 Hsource)))))))).
Qed.
