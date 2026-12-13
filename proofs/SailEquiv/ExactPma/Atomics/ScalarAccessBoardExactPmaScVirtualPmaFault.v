(** * Generated aligned SC.W/D PMA faults after successful translation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed ClockBridge PCBridge
  HartStateEquiv MachineRegisterEquiv PmpEquiv IrqEquivTimerProfile XRegBridge
  IrqEquivUpdateFull MacroSchedule ICacheBoundary ScalarAccessPointerMask
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessOrdinaryTrapHandler
  ScalarAccessLrScRawDecode ScalarAccessScSetup ScalarAccessVirtualRead
  ScalarAccessBoardScVmemWrite SailPostlude ScalarAccessExecuteStore
  ScalarAccessPaging ScalarAccessBareTranslation ScalarAccessBoardAtomicGeometry
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessPmaRangeComposition ScalarAccessBoardLrScMisaligned
  ScalarAccessAtomicVirtualTranslationFault ScalarAccessAtomicExecuteFault
  ScalarAccessAtomicNoncanonicalFault Sv39EquivCanonical Sv39EquivAtomicPermission Sv39EquivWalkBody
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaScPmaFault ScalarAccessBoardScWrite
  ScalarAccessAlignedStorePmpRun ScalarAccessFaultAddress
  ScalarAccessTrapHandler ScalarAccessBoardExactPma Sv39EquivPmpScan LrScEquiv.

Import ListNotations.
Open Scope Z_scope.

(** Once translation has selected the physical address, both reservation
    outcomes deliver the same virtual-address memory exception. *)
Theorem sail_exact_board_sc_translate_and_write_pma_denied ram_size cs s translated rom ram
    va pa aw priv aq rl ai rsrv ttranslation taddress ttrap target outcome
    (data : mword (8 * width_bytes_Z (atomic_width_to_access aw))) :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  0 < ram_size <= 0x80000000 ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv priv ->
  R_sail_reservation rsrv translated ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccStore = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  pma_check_access cfg pa w AccStore true false = None ->
  sail_run handle (Sail.translateAddr va kind (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttranslation ->
  sail_run handle (Sail.exception_vaddr ai va (ST.Physaddr pa) (ST.Physaddr pa))
    (translated, mem) target (translated, mem) taddress ->
  sail_run handle (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) target ai)
    (translated, mem) outcome (translated, mem) ttrap ->
  exists trace,
    sail_run handle (Sail.translate_and_write_value va width data kind ai (aq && rl) rl true)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros board cfg w width mem handle kind Hsize Hai Hres Hpmp Hlegal Hallow Htable Hdenied Htranslate Haddress Htrap.
  destruct (sail_exact_board_sc_phys_pma_denied ram_size cs translated rom ram pa aw priv aq rl
    Hsize Hpmp Hlegal Hallow Htable Hdenied) as (tmiss & tmatch_policy & Hmiss & Hmatch).
  destruct (scalar_sail_board_sc_match_reservation board translated mem rsrv pa eq_refl Hres)
    as [tmatch Hreservation].
  pose proof (ScalarAccessBoardScWrite.sail_sc_reservation_gate handle (ST.Physaddr pa)
    (translated, mem) (reservation_matches cfg rsrv pa) tmatch Hreservation) as Hgate.
  destruct (reservation_matches cfg rsrv pa).
  all: eexists; unfold Sail.translate_and_write_value.
  all: eapply sail_run_bind; [exact Htranslate|].
  all: cbn beta iota zeta.
  all: eapply sail_run_bind; [exact Hgate|].
  all: cbn beta iota zeta.
  - eapply sail_run_bind; [rewrite Hai; exact Hmatch|].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Haddress|].
    eapply sail_run_bind; [exact Htrap|constructor].
  - eapply sail_run_bind; [rewrite Hai; exact Hmiss|].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Haddress|].
    eapply sail_run_bind; [exact Htrap|constructor].
Qed.

(** Both reservation branches return the aligned SC access fault in the
    translated state, before destination writeback or reservation cancellation. *)
Theorem sail_exact_board_sc_execute_pma_denied ram_size h s translated rom ram
    aw aq rl rs1 rs2 rd pa ttranslation :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := read_xreg h rs1 in
  let w := atomic_width_to_access aw in
  let access := ST.StoreConditional (aq, rl, ST.Data) in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va in
  let result := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  scalar_paging_registers cs eff s ->
  scalar_paging_registers cs eff translated ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  (translation_active cs eff = false -> pa = va) ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  pma_check_access cfg pa w AccStore true false = None ->
  R_sail_reservation (hart_reservation h) translated ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) access (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttranslation ->
  exists trace, sail_run handle
    (Sail.execute (ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w, ST.Regidx rd)))
    (s, mem) result (translated, mem) trace.
Proof.
  intros board cfg handle mem cs priv eff va w access ctx result Hsize Hrel Hpaging Hpaged_trans
    Hstatus HS Hpmm Halign Hbare Hpmp Hlegal Hallow Htable Hdeny Hres Htranslate.
  destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
  pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)) as Hstatus_reg.
  assert (Hcur : ST.register_lookup sail_priv_reg s = pmp_sail_priv priv)
    by exact (R_hart_privilege _ _ Hrel).
  destruct (sail_scalar_sc_pmlen_from_disabled_fields board s mem eff aq rl HS Hpmm)
    as (tpmlen & Hpmlen).
  destruct (sail_scalar_satp_mode_agrees reject_effects cs eff s Hpaging) as (tmode & Hmode).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hmode) as Hphysical_mode.
  destruct (sail_scalar_sc_setup board h s mem cs priv aq rl rs1 (Z_to_bv 12 0) w
    0 tpmlen _ tmode (R_hart_xregs _ _ Hrel) Hstatus_reg Hcur Hmpv Hmpp
    Hpmlen eq_refl Hphysical_mode) as (ti & ta & Hinfo & Haddr).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hzero : bv_add va (sext64 (Z_to_bv 12 0)) = va).
  { change (@add_vec_int 64 va 0 = va). apply ScalarAccessVirtualRead.add_addr_zero. }
  change (sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) access ai (width_bytes_Z w))
    (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr (bv_add va (sext64 (Z_to_bv 12 0))))) (s, mem) ta)
    in Haddr.
  rewrite Hzero in Haddr.
  assert (Hread_priv : exists tp,
    sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) (s, mem)
      (ST.register_lookup sail_priv_reg s) (s, mem) tp).
  { eexists. eapply SailRunNext with (s1 := (s, mem)); [reflexivity | constructor]. }
  destruct Hread_priv as (tp & Hpriv).
  assert (Htrap : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) va ai)
    (translated, mem) result (translated, mem) ttrap).
  { assert (Hctx : Sail.mem_exception_context (ST.E_SAMO_Access_Fault tt) va ai = ctx).
    { exact (scalar_fault_mem_context false false va ai ltac:(destruct eff; reflexivity)). }
    unfold Sail.memory_exception, Sail.trap, result, sail_priv_reg, sail_pc.
    rewrite Hctx. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap as (ttrap & Htrap).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hpaging) as (tpaging & Hactive).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff translated Hpaged_trans)
    as (tpolicy_page & Htranslated_active).
  assert (Hfault_addr : exists taddr, sail_run handle
    (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr pa))
    (translated, mem) va (translated, mem) taddr).
  { destruct (translation_active cs eff) eqn:Hvmem.
    - exists tpolicy_page.
      assert (Hfault_at_base : scalar_fault_address va pa pa = va).
      { unfold scalar_fault_address. rewrite Z.sub_diag. apply bv_add_Z_0. }
      pose proof (sail_scalar_fault_address_paged handle ai va pa pa
        (translated, mem) tpolicy_page Htranslated_active) as Haddress.
      now rewrite Hfault_at_base in Haddress.
    - rewrite (Hbare eq_refl).
      exact (sail_bare_aligned_store_fault_address board translated mem ai va
        tpolicy_page Htranslated_active). }
  destruct Hfault_addr as (taddr & Hfault_addr).
  destruct (sail_aligned_atomic_virtual_geometry va aw Halign) as [Haligned Hsplit].
  destruct (sail_exact_board_sc_translate_and_write_pma_denied ram_size cs s translated rom ram
    (ST.Virtaddr va) pa aw eff aq rl ai (hart_reservation h) ttranslation taddr ttrap va result
    (scalar_store_payload w (read_xreg h rs2))
    Hsize eq_refl Hres Hpmp Hlegal Hallow Htable Hdeny Htranslate Hfault_addr Htrap)
    as (twrite & Hwrite).
  destruct (sail_vmem_write_addr_aligned_sc handle ltac:(intros T e [regs memory]; reflexivity)
    (ST.Virtaddr va) w ai aq rl (scalar_store_payload w (read_xreg h rs2))
    (s, mem) (translated, mem) (ST.register_lookup sail_priv_reg s) (translation_active cs eff)
    (width_bytes_Z w) 0 tp tpaging _ Hpriv
    ltac:(unfold Sail.match_memory_trigger_before; rewrite sail_sdtrig_disabled; reflexivity)
    Haligned Hsplit Hactive Hwrite) as (tm & Hvirtual & _).
  destruct (sail_rX_bits_runs reject_effects s rs2) as [tx Hread_src].
  pose proof (R_hart_xregs h s Hrel rs2) as Hsrc.
  rewrite <- Hsrc in Hread_src.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hread_src) as Hread.
  destruct (sail_execute_sc_from_address_fault handle ltac:(intros T e [regs memory]; reflexivity)
    aw aq rl rs1 rs2 rd (ST.Virtaddr va) ai (read_xreg h rs2)
    (s, mem) (s, mem) (translated, mem) result tx ti ta tm Hread Hinfo Haddr Hvirtual)
    as [trace Hexecute].
  assert (Hoffset : Sail.with_excinst_offset result (ST.Virtaddr va) = result).
  { exact (scalar_address_trap_offset_at_base (ST.E_SAMO_Access_Fault tt) va
      (ST.register_lookup sail_priv_reg translated) (sail_pc translated)). }
  rewrite Hoffset in Hexecute.
  exists trace. exact Hexecute.
Qed.
