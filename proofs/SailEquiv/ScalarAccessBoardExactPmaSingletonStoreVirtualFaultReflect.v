(** * Reflect an actual singleton STORE translation fault *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv ClockBridge PCBridge
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv BoundaryOutcomeAgreement
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan Sv39EquivWalkRun ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaStoreTranslationFaultReflect ScalarAccessBoardExactPmaSplitStoreVirtualFaultReflect
  ScalarAccessBoardExactPmaStoreSetupInversion ScalarAccessVirtualWriteErrorInversion
  ScalarAccessVirtualWriteInversion ScalarAccessVirtualTranslationFault
  ScalarAccessPointerMask ScalarMstatusModePreservation MemComposition.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_singleton_store_virtual_translation_fault_reflects
    ram_size h s rom ram rs (imm : mword 12) w
    (data : mword (8 * width_bytes_Z w)) outcome final trace :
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
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let width := width_bytes_Z w in
  let bytes := bv_to_little_endian width 8 (bv_unsigned data) in
  let paged := translation_active cs eff in
  let reg := ST.R_Privilege ST.cur_privilege in
  0 < ram_size <= 0x80000000 ->
  scalar_virtual_ranges paged va w = [(va, width_bytes w)] ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls ram_size s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  sail_run handle (Sail.vmem_write (ST.Regidx rs) (Sail.sign_extend' 64 imm)
    width data (ST.Store ST.Data) false false false)
    (s, mem) (Values.Err outcome) final trace ->
  exists error t_info t_addr t_write tpre tpaging t_fragment,
    sail_run handle (Sail.default_access_info (ST.Store ST.Data))
      (s, mem) ai (s, mem) t_info /\
    sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm)
      (ST.Store ST.Data) ai width) (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (s, mem) t_addr /\
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err error) final t_write /\
    outcome = Sail.with_excinst_offset error (ST.Virtaddr va) /\
    trace = t_info ++ t_addr ++ t_write /\
    sail_run handle (ST.Defs.read_reg reg) (s, mem) (ST.register_lookup reg s) (s, mem) tpre /\
    sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) (s, mem) paged (s, mem) tpaging /\
    sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) width data
      (ST.Store ST.Data) ai false false false) (s, mem) (Values.Err error) final t_fragment /\
    t_write = tpre ++ tpaging ++ t_fragment /\
    ((exists reported context exc walk t_translate t_trap,
      translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransFault exc) /\
      store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes walk
        (StoreFault exc va [] (hart_tlb h)) /\
      bus_txns_step bus walk ram ram /\
      final = (s, mem) /\
      outcome = ST.Trap (ST.register_lookup sail_priv_reg s, reported, sail_pc s) /\
      sail_exception_outcome reported = HTrap false (exception_code exc) va /\
      sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
        (s, mem) (Values.Err (context, tt)) (s, mem) t_translate /\
      sail_run handle (Sail.trap context) (s, mem) error (s, mem) t_trap /\
      t_fragment = t_translate ++ t_trap /\
      Sv39EquivWalkRun.ptw_read_txns base size t_translate = walk) \/
     (exists pa pbmt translated t_translate,
      sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
        (s, mem) (Values.Ok (pa, pbmt, tt)) translated t_translate)).
Proof.
  intros board cfg handle base size bus cs priv eff mem ai va width bytes paged reg
    Hsize Hranges Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hstatus Hpmm Hactual.
  assert (Hno_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs ram']. reflexivity. }
  destruct (sail_vmem_write_error_inversion handle Hno_extra _ _ _ _ _ _ _ _ Hactual)
    as (actual_info & configured & t_info & Hinfo &
      [(address_error & t_addr & Haddr & _)
      | (actual_va & addressed & error & t_addr & t_write & Haddr & Hwrite & Hresult & Htrace)]).
  - destruct (sail_exact_board_store_setup_inversion ram_size h s mem w rs imm
      actual_info (ST.Ext_DataAddr_Error address_error) configured final t_info t_addr
      Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr) as (_ & _ & Himpossible & _).
    discriminate Himpossible.
  - destruct (sail_exact_board_store_setup_inversion ram_size h s mem w rs imm
      actual_info (ST.Ext_DataAddr_OK actual_va) configured addressed t_info t_addr
      Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr)
      as (Hai & Hconfigured & Hvalue & Haddressed & tpaging & Hpage).
    injection Hvalue as Hvalue. subst actual_info actual_va configured addressed.
    destruct (ScalarAccessVirtualTranslationFault.scalar_single_virtual_fragment va paged w Hranges)
      as (first & second & Hsplit & Hsingle).
    set (current := ST.register_lookup reg s).
    assert (Hpre : exists tr, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) tr).
    { eexists. econstructor; [reflexivity|constructor]. }
    destruct Hpre as [tpre Hpre].
    destruct (sail_vmem_write_addr_single_fragment_inversion
      board (ST.Virtaddr va) w ai data (Values.Err error) (s, mem) final
      current paged first second tpre tpaging t_write Hpre
      ltac:(apply MemComposition.memory_trigger_before_disabled)
      eq_refl Hsplit Hsingle Hpage Hwrite) as (t_fragment & Hfragment & Hfragment_trace).
    exists error, t_info, t_addr, t_write, tpre, tpaging, t_fragment.
    split; [exact Hinfo|]. split; [exact Haddr|]. split; [exact Hwrite|].
    split; [exact Hresult|]. split; [exact Htrace|]. split; [exact Hpre|].
    split; [exact Hpage|]. split; [exact Hfragment|]. split; [exact Hfragment_trace|].
    change (sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va)
      (Z.of_nat (width_bytes w)) data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err error) final t_fragment) in Hfragment.
    destruct (scalar_exact_board_translated_store_error_reflects_translation ram_size h s rom ram va
      (width_bytes w) ai data error final t_fragment Hsize Hhart Hcache Hpaging Hsatp
      Hcontrols Hlegal eq_refl Hfragment)
      as [(context & exc & walk & t_translate & t_trap & Htranslate & Htrap & Hfragment_split
        & Hend & Hinner & Hlabel & Hsource & Hbus & Hprojection & _)
        | (pa & pbmt & translated & t_translate & Htranslated)].
    + left.
      pose proof (ScalarAccessVirtualTranslationFault.scalar_store_translation_fault_source
        translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes walk exc
        (or_intror eq_refl) Hranges Hsource) as Hstore.
      destruct (ScalarAccessBoardExactPmaSplitStoreVirtualFaultReflect.scalar_split_store_reported_trap
        (ST.register_lookup sail_priv_reg s) context (sail_pc s) va)
        as (reported & Hreported & Hsame).
      exists reported, context, exc, walk, t_translate, t_trap.
      split; [exact Hsource|]. split; [exact Hstore|]. split; [exact Hbus|]. split; [exact Hend|].
      split; [now rewrite Hresult, Hinner|]. split; [now rewrite Hsame|].
      split; [exact Htranslate|]. split; [exact Htrap|]. exact (conj Hfragment_split Hprojection).
    + right. now exists pa, pbmt, translated, t_translate.
Qed.
