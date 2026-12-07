(** * Reflect translation faults from the actual virtual STORE wrapper *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv ClockBridge PCBridge FenceEquiv
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv BoundaryOutcomeAgreement
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaStoreTranslationFaultReflect ScalarAccessBoardExactPmaSplitStoreWriteReflect
  ScalarAccessBoardExactPmaRamRange ScalarAccessBoardExactPmaTwoFragmentRamStoreFault
  ScalarAccessVirtualWrite ScalarAccessVirtualWriteSplitInversion ScalarAccessWriteRangeSource
  ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad ScalarAccessMisalignedRam
  MemComposition RamChunks ScalarAccessBoardExactPmaSplitStoreTranslationFaultReflect
  ScalarAccessBoardExactPmaStoreSetupInversion ScalarAccessVirtualWriteErrorInversion
  ScalarAccessPointerMask ScalarMstatusModePreservation.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_split_store_reported_trap priv context pc va :
  exists reported,
    Sail.with_excinst_offset (ST.Trap (priv, context, pc)) (ST.Virtaddr va) =
      ST.Trap (priv, reported, pc) /\
    sail_exception_outcome reported = sail_exception_outcome context.
Proof. destruct context. cbn [Sail.with_excinst_offset]. eexists. split; reflexivity. Qed.

Theorem scalar_exact_board_split_store_virtual_translation_fault_reflects_with_low_success_route
    ram_size h s rom ram rs (imm : mword 12) w first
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
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let low_piece := scalar_virtual_store_piece width data 0 first in
  let high_piece := scalar_virtual_store_piece width data first second in
  let len_low := Z.to_nat first in
  let bytes := bv_to_little_endian width 8 (bv_unsigned data) in
  let low_bytes := firstn len_low bytes in
  let reg := ST.R_Privilege ST.cur_privilege in
  0 < ram_size <= 0x80000000 ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls ram_size s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  (forall reported low_final low_trace,
    sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
      (ST.Store ST.Data) ai false false false) (s, mem) (Values.Ok reported) low_final low_trace ->
    forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.vmem_write (ST.Regidx rs) (Sail.sign_extend' 64 imm)
    width data (ST.Store ST.Data) false false false)
    (s, mem) (Values.Err outcome) final trace ->
  exists error t_info t_addr t_write tpre tpaging,
    sail_run handle (Sail.default_access_info (ST.Store ST.Data))
      (s, mem) ai (s, mem) t_info /\
    sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm)
      (ST.Store ST.Data) ai width) (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (s, mem) t_addr /\
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err error) final t_write /\
    outcome = Sail.with_excinst_offset error (ST.Virtaddr va) /\
    trace = t_info ++ t_addr ++ t_write /\
    sail_run handle (ST.Defs.read_reg reg) (s, mem) (ST.register_lookup reg s) (s, mem) tpre /\
    sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) (s, mem) true (s, mem) tpaging /\
    ((exists reported exc walk tlow,
        translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransFault exc) /\
        store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes walk
          (StoreFault exc va [] (hart_tlb h)) /\
        bus_txns_step bus walk ram ram /\
        final = (s, mem) /\
        outcome = ST.Trap (ST.register_lookup sail_priv_reg s, reported, sail_pc s) /\
        sail_exception_outcome reported = HTrap false (exception_code exc) va /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
          (ST.Store ST.Data) ai false false false) (s, mem) (Values.Err error) final tlow /\
        t_write = tpre ++ tpaging ++ tlow) \/
     (exists pa_low mid_regs mid_tlb reported exc walk_low walk_high tlow thigh,
        let mid_ram := mem_write_bytes ram pa_low low_bytes in
        let mid_mem := mkSailPhysicalMemory rom mid_ram in
        let low_drain := scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) in
        let txns := walk_low ++ low_drain ++ walk_high in
        translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
        bus_txns_step bus walk_low ram ram /\
        bus_txns_step bus low_drain ram mid_ram /\
        translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransFault exc) /\
        bus_txns_step bus walk_high mid_ram mid_ram /\
        store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes txns
          (StoreFault exc va_high [] mid_tlb) /\
        bus_txns_step bus txns ram mid_ram /\
        final = (mid_regs, mid_mem) /\
        outcome = ST.Trap (ST.register_lookup sail_priv_reg mid_regs, reported, sail_pc mid_regs) /\
        sail_exception_outcome reported = HTrap false (exception_code exc) va_high /\
        R_hart (set_tlb h mid_tlb) mid_regs /\
        R_scalar_direct_translation_cache mid_tlb mid_regs /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r mid_regs = ST.register_lookup r s) /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
          (ST.Store ST.Data) ai false false false) (s, mem) (Values.Ok true) (mid_regs, mid_mem) tlow /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va_high) second high_piece
          (ST.Store ST.Data) ai false false false)
          (mid_regs, mid_mem) (Values.Err error) final thigh /\
        t_write = tpre ++ tpaging ++ tlow ++ thigh) \/
     (exists pa pbmt translated t_translate tlow,
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
          (ST.Store ST.Data) ai false false false) (s, mem) (Values.Err error) final tlow /\
        sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
          (s, mem) (Values.Ok (pa, pbmt, tt)) translated t_translate /\
        t_write = tpre ++ tpaging ++ tlow) \/
     (exists pa_low mid_regs mid_tlb walk_low tlow pa pbmt translated t_translate thigh,
        let mid_ram := mem_write_bytes ram pa_low low_bytes in
        let mid_mem := mkSailPhysicalMemory rom mid_ram in
        translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
        bus_txns_step bus walk_low ram ram /\
        bus_txns_step bus (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)) ram mid_ram /\
        R_hart (set_tlb h mid_tlb) mid_regs /\
        R_scalar_direct_translation_cache mid_tlb mid_regs /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r mid_regs = ST.register_lookup r s) /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
          (ST.Store ST.Data) ai false false false) (s, mem) (Values.Ok true) (mid_regs, mid_mem) tlow /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va_high) second high_piece
          (ST.Store ST.Data) ai false false false)
          (mid_regs, mid_mem) (Values.Err error) final thigh /\
        sail_run handle (Sail.translateAddr (ST.Virtaddr va_high) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
          (mid_regs, mid_mem) (Values.Ok (pa, pbmt, tt)) translated t_translate /\
        t_write = tpre ++ tpaging ++ tlow ++ thigh)).
Proof.
  intros board cfg handle base size bus cs priv eff mem ai va width second va_high low_piece high_piece
    len_low bytes low_bytes reg Hsize Hbounds Hsplit Hactive Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Hstatus Hpmm Hroute Hactual.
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
      as (Hai & Hconfigured & Hvalue & Haddressed & _).
    injection Hvalue as Hvalue. subst actual_info actual_va configured addressed.
    destruct (scalar_exact_board_split_store_translation_fault_reflects_with_low_success_route ram_size h s rom ram
      va w ai first data error final t_write Hsize Hbounds Hsplit Hactive Hhart Hcache Hpaging Hsatp
      Hcontrols Hlegal eq_refl Hroute Hwrite) as (tpre & tpaging & Hpre & Hpage & Hcases).
    exists error, t_info, t_addr, t_write, tpre, tpaging.
    split; [exact Hinfo|]. split; [exact Haddr|]. split; [exact Hwrite|].
    split; [exact Hresult|]. split; [exact Htrace|]. split; [exact Hpre|]. split; [exact Hpage|].
    destruct Hcases as [Hlow | [Hhigh | Hphysical]].
    + left.
      destruct Hlow as (context & exc & walk & tlow & Htrans & Hsource & Hbus & Hend
        & Hinner & Hlabel & Hlow_run & Hlow_trace).
      destruct (scalar_split_store_reported_trap (ST.register_lookup sail_priv_reg s)
        context (sail_pc s) va) as (reported & Hreported & Hlabel_same).
      exists reported, exc, walk, tlow.
      split; [exact Htrans|]. split; [exact Hsource|]. split; [exact Hbus|]. split; [exact Hend|].
      split; [now rewrite Hresult, Hinner|]. split; [now rewrite Hlabel_same|].
      exact (conj Hlow_run Hlow_trace).
    + right. left.
      destruct Hhigh as (pa_low & mid_regs & mid_tlb & context & exc & walk_low & walk_high
        & tlow & thigh & Htrans_low & Hbus_low & Hdrain & Htrans_high & Hbus_high & Hsource & Hbus
        & Hend & Hinner & Hlabel & Hmid_rel & Hmid_cache & Hframe & Hlow_run & Hhigh_run & Hhigh_trace).
      destruct (scalar_split_store_reported_trap (ST.register_lookup sail_priv_reg mid_regs)
        context (sail_pc mid_regs) va) as (reported & Hreported & Hlabel_same).
      exists pa_low, mid_regs, mid_tlb, reported, exc, walk_low, walk_high, tlow, thigh.
      split; [exact Htrans_low|]. split; [exact Hbus_low|]. split; [exact Hdrain|].
      split; [exact Htrans_high|]. split; [exact Hbus_high|]. split; [exact Hsource|].
      split; [exact Hbus|]. split; [exact Hend|]. split; [now rewrite Hresult, Hinner|].
      split; [now rewrite Hlabel_same|]. split; [exact Hmid_rel|]. split; [exact Hmid_cache|].
      split; [exact Hframe|]. exact (conj Hlow_run (conj Hhigh_run Hhigh_trace)).
    + exact (or_intror (or_intror Hphysical)).
Qed.

Theorem scalar_exact_board_split_store_virtual_translation_fault_reflects
    ram_size h s rom ram rs (imm : mword 12) w first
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
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let low_piece := scalar_virtual_store_piece width data 0 first in
  let high_piece := scalar_virtual_store_piece width data first second in
  let len_low := Z.to_nat first in
  let bytes := bv_to_little_endian width 8 (bv_unsigned data) in
  let low_bytes := firstn len_low bytes in
  let reg := ST.R_Privilege ST.cur_privilege in
  0 < ram_size <= 0x80000000 ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls ram_size s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.vmem_write (ST.Regidx rs) (Sail.sign_extend' 64 imm)
    width data (ST.Store ST.Data) false false false)
    (s, mem) (Values.Err outcome) final trace ->
  exists error t_info t_addr t_write tpre tpaging,
    sail_run handle (Sail.default_access_info (ST.Store ST.Data))
      (s, mem) ai (s, mem) t_info /\
    sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm)
      (ST.Store ST.Data) ai width) (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (s, mem) t_addr /\
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err error) final t_write /\
    outcome = Sail.with_excinst_offset error (ST.Virtaddr va) /\
    trace = t_info ++ t_addr ++ t_write /\
    sail_run handle (ST.Defs.read_reg reg) (s, mem) (ST.register_lookup reg s) (s, mem) tpre /\
    sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) (s, mem) true (s, mem) tpaging /\
    ((exists reported exc walk tlow,
        translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransFault exc) /\
        store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes walk
          (StoreFault exc va [] (hart_tlb h)) /\
        bus_txns_step bus walk ram ram /\
        final = (s, mem) /\
        outcome = ST.Trap (ST.register_lookup sail_priv_reg s, reported, sail_pc s) /\
        sail_exception_outcome reported = HTrap false (exception_code exc) va /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
          (ST.Store ST.Data) ai false false false) (s, mem) (Values.Err error) final tlow /\
        t_write = tpre ++ tpaging ++ tlow) \/
     (exists pa_low mid_regs mid_tlb reported exc walk_low walk_high tlow thigh,
        let mid_ram := mem_write_bytes ram pa_low low_bytes in
        let mid_mem := mkSailPhysicalMemory rom mid_ram in
        let low_drain := scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) in
        let txns := walk_low ++ low_drain ++ walk_high in
        translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
        bus_txns_step bus walk_low ram ram /\
        bus_txns_step bus low_drain ram mid_ram /\
        translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransFault exc) /\
        bus_txns_step bus walk_high mid_ram mid_ram /\
        store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes txns
          (StoreFault exc va_high [] mid_tlb) /\
        bus_txns_step bus txns ram mid_ram /\
        final = (mid_regs, mid_mem) /\
        outcome = ST.Trap (ST.register_lookup sail_priv_reg mid_regs, reported, sail_pc mid_regs) /\
        sail_exception_outcome reported = HTrap false (exception_code exc) va_high /\
        R_hart (set_tlb h mid_tlb) mid_regs /\
        R_scalar_direct_translation_cache mid_tlb mid_regs /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r mid_regs = ST.register_lookup r s) /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
          (ST.Store ST.Data) ai false false false) (s, mem) (Values.Ok true) (mid_regs, mid_mem) tlow /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va_high) second high_piece
          (ST.Store ST.Data) ai false false false)
          (mid_regs, mid_mem) (Values.Err error) final thigh /\
        t_write = tpre ++ tpaging ++ tlow ++ thigh) \/
     (exists pa pbmt translated t_translate tlow,
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
          (ST.Store ST.Data) ai false false false) (s, mem) (Values.Err error) final tlow /\
        sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
          (s, mem) (Values.Ok (pa, pbmt, tt)) translated t_translate /\
        t_write = tpre ++ tpaging ++ tlow) \/
     (exists pa_low mid_regs mid_tlb walk_low tlow pa pbmt translated t_translate thigh,
        let mid_ram := mem_write_bytes ram pa_low low_bytes in
        let mid_mem := mkSailPhysicalMemory rom mid_ram in
        translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
        bus_txns_step bus walk_low ram ram /\
        bus_txns_step bus (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)) ram mid_ram /\
        R_hart (set_tlb h mid_tlb) mid_regs /\
        R_scalar_direct_translation_cache mid_tlb mid_regs /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r mid_regs = ST.register_lookup r s) /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
          (ST.Store ST.Data) ai false false false) (s, mem) (Values.Ok true) (mid_regs, mid_mem) tlow /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va_high) second high_piece
          (ST.Store ST.Data) ai false false false)
          (mid_regs, mid_mem) (Values.Err error) final thigh /\
        sail_run handle (Sail.translateAddr (ST.Virtaddr va_high) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
          (mid_regs, mid_mem) (Values.Ok (pa, pbmt, tt)) translated t_translate /\
        t_write = tpre ++ tpaging ++ tlow ++ thigh)).
Proof.
  intros board cfg handle base size bus cs priv eff mem ai va width second va_high low_piece high_piece
    len_low bytes low_bytes reg Hsize Hbounds Hsplit Hactive Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Hstatus Hpmm Hroute Hactual.
  exact (scalar_exact_board_split_store_virtual_translation_fault_reflects_with_low_success_route
    ram_size h s rom ram rs imm w first data outcome final trace Hsize Hbounds Hsplit Hactive
    Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hstatus Hpmm (fun _ _ _ _ => Hroute) Hactual).
Qed.
