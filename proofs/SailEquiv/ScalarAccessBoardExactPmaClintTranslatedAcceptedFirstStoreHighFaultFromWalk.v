(** * A committed CLINT low word followed by a high-page translation fault *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan Sv39EquivWalkRun
  SailIrqUpdate FenceEquiv PCBridge ClockBridge MemComposition ScalarAccessPaging
  ScalarPagingProfilePreservation SatpModePreservation ScalarAccessExecuteStore
  ScalarAccessVirtualWrite ScalarAccessDirectTranslationCache ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaStoreTranslationContext
  ScalarAccessBoardSourceTranslationFault ScalarAccessSourceRamTrace
  ScalarAccessBoardRamRoute ScalarAccessSourceBoardMacro BoardMmioTrace ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaTimerOutcome ClintEquiv_Profile
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreFromWalk
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreHighTranslationFault.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_clint_translated_accepted_first_store_high_fault_from_walks
    h sys s va pa second walk_low walk_high tlb_mid exc (source : word64) :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let payload := le_bytes_to_word64 (firstn 4 (firstn 4 (word_to_le_bytes W8 source))) in
  let txn := (BusStore pa W4 payload, BusOk (Z_to_bv 64 0)) in
  let written := ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstStoreBridge.scalar_clint_accepted_low_written
    sys payload in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa tlb_mid) ->
  scalar_uniform_width pa 4%nat = W4 ->
  scalar_clint_window pa 4 ->
  ~ scalar_clint_native_register_rejected pa W4 ->
  pmp_check (csr_pmp cs) eff pa W4 AccStore = true ->
  translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high (TransFault exc) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk_low (sys_ram sys) (sys_ram sys) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk_high (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  R_hart h s -> R_clint_hart_zero (sys_clint sys) s ->
  R_scalar_direct_translation_cache tlb s ->
  hart_scalar_paging_profile h -> hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists translated mid ttrans_low ttrans_high trace exception,
    let ctx := scalar_address_exception_context exception (fst second) in
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (pmp_sail_priv eff))
      (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans_low /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr (fst second)) (ST.Store ST.Data) (pmp_sail_priv eff))
      (mid, mem) (Values.Err (ctx, tt)) (mid, mem) ttrans_high /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_low = walk_low /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) ttrans_high = walk_high /\
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) 8 (scalar_store_payload W8 source)
      (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg mid, ctx, sail_pc mid)))
      (mid, mem) trace /\
    scalar_address_exception exc exception /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 (word_to_le_bytes W8 source)
      (walk_low ++ txn :: walk_high) (StoreFault exc (fst second) [] tlb_mid) /\
    bus_txns_step bus (walk_low ++ txn :: walk_high) sys written /\
    scalar_exact_board_timer_effect sys txn written /\
    board_mmio_trace board (walk_low ++ txn :: walk_high) = [txn] /\
    R_hart (set_tlb h tlb_mid) mid /\
    R_scalar_direct_translation_cache tlb_mid mid /\
    R_clint_hart_zero (sys_clint written) mid /\
    (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
      ST.register_lookup r mid = ST.register_lookup r s).
Proof.
  intros cs priv tlb eff mem ai payload txn written Hva Hactive Hplan Hlow Hwidth Hwindow
    Haccept Hallow Hhigh Hram_low Hram_high Hsingle Hhart Hclint Hcache Hpaging Hsatp
    Hcontrols Hid Hlegal.
  destruct (scalar_exact_board_clint_translated_accepted_first_store_from_walk
    va pa second source h s tlb_mid walk_low sys Hplan Hlow Hram_low Hsingle Hwidth Hwindow
    Haccept Hallow Hhart Hclint Hcache Hpaging Hsatp Hcontrols Hid Hlegal)
    as (translated & mid & ttrans_low & tlow & Htranslate_low & Hptw_low & Hrun_low
      & Hroute_low & Heffect & Hprojection_low & Hmid & Hcache_mid & Hclint_mid & Hframe).
  assert (Hcontrols_mid : scalar_exact_board_sv39_controls 0x80000000 mid).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hframe;
    unfold scalar_exact_board_sv39_control_registers in Hin;
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; discriminate. }
  destruct (scalar_exact_board_store_translation_fault_context
    (set_tlb h tlb_mid) mid (sys_rom sys) (sys_ram sys) (fst second) walk_high exc
    Hmid Hcache_mid Hcontrols_mid Hpaging Hsatp Hlegal Hhigh Hram_high)
    as (exception & ttrans_high & Hkind & Htranslate_high & Hptw_high).
  set (ctx := scalar_address_exception_context exception (fst second)).
  destruct (sail_clint_translated_high_store_translation_fault (fst second) ai
    (scalar_virtual_store_piece 8 (scalar_store_payload W8 source) 4 4)
    mid mid mem mem ctx ttrans_high Htranslate_high) as (thigh & Hrun_high).
  destruct (scalar_paged_w8_first_four_split va second Hplan) as (Hsplit & Hsecond).
  pose proof (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  rewrite Hactive in Hpage.
  assert (Hpriv : exists trace,
      sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
        (s, mem) (ST.register_lookup sail_priv_reg s) (s, mem) trace).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpriv as (tpriv & Hpriv).
  assert (Hrun : sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) 8
    (scalar_store_payload W8 source) (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg mid, ctx, sail_pc mid)))
    (mid, mem) (tpriv ++ tpage ++ tlow ++ thigh)).
  { eapply (sail_vmem_write_addr_two_fragments handle ltac:(intros T e [regs memory]; reflexivity)
      (ST.Virtaddr va) W8 ai 4 (scalar_store_payload W8 source) (s, mem) (mid, mem)
      (mid, mem) (ST.register_lookup sail_priv_reg s) _ tpriv tpage tlow thigh).
    - split; reflexivity.
    - exact Hpriv.
    - apply MemComposition.memory_trigger_before_disabled.
    - reflexivity.
    - exact Hsplit.
    - exact Hpage.
    - exact Hrun_low.
    - rewrite Hsecond in Hrun_high. exact Hrun_high. }
  pose proof (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb_mid priv
    AccStore (fst second) walk_high exc (sys_ram sys) ltac:(lia) Hhigh Hram_high) as Hsuccess.
  pose proof (scalar_successful_ram_transactions_routable board walk_high (sys_ram sys)
    (sys_ram sys) Hsuccess Hram_high) as Hrequests.
  assert (Hsupport_written : scalar_source_single_hart written) by exact Hsingle.
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 walk_high written (sys_ram sys)
    Hsupport_written Hrequests Hram_high) as Hroute_high.
  replace (scalar_source_board_ram written (sys_ram sys)) with written in Hroute_high by reflexivity.
  assert (Hhigh_range : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) walk_high).
  { eapply Forall_impl; [|exact Hrequests]. intros req Hreq. exact (proj1 Hreq). }
  pose proof (sail_board_ram_traffic_projects_empty 0x80000000 walk_high Hhigh_range) as Hhigh_mmio.
  assert (Hprojection : board_mmio_trace board (walk_low ++ txn :: walk_high) = [txn]).
  { replace (walk_low ++ txn :: walk_high) with ((walk_low ++ [txn]) ++ walk_high)
      by (rewrite <- app_assoc; reflexivity).
    change (board_mmio_trace board walk_high = []) in Hhigh_mmio.
    change (board_mmio_trace board (walk_low ++ [txn]) = [txn]) in Hprojection_low.
    rewrite (board_mmio_trace_app board (walk_low ++ [txn]) walk_high).
    now rewrite Hprojection_low, Hhigh_mmio. }
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb_mid va pa AccStore
    walk_low sys Hsingle Hlow Hram_low) as Hwalk_low.
  destruct (scalar_exact_board_clint_translated_accepted_first_store_high_translation_fault
    cs priv tlb va second walk_low pa tlb_mid walk_high exc sys sys written source
    Hva Hactive Hplan Hlow Hwalk_low Hwidth Hwindow Haccept Hallow Hhigh Hroute_high)
    as (_ & Hsource & Hroute).
  exists translated, mid, ttrans_low, ttrans_high, (tpriv ++ tpage ++ tlow ++ thigh), exception.
  refine (conj Htranslate_low (conj Htranslate_high (conj Hptw_low (conj Hptw_high
    (conj Hrun (conj Hkind _)))))).
  exact (conj Hsource (conj Hroute (conj Heffect (conj Hprojection
    (conj Hmid (conj Hcache_mid (conj Hclint_mid Hframe))))))).
Qed.
