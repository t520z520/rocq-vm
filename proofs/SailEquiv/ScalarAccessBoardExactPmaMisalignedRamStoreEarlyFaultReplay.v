(** * Matched replay of a misaligned STORE faulting before its first write *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv RamChunks XRegBridge IrqEquivTimerProfile PmpEquiv Sv39EquivPmpScan
  MemComposition ScalarAccessPointerMask ScalarAccessPaging ScalarMstatusModePreservation
  ScalarAccessBoardScalarSetup ScalarAccessAlignedRange
  ScalarAccessUpdateMip SailBoardInputs IrqEquivUpdateFull IrqEquivSourceMipBridge
  FenceEquiv ICacheBoundary ScalarAccessTranslatedAlignment ScalarAccessSourceTranslation
  ScalarAccessBoardSourceWalk ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessBoardControls ScalarAccessBoardSoftwareMip ScalarAccessBoardTranslationProfile
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardMisaProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardReservationProfile
  ScalarAccessBoardPostlude ScalarAccessLoadState TryStepSuccess PrivEquiv_MretSretMacro
  LrScEquiv WfiBoundary ScalarPagingProfilePreservation SatpModePreservation Sv39EquivWalkBody
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaTwoFragmentRamLoadMacro
  ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetchCoherence.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveLoad
  ScalarAccessOrdinaryTrapHandler ScalarAccessTrapHandler ScalarAccessLoadTrapMacro ScalarAccessSetupPmm
  ScalarAccessAlignedLoadFrameMacro ScalarAccessSampledNoIrq
  ScalarAccessVirtualTranslationFault ScalarAccessVirtualSplitStoreLowFault ScalarAccessSv39PageFault
  ScalarAccessActiveStore ScalarAccessExecuteStore ScalarAccessStoreTrapMacro StoreBuffer IrqEquivActive
  ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize
  ScalarAccessBoardExactPmaMisalignedRamLoadRound ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessLoadRawDecode ScalarAccessDecodedDataOpcode
  ScalarAccessGeometry MacroSchedule.
From RocqVMProofs.SailEquiv Require SailIrqUpdate SailPostlude ScalarAccessBoardExactPmaDataTranslationTrap.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_misaligned_store_initial_translation_fault_from_fetch_with_controls `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id)
    tlb ic first exc fetch_bus walk fetched t_fetch :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let raw := encode_store w imm rs1 rs2 in
  let width := width_bytes_Z w in
  let second := width - first in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let htrap := apply_trap h_read false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  Forall scalar_ram_load_store_success fetch_bus ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  ((0 < first < width /\
    @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second)) \/
   scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]) ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    Forall scalar_ram_load_store_success walk /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw width second
    code delegated vec h_read htrap sys_final Hboundary Hwait Hnone Hfetch_ok Hreplay
    Hpaging Hsatp Hstatus Hlegal Hpmm Hplan Htranslation_active Htranslation Hwalk
    Hepc Hsd Hmachine Hvec.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hrel.
  pose proof (scalar_exact_boundary_devices _ _ _ _ Hboundary) as Hdev.
  pose proof (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) as Hsoftware.
  pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hcontrols.
  pose proof (scalar_exact_boundary_reservation _ _ _ _ Hboundary) as Hreservation.
  pose proof (scalar_exact_boundary_mhartid _ _ _ _ Hboundary) as Hmhartid.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_reg.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true).
  { rewrite Hmisa_reg. reflexivity. }
  set (s_irq := sail_mip_before_callback s).
  set (sample := sample_retirement_state s_irq).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (t_irq & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq))
    (MachineWord.N_to_word 1 1) = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime Hirq_rel HS_irq Hmip Hmask Hnone)
    as (t_dispatch & Hdispatch).
  destruct Hreplay as (Hsource_fetch & Hfetch_bus & _ & Hsail_fetch & Hfetched & Hfetched_cache & Hfetch_frame).
  unfold raw in Hsource_fetch. rewrite vm_decode_store in Hsource_fetch.
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  destruct (scalar_fetch_data_hart_frame h s_irq fetched body tlb ic Hirq_rel Hfetch_frame
    ltac:(intros; reflexivity)) as (Hbody_origin & Hlanding & Hbody & _ & _).
  assert (Hbody_cache : R_scalar_direct_translation_cache tlb body).
  { apply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  pose proof (scalar_board_controls_through_translation s fetched body Hfetch_frame
    ltac:(reflexivity)) as Hbody_frame.
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) body))
      (MachineWord.N_to_word 1 1) = true).
    rewrite (scalar_board_data_register_frame s fetched body (ST.R_bitvector_64 ST.misa) Hfetch_frame
      ltac:(reflexivity)) by (reflexivity || discriminate). exact HS. }
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_paging_registers_from_hart h_read body eff Hbody Hpaging Hsatp) as Hbody_paging.
  assert (Hbody_controls : scalar_exact_board_sv39_controls 0x80000000 body).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hbody_frame. unfold scalar_exact_board_sv39_control_registers in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; simpl; tauto. }
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (sail_scalar_access_setup_from_pmm_profile board h_read body mem true w rs1 imm
    Hbody Hstatus Hbody_paging HS_body (scalar_board_controls_frame_pmm s body eff Hbody_frame Hpmm))
    as (ti & ta & tp & Hinfo & Haddress & Hactive_paging).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (body, mem) (translation_active cs eff) (body, mem) tp) in Hactive_paging.
  rewrite Htranslation_active in Hactive_paging.
  destruct (ScalarAccessBoardExactPmaDataTranslationTrap.scalar_exact_board_data_translation_fault
    h_read body rom ram AccStore va walk exc Hbody Hbody_cache Hbody_controls
    Hpaging Hsatp Hlegal Sv39PermStore Htranslation Hwalk)
    as (t_walk & context & fault & Hrun_walk & _ & Hbits & Hva & _ & Hfault & tag & Hctx).
  assert (Hwalk_bits : Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
    Z_to_bv 6 (exception_code (sv39_walk_exception AccStore fault))).
  { rewrite Hfault. exact Hbits. }
  destruct (scalar_sv39_fault_context_outcome false fault context va Hwalk_bits Hva) as [Htag _].
  rewrite Hctx in Htag.
  change (tag = scalar_fault_type false (scalar_sv39_is_page_fault fault)) in Htag.
  set (exception := scalar_fault_type false (scalar_sv39_is_page_fault fault)).
  assert (Hkind : scalar_address_exception exc exception).
  { rewrite <- Hfault. unfold exception. destruct fault; constructor. }
  rewrite Hctx, Htag in Hrun_walk. fold exception in Hrun_walk.
  set (payload := scalar_store_payload w (read_xreg h rs2)).
  set (bytes := word_to_le_bytes w (read_xreg h rs2)).
  set (ctx := scalar_address_exception_context exception va).
  pose proof (scalar_address_exception_outcome exc exception va Hkind) as Houtcome.
  assert (Hdata : exists t_write,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk (StoreFault exc va [] tlb) /\
    sail_exception_outcome ctx = HTrap false code va /\
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) width payload (ST.Store ST.Data) ai false false false)
      (body, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body)))
      (body, mem) t_write).
  { destruct Hplan as [(Hfirst & Hsplit) | Hsingle].
    - exact (scalar_virtual_split_store_low_translation_fault_agrees board cfg cs priv tlb body body
        rom ram va w first ai payload bytes exc ctx walk tp t_walk eq_refl Hfirst
        Htranslation_active Hsplit Htranslation Houtcome Hactive_paging Hrun_walk).
    - eapply scalar_virtual_store_translation_fault_agrees with (paging_trace := tp) (walk_trace := t_walk).
      + now right.
      + exact Hsingle.
      + exact Htranslation.
      + exact Houtcome.
      + change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
          (body, mem) (translation_active cs eff) (body, mem) tp).
        rewrite Htranslation_active. exact Hactive_paging.
      + exact Hrun_walk. }
  destruct Hdata as (t_write & Hstore & _ & Hvirtual).
  assert (Hdata_ok : Forall scalar_ram_load_store_success walk).
  { exact (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb priv
      AccStore va walk exc ram Hsize Htranslation Hwalk). }
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sample)) (sample, mem) false (sample, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_store_trap_from_virtual board h sample mem fetched mem body body mem
    step_no w imm rs1 rs2 false ai (ST.Virtaddr va)
    (ST.register_lookup sail_priv_reg body) ctx (sail_pc body) t_dispatch [] t_fetch ti ta t_write
    Hdispatch Hreenter Hsail_fetch Hlanding (R_hart_xregs _ _ Hbody_origin) Hinfo Haddress Hvirtual)
    as (reported & tbody & Hactive & _ & Hoffset).
  assert (Hbus : bus_txns_step bus (fetch_bus ++ walk) ram ram).
  { exact (bus_txns_step_append bus fetch_bus walk ram ram ram Hfetch_bus Hwalk). }
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  assert (Hsource_store : store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb
    va w bytes walk (StoreFault exc va [] tlb)).
  { rewrite Hempty. exact Hstore. }
  assert (Hdata_empty : hart_sbuf h_read = []) by exact Hempty.
  assert (Htrap_empty : hart_sbuf htrap = []).
  { unfold htrap, apply_trap, take_trap. cbn beta zeta. destruct (negb _ && _); exact Hdata_empty. }
  assert (Hdrain : bus_txns_step bus
    (map drain_txn (hart_sbuf (apply_trap (set_sbuf h_read []) false code va))) ram ram).
  { rewrite (set_sbuf_nil_of_empty h_read Hdata_empty).
    change (bus_txns_step bus (map drain_txn (hart_sbuf htrap)) ram ram).
    rewrite Htrap_empty. constructor. }
  pose proof (scalar_source_store_fault_macro cfg translate_addr_direct irqs mtime h ram ram ram bus
    w imm rs1 rs2 raw tlb ic tlb fetch_bus walk exc va []
    Hempty Hwait Hnone Hsource_fetch Hsource_store Hbus Hdrain) as Hsource.
  change (set_icache (set_tlb h tlb) ic) with h_read in Hsource.
  rewrite (set_sbuf_nil_of_empty h_read Hdata_empty) in Hsource.
  change (apply_trap h_read false (exception_code exc) va) with htrap in Hsource.
  rewrite (set_sbuf_nil_of_empty htrap Htrap_empty), Htrap_empty, app_nil_r in Hsource.
  assert (Hrequests : scalar_ram_macro_requests board (fetch_bus ++ walk)).
  { eapply scalar_successful_ram_transactions_routable; [apply Forall_app; now split | exact Hbus]. }
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final).
  { exact (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000
      (scalar_sail_board_ram_trace_routes _) sys h htrap
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) ram
      (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) (scalar_exact_boundary_hart0 _ _ _ _ Hboundary)
      Hrequests Hsource). }
  assert (Hbody_devices : R_sail_board_devices sys body).
  { exact (scalar_fetch_data_preserves_board_devices sys s fetched body Hfetch_frame
      ltac:(intros; reflexivity) Hdev). }
  assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_read) body).
  { apply (scalar_software_mip_frame_congr cs _ s_irq body); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw, body, put_sail_nextpc.
      rewrite register_lookup_set_other by reflexivity.
      rewrite Hfetch_frame by discriminate.
      unfold sample.
      now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hbody_res : R_sail_reservation (hart_reservation h_read) body).
  { unfold R_sail_reservation in *.
    change (ST.register_lookup sail_reservation_addr_reg body = hart_reservation h).
    rewrite (scalar_board_data_register_frame s fetched body sail_reservation_addr_reg
      Hfetch_frame ltac:(intros; reflexivity)) by (reflexivity || discriminate).
    exact Hreservation. }
  assert (Hbody_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0).
  { rewrite (scalar_board_data_register_frame s fetched body (ST.R_bitvector_64 ST.mhartid)
      Hfetch_frame ltac:(intros; reflexivity)) by (reflexivity || discriminate).
    exact Hmhartid. }
  destruct (scalar_exact_board_ordinary_trap_finalize_with_excinst_offset_with_controls
    0x80000000 sys h h_read s s_irq body step_no exc exception va (ST.Virtaddr va) reported
    _ t_irq tbody Hboundary Hbody_mhartid Hkind Hbody Hwait Hbody_devices Hbody_mip
    Hbody_cache Hbody_frame Hbody_res HS_body Hepc Hsd Hmachine Hvec Hirq
    (R_hart_active h s_irq Hirq_rel Hwait) Hoffset Hactive Hschedule)
    as (final & trace & Hsail & Hobserved & Hround & Hfinal & Hfinal_controls).
  exists final, trace.
  exact (conj Hdata_ok (conj Hsource (conj Hsail (conj Hobserved (conj Hround (conj Hfinal Hfinal_controls)))))).
Qed.

Theorem scalar_exact_board_misaligned_store_initial_translation_fault_from_fetch `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id)
    tlb ic first exc fetch_bus walk fetched t_fetch :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let raw := encode_store w imm rs1 rs2 in
  let width := width_bytes_Z w in
  let second := width - first in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let htrap := apply_trap h_read false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  Forall scalar_ram_load_store_success fetch_bus ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  ((0 < first < width /\
    @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second)) \/
   scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]) ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    Forall scalar_ram_load_store_success walk /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw width second
    code delegated vec h_read htrap sys_final Hboundary Hwait Hnone Hfetch_ok Hreplay
    Hpaging Hsatp Hstatus Hlegal Hpmm Hplan Htranslation_active Htranslation Hwalk
    Hepc Hsd Hmachine Hvec.
  destruct (scalar_exact_board_misaligned_store_initial_translation_fault_from_fetch_with_controls
    sys h s step_no w imm rs1 rs2 tlb ic first exc fetch_bus walk fetched t_fetch
    Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm Hplan
    Htranslation_active Htranslation Hwalk Hepc Hsd Hmachine Hvec)
    as (final & trace & Hdata_ok & Hsource & Hsail & Hobserved & Hround & Hfinal & _).
  exists final, trace.
  exact (conj Hdata_ok (conj Hsource (conj Hsail (conj Hobserved (conj Hround Hfinal))))).
Qed.
