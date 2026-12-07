(** * Exact matched replay of a misaligned STORE failing its first PMP fragment *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart FloatOps Decode.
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
  ScalarAccessStoreMacro ScalarAccessStoreTrapMacro ScalarAccessExecuteStore StoreBuffer IrqEquivActive
  ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetchCoherence.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveStore
  ScalarAccessOrdinaryTrapHandler ScalarAccessTrapHandler ScalarAccessSetupPmm
  ScalarAccessAlignedLoadFrameMacro ScalarAccessSampledNoIrq
  ScalarAccessBoardExactPmaMisalignedRamStorePmpDenial
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize.
From RocqVMProofs.SailEquiv Require SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_misaligned_store_initial_pmp_fault_from_fetch_with_controls `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id)
    tlb ic pa fault final_tlb first fetch_bus walk fetched t_fetch :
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
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let target := scalar_fault_address va pa fault in
  let exc := ExcStoreAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h final_tlb) ic in
  let htrap := apply_trap h_data false code target in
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
  is_aligned va w = false ->
  ((translation_active cs eff = true /\ 0 < first < width /\
      @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second)) \/
   (first = width /\ scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)])) ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat first) = true ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccStore pa (Z.to_nat first) pma_ram_attrs) = Some fault ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) ->
  bus_txns_step bus walk ram ram ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    Forall scalar_ram_load_store_success walk /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code target) (fetch_bus ++ walk)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code target) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw width second
    bytes target exc code delegated vec h_read h_data htrap sys_final Hboundary Hwait Hnone Hfetch_ok Hreplay
    Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign Hplan Hrange Hdenied Hsrc Hwalk Hepc Hsd Hmachine Hvec.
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
    ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & _ & _).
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
  destruct Hbody_controls as [Hbody_pma Hbody_htif Hbody_ukte Hbody_sse Hbody_pbmt].
  destruct (scalar_source_direct_translation_runs_sail board cfg h_read body rom ram AccStore
    va walk pa final_tlb Hbody Hbody_cache Hbody_paging Sv39PermStore
    (fun _ => Hbody_ukte) Hbody_sse Hbody_pbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va body ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 body Hsize Hbody_pma)
      (R_hart_pmp _ _ Hbody) Hlegal Hbody_htif) Hsrc Hwalk)
    as (mid & t_low & Hrun_low & Hmid & Hmid_cache & Hframe_low).
  change (R_hart h_data mid) in Hmid.
  pose proof (scalar_board_controls_through_translation s fetched mid Hfetch_frame Hframe_low) as Hmid_frame.
  assert (Hmid_controls : scalar_exact_board_sv39_controls 0x80000000 mid).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hmid_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (sail_scalar_access_setup_from_pmm_profile board h_read body mem true w rs1 imm
    Hbody Hstatus Hbody_paging HS_body (scalar_board_controls_frame_pmm s body eff Hbody_frame Hpmm))
    as (ti & ta & tp & Hinfo & Haddress & Hactive_paging).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff mid
    (scalar_paging_registers_from_hart h_data mid eff Hmid Hpaging Hsatp))
    as [tpost Hpost].
  assert (Hgva : Sail.access_is_gva ai = false) by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  set (payload := scalar_store_payload w (read_xreg h rs2)).
  pose proof (scalar_store_payload_agrees w (read_xreg h rs2)) as Hpayload.
  fold payload in Hpayload. fold bytes in Hpayload.
  set (exception := ST.E_SAMO_Access_Fault tt).
  assert (Hkind : scalar_address_exception exc exception) by constructor.
  destruct (scalar_exact_board_misaligned_store_initial_pmp_denied
    0x80000000 cs priv tlb final_tlb body mid rom ram va pa fault w first ai payload walk tp t_low tpost
    Hsize Hmisalign Hplan (scalar_exact_board_sv39_pma _ _ Hmid_controls)
    (scalar_exact_board_sv39_htif _ _ Hmid_controls) eq_refl Hgva
    (R_hart_pmp _ _ Hmid) Hlegal Hrange Hdenied Hsrc Hwalk Hactive_paging Hrun_low Hpost)
    as (twrite & Hstore & _ & Hdata_ok & Hvirtual).
  rewrite Hpayload in Hstore.
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sample)) (sample, mem) false (sample, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_store_trap_from_virtual board h sample mem fetched mem body mid mem
    step_no w imm rs1 rs2 false ai (ST.Virtaddr va)
    (ST.register_lookup sail_priv_reg mid) (scalar_address_exception_context exception target)
    (sail_pc mid) t_dispatch [] t_fetch ti ta twrite
    Hdispatch Hreenter Hsail_fetch Hlanding (R_hart_xregs _ _ Hbody) Hinfo Haddress Hvirtual)
    as (reported & tbody & Hactive & _ & Hoffset).
  assert (Hbus : bus_txns_step bus (fetch_bus ++ walk) ram ram).
  { exact (bus_txns_step_append bus fetch_bus walk ram ram ram Hfetch_bus Hwalk). }
  pose proof (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) as Hempty.
  assert (Hsource_store : store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb
    va w bytes walk (StoreFault exc target [] final_tlb)).
  { rewrite Hempty. exact Hstore. }
  assert (Hdata_empty : hart_sbuf h_data = []) by exact Hempty.
  assert (Htrap_empty : hart_sbuf htrap = []).
  { unfold htrap, apply_trap, take_trap. cbn beta zeta. destruct (negb _ && _); exact Hdata_empty. }
  assert (Hdrain : bus_txns_step bus
    (map drain_txn (hart_sbuf (apply_trap (set_sbuf h_data []) false code target))) ram ram).
  { rewrite (set_sbuf_nil_of_empty h_data Hdata_empty).
    change (bus_txns_step bus (map drain_txn (hart_sbuf htrap)) ram ram).
    rewrite Htrap_empty. constructor. }
  pose proof (scalar_source_store_fault_macro cfg translate_addr_direct irqs mtime h ram ram ram bus
    w imm rs1 rs2 raw tlb ic final_tlb fetch_bus walk exc target []
    Hempty Hwait Hnone Hsource_fetch Hsource_store Hbus Hdrain) as Hsource.
  change (set_icache (set_tlb h final_tlb) ic) with h_data in Hsource.
  rewrite (set_sbuf_nil_of_empty h_data Hdata_empty) in Hsource.
  change (apply_trap h_data false (exception_code exc) target) with htrap in Hsource.
  rewrite (set_sbuf_nil_of_empty htrap Htrap_empty), Htrap_empty, app_nil_r in Hsource.
  assert (Hrequests : scalar_ram_macro_requests board (fetch_bus ++ walk)).
  { eapply scalar_successful_ram_transactions_routable; [apply Forall_app; now split | exact Hbus]. }
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final).
  { exact (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000
      (scalar_sail_board_ram_trace_routes _) sys h htrap
      (mkHartMacroObservation (HTrap false code target) (fetch_bus ++ walk)) ram
      (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) (scalar_exact_boundary_hart0 _ _ _ _ Hboundary)
      Hrequests Hsource). }
  assert (Hbody_devices : R_sail_board_devices sys mid).
  { exact (scalar_fetch_data_preserves_board_devices sys s fetched mid Hfetch_frame
      Hframe_low Hdev). }
  assert (Hbody_mip : scalar_mip_software_frame (hart_csr h_data) mid).
  { apply (scalar_software_mip_frame_congr cs _ s_irq mid); [reflexivity|reflexivity| |].
    - unfold sail_mip_raw. rewrite Hframe_low by discriminate.
      unfold body, put_sail_nextpc.
      rewrite register_lookup_set_other by reflexivity.
      rewrite Hfetch_frame by discriminate.
      unfold sample.
      now rewrite sample_retirement_lookup_other by reflexivity.
    - exact (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask). }
  assert (Hbody_res : R_sail_reservation (hart_reservation h_data) mid).
  { unfold R_sail_reservation in *.
    change (ST.register_lookup sail_reservation_addr_reg mid = hart_reservation h).
    rewrite (scalar_board_data_register_frame s fetched mid sail_reservation_addr_reg
      Hfetch_frame Hframe_low) by (reflexivity || discriminate).
    exact Hreservation. }
  assert (HS_mid : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa mid))
    (MachineWord.N_to_word 1 1) = true).
  { change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) mid))
      (MachineWord.N_to_word 1 1) = true).
    now rewrite Hframe_low by discriminate. }
  assert (Hmid_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) mid = Z_to_bv 64 0).
  { rewrite (scalar_board_data_register_frame s fetched mid (ST.R_bitvector_64 ST.mhartid)
      Hfetch_frame Hframe_low) by (reflexivity || discriminate).
    exact Hmhartid. }
  destruct (scalar_exact_board_ordinary_trap_finalize_with_excinst_offset_with_controls
    0x80000000 sys h h_data s s_irq mid step_no exc exception target (ST.Virtaddr va) reported
    _ t_irq tbody Hboundary Hmid_mhartid Hkind Hmid Hwait Hbody_devices Hbody_mip
    Hmid_cache Hmid_frame Hbody_res HS_mid Hepc Hsd Hmachine Hvec Hirq
    (R_hart_active h s_irq Hirq_rel Hwait) Hoffset Hactive Hschedule)
    as (final & trace & Hsail & Hobserved & Hround & Hfinal & Hfinal_controls).
  exists final, trace.
  exact (conj Hdata_ok (conj Hsource (conj Hsail (conj Hobserved (conj Hround (conj Hfinal Hfinal_controls)))))).
Qed.

Theorem scalar_exact_board_misaligned_store_initial_pmp_fault_from_fetch `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id)
    tlb ic pa fault final_tlb first fetch_bus walk fetched t_fetch :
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
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let target := scalar_fault_address va pa fault in
  let exc := ExcStoreAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_data := set_icache (set_tlb h final_tlb) ic in
  let htrap := apply_trap h_data false code target in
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
  is_aligned va w = false ->
  ((translation_active cs eff = true /\ 0 < first < width /\
      @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second)) \/
   (first = width /\ scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)])) ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat first) = true ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccStore pa (Z.to_nat first) pma_ram_attrs) = Some fault ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) ->
  bus_txns_step bus walk ram ram ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    Forall scalar_ram_load_store_success walk /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code target) (fetch_bus ++ walk)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code target) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw width second
    bytes target exc code delegated vec h_read h_data htrap sys_final Hboundary Hwait Hnone Hfetch_ok Hreplay
    Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign Hplan Hrange Hdenied Hsrc Hwalk Hepc Hsd Hmachine Hvec.
  destruct (scalar_exact_board_misaligned_store_initial_pmp_fault_from_fetch_with_controls
    sys h s step_no w imm rs1 rs2 tlb ic pa fault final_tlb first fetch_bus walk fetched t_fetch
    Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
    Hmisalign Hplan Hrange Hdenied Hsrc Hwalk Hepc Hsd Hmachine Hvec)
    as (final & trace & Hdata_ok & Hsource & Hsail & Hobserved & Hround & Hfinal & _).
  exists final, trace.
  exact (conj Hdata_ok (conj Hsource (conj Hsail (conj Hobserved (conj Hround Hfinal))))).
Qed.
