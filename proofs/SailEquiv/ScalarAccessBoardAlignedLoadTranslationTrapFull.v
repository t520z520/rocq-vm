(** * Aligned base LOAD traps from a matched fetch and a direct translation failure *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv RamChunks MemComposition IrqEquivTimerProfile
  IrqEquivUpdateFull SailIrqUpdate IrqEquivSourceMipBridge PmpEquiv Sv39EquivPmpScan Sv39EquivWalkBody
  ScalarAccessBoardBoundary ScalarAccessBoardFetchReplay ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardScalarSetup ScalarAccessBoardSourceWalk ScalarAccessSetupPmm ScalarAccessPaging
  ScalarAccessPointerMask ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation ScalarAccessSv39PageFault ScalarAccessAlignedVirtualLoad
  ScalarAccessAlignedLoadFrameMacro ScalarAccessVirtualTranslationFault ScalarAccessBoardLrScMisaligned
  ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler ScalarAccessActiveLoad
  ScalarAccessRoutedTrapMacro ScalarAccessLoadTrapMacro ScalarAccessSampledNoIrq
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessUpdateMip SailBoardInputs
  ScalarAccessBoardClockProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardMisaProfile
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  FenceEquiv PrivEquiv_MretSretMacro LrScEquiv WfiBoundary
  ScalarAccessBoardReservationProfile ScalarAccessBoardClockSchedule
  ScalarAccessBoardPostlude ScalarAccessBoardSoftwareMip ScalarAccessBoardOrdinaryTrapFinalize
  ScalarAccessBoardAlignedLoadTranslationTrap ScalarAccessLoadRawDecode.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_pte_walk_fault_kind cfg cs eff acc va lvl ppn walk leaf err :
  sv39_ptw cfg cs eff acc va lvl ppn walk leaf err ->
  forall exc, err = Some exc ->
    exc = page_fault_exc acc \/ exc = access_fault_exc acc.
Proof.
  induction 1; intros exc Heq; try discriminate;
    first [solve [inversion Heq; subst; auto] | now apply IHsv39_ptw].
Qed.

Lemma scalar_direct_translation_fault_kind cfg cs tlb priv acc va walk exc :
  translate_addr_direct cfg cs tlb priv acc va walk (TransFault exc) ->
  exc = page_fault_exc acc \/ exc = access_fault_exc acc.
Proof.
  inversion 1; subst; try solve [now left].
  eapply scalar_pte_walk_fault_kind; [eassumption|reflexivity].
Qed.

Theorem scalar_sail_board_aligned_load_translation_trap_full_from_fetch `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) (rs rd : reg_id) tlb ic fetch_bus walk (page : bool) :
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
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := encode_load w signed imm rs rd in
  let exc := if page then ExcLoadPageFault else ExcLoadAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_read := set_icache (set_tlb h tlb) ic in
  let htrap := apply_trap h_read false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  (w = W8 -> signed = true) ->
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_board_fetch_replay sys h fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    R_hart htrap final /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_wfi_boundary htrap final /\
    R_sail_reservation (hart_reservation htrap) final /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys_final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw exc code delegated vec h_read htrap sys_final
    Hwidth [[[Hboundary Hzero] Hmisa] Hreservation] Hwait Hnone Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
    Halign Hsource_data Hwalk Hepc Hsd Hmachine Hvec.
  pose proof (scalar_boundary_hart_related _ _ _ Hboundary) as Hrel.
  pose proof (scalar_boundary_devices_related _ _ _ Hboundary) as Hdev.
  pose proof (scalar_boundary_software_mip _ _ _ Hboundary) as Hsoftware.
  pose proof (scalar_boundary_controls _ _ _ Hboundary) as Hcontrols.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true).
  { rewrite (scalar_board_misa_matches_platform sys h s Hboundary Hmisa). reflexivity. }
  set (s_irq := sail_mip_before_callback s).
  set (sample := sample_retirement_state s_irq).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (t_irq & Hirq & Hirq_rel & Hmip & Hmask).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq))
    (MachineWord.N_to_word 1 1) = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime Hirq_rel HS_irq Hmip Hmask Hnone)
    as (t_dispatch & Hdispatch).
  assert (Hsample_cache : R_scalar_direct_translation_cache (hart_tlb h) sample).
  { apply (scalar_direct_cache_lookup_frame (hart_tlb h) s); [|exact (scalar_boundary_direct_cache _ _ _ Hboundary)].
    unfold sample. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  destruct Hreplay as (Hfetch_ok & _ & Hfetch).
  destruct (Hfetch sample Hsample Hsample_cache (scalar_board_sv39_controls_frame s sample
    (scalar_board_controls_through_irq_sample s) Hcontrols))
    as (Hsource_fetch & Hfetch_bus & fetched & t_fetch & Hsail_fetch & Hfetched & Hfetched_cache & Hfetch_frame).
  unfold raw in Hsource_fetch. rewrite vm_decode_load in Hsource_fetch by exact Hwidth.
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
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  set (ctx := scalar_fault_context true page va (Sail.zeros' 5)).
  destruct (ScalarAccessBoardAlignedLoadTranslationTrap.scalar_aligned_load_translation_fault_access h_read body rom ram w imm rs walk page
    Hbody Hbody_cache (scalar_board_sv39_controls_frame s body Hbody_frame Hcontrols)
    Hpaging Hsatp Hstatus Hlegal HS_body (scalar_board_controls_frame_pmm s body eff Hbody_frame Hpmm)
    Halign Hsource_data Hwalk) as (ti & ta & tread & Hload & Hinfo & Haddress & Hvirtual).
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sample)) (sample, mem) false (sample, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_load_trap_from_virtual board sample mem fetched mem body body mem
    step_no w signed imm rs rd false t_dispatch [] t_fetch ai (ST.Virtaddr va)
    (ST.register_lookup sail_priv_reg body) ctx (sail_pc body) ti ta tread
    Hwidth Hdispatch Hreenter Hsail_fetch Hlanding Hinfo Haddress Hvirtual)
    as (reported & tbody & Hactive & _ & Hoffset).
  assert (Hoffset_zero : Sail.with_excinst_offset
    (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body)) (ST.Virtaddr va) =
    ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body)).
  { change (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
      scalar_address_exception_context (scalar_fault_type true page) va, sail_pc body)) (ST.Virtaddr va) =
      ST.Trap (ST.register_lookup sail_priv_reg body,
        scalar_address_exception_context (scalar_fault_type true page) va, sail_pc body)).
    apply scalar_address_trap_offset_at_base. }
  assert (Hreported : reported = ctx).
  { pose proof (eq_trans Hoffset Hoffset_zero) as Heq. now inversion Heq. }
  subst reported.
  assert (Hbus : bus_txns_step bus (fetch_bus ++ walk) ram ram).
  { exact (bus_txns_step_append bus fetch_bus walk ram ram ram Hfetch_bus Hwalk). }
  pose proof (scalar_source_load_fault_macro cfg translate_addr_direct irqs mtime h ram ram bus
    w imm signed rs rd raw tlb ic tlb fetch_bus walk exc va
    (scalar_boundary_sbuf_empty _ _ _ Hboundary) Hwait Hnone Hsource_fetch Hload Hbus) as Hsource.
  assert (Hwalk_ok : Forall scalar_ram_load_store_success walk).
  { exact (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb priv AccLoad va walk exc ram
      ltac:(lia) Hsource_data Hwalk). }
  assert (Hrequests : scalar_ram_macro_requests board (fetch_bus ++ walk)).
  { eapply scalar_successful_ram_transactions_routable; [apply Forall_app; now split | exact Hbus]. }
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final).
  { exact (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000
      (scalar_sail_board_ram_trace_routes _) sys h htrap
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) ram
      (scalar_boundary_single_hart _ _ _ Hboundary) (scalar_boundary_hart0 _ _ _ Hboundary)
      Hrequests Hsource). }
  assert (Hkind : scalar_address_exception exc (scalar_fault_type true page)).
  { unfold exc. destruct page; constructor. }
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
  pose proof (scalar_board_clock_filters_preserved s body Hbody_frame Hzero) as Hzero_body.
  pose proof (proj1 (scalar_board_clock_filter_bits_clear body
    (if delegated then ST.Supervisor else ST.Machine) Hzero_body)) as Hclock.
  destruct (scalar_sail_board_ordinary_trap_finalize_from_active board sys h h_read s s_irq body
    step_no exc (scalar_fault_type true page) va _ t_irq tbody
    Hkind Hbody Hwait Hbody_devices Hbody_mip Hbody_cache Hbody_frame Hbody_res HS_body
    Hepc Hsd Hmachine Hvec Hclock Hirq (R_hart_active h s_irq Hirq_rel Hwait) Hactive Hschedule)
    as (final & trace & Hsail & Hretired & Hrelated & Hround & Hsaved & Hres).
  exists final, trace. split; [exact Hsource|]. split; [exact Hsail|].
  split; [exact Hretired|]. split; [exact Hrelated|].
  split; [exact Hround|]. split; [exact Hsaved|]. now split.
Qed.

(** A decoded LOAD and the classifier's direct-translation failure suffice
    to select the matching generated trap. *)
Theorem scalar_sail_board_dispatch_raw_aligned_load_translation_trap `{FloatOps}
    sys h s step_no raw w signed rd rs delta tlb ic fetch_bus walk exc :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let va := bv_add (read_xreg h rs) delta in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
  decode32 raw = Some (I_Load w signed rd rs delta) ->
  scalar_board_fetch_replay sys h fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board cfg irqs mtime cs priv eff ram bus va code delegated vec
    Hprofile Hwait Hnone Hop Hdecode Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm
    Halign Htranslate Hwalk Hepc Hsd Hmachine Hvec.
  destruct (scalar_load_raw_decode raw w signed rd rs delta Hop Hdecode)
    as (imm & Hraw & Hdelta & Hwidth).
  subst raw delta.
  assert (Hcause : exists page : bool, exc = if page then ExcLoadPageFault else ExcLoadAccessFault).
  { destruct (scalar_direct_translation_fault_kind cfg cs tlb priv AccLoad va walk exc Htranslate)
      as [Hpage|Haccess].
    - exists true. exact Hpage.
    - exists false. exact Haccess. }
  destruct Hcause as [page ->].
  destruct (scalar_sail_board_aligned_load_translation_trap_full_from_fetch sys h s step_no
    w signed imm rs rd tlb ic fetch_bus walk page Hwidth Hprofile Hwait Hnone Hfetch
    Hpaging Hsatp Hstatus Hlegal Hpmm Halign Htranslate Hwalk Hepc Hsd Hmachine Hvec)
    as (s' & trace & _ & _ & _ & _ & Hround & Hsaved & Hreservation & _).
  eexists _, _, s'. exact (conj Hround (conj Hsaved Hreservation)).
Qed.
