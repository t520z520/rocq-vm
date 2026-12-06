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
  IrqEquivUpdateFull SailIrqUpdate PmpEquiv Sv39EquivPmpScan Sv39EquivWalkBody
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
  FenceEquiv PrivEquiv_MretSretMacro.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_aligned_load_translation_fault_access h s rom ram w (imm : bv 12) rs walk (page : bool) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let exc := if page then ExcLoadPageFault else ExcLoadAccessFault in
  let ctx := scalar_fault_context true page va (Sail.zeros' 5) in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  scalar_board_sv39_controls s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
  exists ti ta tr,
    load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) (hart_tlb h)
      va w walk (LoadFault exc va (hart_tlb h)) /\
    sail_run handle (Sail.default_access_info (ST.Load ST.Data)) (s, mem) ai (s, mem) ti /\
    sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm)
      (ST.Load ST.Data) ai (width_bytes_Z w))
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (s, mem) ta /\
    sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data)
      ai false false false) (s, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s))) (s, mem) tr.
Proof.
  intros board cfg handle mem bus cs priv eff va ai exc ctx Hhart Hcache Hcontrols Hpaging
    Hsatp Hstatus Hlegal HS Hpmm Halign Hsource Hbus.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  destruct (scalar_sail_board_source_translation_fault 0x80000000 0 h s rom ram AccLoad va walk exc
    Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Sv39PermLoad
    (scalar_full_sail_board_pte_pma_denial_reflects 0) Hsource Hbus)
    as (t_walk & context & fault & Hwalking & _ & Hbits & Hva & _ & Hfault & observed & Hshape).
  assert (Hwalk_bits : Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
    Z_to_bv 6 (exception_code (sv39_walk_exception AccLoad fault))).
  { rewrite Hfault. exact Hbits. }
  destruct (scalar_sv39_fault_context_outcome true fault context va Hwalk_bits Hva)
    as [Htag Hcause].
  assert (Htags : scalar_fault_type true (scalar_sv39_is_page_fault fault) = scalar_fault_type true page).
  { unfold exc in Hfault. destruct fault, page; cbn in Hfault |- *;
      first [reflexivity|discriminate Hfault]. }
  assert (Hctx : context = ctx).
  { rewrite Hshape in Htag. change (observed = scalar_fault_type true (scalar_sv39_is_page_fault fault)) in Htag.
    rewrite Hshape, Htag, Htags. destruct page; reflexivity. }
  change (sail_exception_outcome context = HTrap false (exception_code (sv39_walk_exception AccLoad fault)) va)
    in Hcause. rewrite Hfault in Hcause.
  destruct (sail_scalar_access_setup_from_pmm_profile board h s mem false w rs imm Hhart Hstatus
    (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) HS Hpmm)
    as (ti & ta & tp & Hinfo & Haddress & Hactive).
  destruct (scalar_virtual_load_translation_fault_agrees board cfg translate_addr_direct cs priv
    (hart_sbuf h) (hart_tlb h) s mem s mem va w ai walk exc context tp t_walk
    (or_introl Halign) (scalar_virtual_ranges_aligned va w (translation_active cs eff) Halign)
    Hsource Hcause Hactive Hwalking) as (tr & Hload & _ & Hvirtual).
  exists ti, ta, tr. rewrite Hctx in Hvirtual. exact (conj Hload (conj Hinfo (conj Haddress Hvirtual))).
Qed.

Theorem scalar_sail_board_aligned_load_translation_trap_from_fetch `{FloatOps}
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
  R_scalar_board_reachable_profile sys h s ->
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
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys_final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw exc code delegated vec h_read htrap sys_final
    Hwidth [[Hboundary Hzero] Hmisa] Hwait Hnone Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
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
  destruct (scalar_aligned_load_translation_fault_access h_read body rom ram w imm rs walk page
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
  assert (Hbody_priv : ST.register_lookup sail_priv_reg body = sail_privilege_of (hart_priv h_read))
    by exact (R_hart_privilege _ _ Hbody).
  rewrite Hbody_priv in Hactive.
  assert (Hbus : bus_txns_step bus (fetch_bus ++ walk) ram ram).
  { exact (bus_txns_step_append bus fetch_bus walk ram ram ram Hfetch_bus Hwalk). }
  pose proof (scalar_source_load_fault_macro cfg translate_addr_direct irqs mtime h ram ram bus
    w imm signed rs rd raw tlb ic tlb fetch_bus walk exc va
    (scalar_boundary_sbuf_empty _ _ _ Hboundary) Hwait Hnone Hsource_fetch Hload Hbus) as Hsource.
  destruct (scalar_routed_trap_macro_agrees true board step_no false h_read s mem s_irq mem body mem
    page va (Sail.zeros' 5) _ t_irq tbody Hbody Hwait HS_body Hepc Hsd Hmachine Hvec Hirq
    (R_hart_active h s_irq Hirq_rel Hwait) Hactive)
    as (final & trace & Hsail & Hretired & _ & _ & _ & _ & Hfull).
  pose proof (scalar_board_clock_filters_preserved s body Hbody_frame Hzero) as Hzero_body.
  assert (Hrelated : R_hart htrap final).
  { apply Hfull. match goal with |- if ?target then _ else _ => destruct target end;
      exact (proj1 (scalar_board_clock_filter_bits_clear body _ Hzero_body)). }
  assert (Hwalk_ok : Forall scalar_ram_load_store_success walk).
  { exact (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb priv AccLoad va walk exc ram
      ltac:(lia) Hsource_data Hwalk). }
  assert (Hrequests : scalar_ram_macro_requests board (fetch_bus ++ walk)).
  { eapply scalar_successful_ram_transactions_routable; [apply Forall_app; now split | exact Hbus]. }
  exists final, trace. split; [exact Hsource|]. split; [exact Hsail|].
  split; [exact Hretired|]. split; [exact Hrelated|].
  exact (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000
    (scalar_sail_board_ram_trace_routes _) sys h htrap
    (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) ram
    (scalar_boundary_single_hart _ _ _ Hboundary) (scalar_boundary_hart0 _ _ _ Hboundary)
    Hrequests Hsource).
Qed.
