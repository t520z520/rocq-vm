(** * Exact-PMA board traps from aligned scalar data translation faults *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv RamChunks MemComposition StoreBuffer IrqEquivTimerProfile
  IrqEquivUpdateFull SailIrqUpdate IrqEquivSourceMipBridge PmpEquiv Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun
  ScalarAccessBoardBoundary ScalarAccessBoardFetchReplay ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardScalarSetup ScalarAccessBoardSourceWalk ScalarAccessSetupPmm ScalarAccessPaging
  ScalarAccessPointerMask ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation ScalarAccessSv39PageFault ScalarAccessAlignedVirtualLoad
  ScalarAccessAlignedLoadFrameMacro ScalarAccessVirtualTranslationFault ScalarAccessBoardLrScMisaligned
  ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler ScalarAccessExecuteStore ScalarAccessActiveStore
  ScalarAccessRoutedTrapMacro ScalarAccessStoreTrapMacro ScalarAccessSampledNoIrq
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessUpdateMip SailBoardInputs
  ScalarAccessBoardClockProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardMisaProfile
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  FenceEquiv PrivEquiv_MretSretMacro LrScEquiv WfiBoundary
  ScalarAccessBoardReservationProfile ScalarAccessBoardClockSchedule
  ScalarAccessBoardPostlude ScalarAccessBoardSoftwareMip ScalarAccessBoardOrdinaryTrapFinalize
  ScalarAccessStoreRawDecode ScalarAccessSourceTranslationFault
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaAlignedLoadPmpTrap ScalarAccessBoardBoundaryComposition
  IrqEquivSourceMipBridge ScalarAccessActiveLoad ScalarAccessLoadTrapMacro.

Import ListNotations.
Open Scope Z_scope.

(** Pair both data opcodes with the exact PTE permission and RAM policies. *)
Local Lemma scalar_exact_board_data_translation_fault h s rom ram access va walk exc :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv access in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sv39_permission_access access (pmp_sail_access access) ->
  translate_addr_direct cfg cs (hart_tlb h) priv access va walk (TransFault exc) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  exists tr context fault,
    sail_run (sail_scalar_physical_effects board)
      (Sail.translateAddr (ST.Virtaddr va) (pmp_sail_access access) (pmp_sail_priv eff))
      (s, mem) (Values.Err (context, tt)) (s, mem) tr /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) tr = walk /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code exc) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false /\
    sv39_walk_exception access fault = exc /\
    (exists exception, context = Sail.make_exception_context exception va false None).
Proof.
  intros board cfg cs priv eff mem Hrel Hcache [Htable Hhtif Hukte Hsse Hpbmt]
    Hpaging Hsatp Hlegal Haccess Hsource Hbus.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_pte_pma_regions 0x80000000 0 s Hsize Htable) as Hregions.
  apply (scalar_source_direct_translation_fault_runs_sail board cfg h s rom ram access va walk exc
    Hrel Hcache (scalar_paging_registers_from_hart h s eff Hrel Hpaging Hsatp)
    Haccess (fun _ => Hukte) Hsse Hpbmt).
  - exact (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va s ram Hregions
      (R_hart_pmp _ _ Hrel) Hlegal Hhtif).
  - exact (scalar_exact_board_pte_denials_paired 0x80000000 0 cs va s ram Hregions
      (R_hart_pmp _ _ Hrel) Hlegal).
  - exact Hsource.
  - exact (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs (hart_tlb h)
      priv access va walk exc ram Hsize Hsource Hbus).
  - exact Hbus.
Qed.

Local Lemma scalar_exact_aligned_load_translation_fault_access h s rom ram w (imm : bv 12) rs walk (page : bool) :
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
  scalar_exact_board_sv39_controls 0x80000000 s ->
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
  destruct (scalar_exact_board_data_translation_fault h s rom ram AccLoad va walk exc
    Hhart Hcache Hcontrols Hpaging Hsatp Hlegal Sv39PermLoad Hsource Hbus)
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

Local Lemma scalar_exact_aligned_store_translation_fault_access h s rom ram w (imm : bv 12) rs1 rs2 walk (page : bool) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let source := read_xreg h rs2 in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let exc := if page then ExcStorePageFault else ExcStoreAccessFault in
  let ctx := scalar_fault_context false page va (Sail.zeros' 5) in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
  exists ti ta tr,
    store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) (hart_tlb h)
      va w (word_to_le_bytes w source) walk (StoreFault exc va (hart_sbuf h) (hart_tlb h)) /\
    sail_run handle (Sail.default_access_info (ST.Store ST.Data)) (s, mem) ai (s, mem) ti /\
    sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm)
      (ST.Store ST.Data) ai (width_bytes_Z w))
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (s, mem) ta /\
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w)
      (scalar_store_payload w source) (ST.Store ST.Data) ai false false false) (s, mem)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s))) (s, mem) tr.
Proof.
  intros board cfg handle mem bus cs priv eff va source ai exc ctx Hhart Hcache Hcontrols Hpaging
    Hsatp Hstatus Hlegal HS Hpmm Halign Hsource Hbus.
  destruct (scalar_exact_board_data_translation_fault h s rom ram AccStore va walk exc
    Hhart Hcache Hcontrols Hpaging Hsatp Hlegal Sv39PermStore Hsource Hbus)
    as (t_walk & context & fault & Hwalking & _ & Hbits & Hva & _ & Hfault & observed & Hshape).
  assert (Hwalk_bits : Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
    Z_to_bv 6 (exception_code (sv39_walk_exception AccStore fault))).
  { rewrite Hfault. exact Hbits. }
  destruct (scalar_sv39_fault_context_outcome false fault context va Hwalk_bits Hva)
    as [Htag Hcause].
  assert (Htags : scalar_fault_type false (scalar_sv39_is_page_fault fault) = scalar_fault_type false page).
  { unfold exc in Hfault. destruct fault, page; cbn in Hfault |- *;
      first [reflexivity|discriminate Hfault]. }
  assert (Hctx : context = ctx).
  { rewrite Hshape in Htag. change (observed = scalar_fault_type false (scalar_sv39_is_page_fault fault)) in Htag.
    rewrite Hshape, Htag, Htags. destruct page; reflexivity. }
  change (sail_exception_outcome context = HTrap false (exception_code (sv39_walk_exception AccStore fault)) va)
    in Hcause. rewrite Hfault in Hcause.
  destruct (sail_scalar_access_setup_from_pmm_profile board h s mem true w rs1 imm Hhart Hstatus
    (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp) HS Hpmm)
    as (ti & ta & tp & Hinfo & Haddress & Hactive).
  destruct (scalar_virtual_store_translation_fault_agrees board cfg translate_addr_direct cs priv
    (hart_sbuf h) (hart_tlb h) s mem s mem va w (scalar_store_payload w source) ai
    (word_to_le_bytes w source) walk exc context tp t_walk
    (or_introl Halign) (scalar_virtual_ranges_aligned va w (translation_active cs eff) Halign)
    Hsource Hcause Hactive Hwalking) as (tr & Hstore & _ & Hvirtual).
  exists ti, ta, tr. rewrite Hctx in Hvirtual. exact (conj Hstore (conj Hinfo (conj Haddress Hvirtual))).
Qed.

Theorem scalar_exact_board_aligned_load_translation_trap_from_fetch `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) (rs rd : reg_id) tlb ic fetch_bus walk (page : bool) fetched t_fetch :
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
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw exc code delegated vec h_read htrap sys_final
    Hwidth Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
    Halign Hsource_data Hwalk Hepc Hsd Hmachine Hvec.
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
  assert (Hbody_controls : scalar_exact_board_sv39_controls 0x80000000 body).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hbody_frame. unfold scalar_exact_board_sv39_control_registers in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; simpl; tauto. }
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  set (ctx := scalar_fault_context true page va (Sail.zeros' 5)).
  destruct (scalar_exact_aligned_load_translation_fault_access h_read body rom ram w imm rs walk page
    Hbody Hbody_cache Hbody_controls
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
    (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary) Hwait Hnone Hsource_fetch Hload Hbus) as Hsource.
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
      (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) (scalar_exact_boundary_hart0 _ _ _ _ Hboundary)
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
  assert (Hbody_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0).
  { rewrite (scalar_board_data_register_frame s fetched body (ST.R_bitvector_64 ST.mhartid)
      Hfetch_frame ltac:(intros; reflexivity)) by (reflexivity || discriminate).
    exact Hmhartid. }
  destruct (scalar_exact_board_ordinary_trap_finalize_from_active 0x80000000 sys h h_read s s_irq body
    step_no exc (scalar_fault_type true page) va _ t_irq tbody Hboundary Hbody_mhartid
    Hkind Hbody Hwait Hbody_devices Hbody_mip Hbody_cache Hbody_frame Hbody_res HS_body
    Hepc Hsd Hmachine Hvec Hirq (R_hart_active h s_irq Hirq_rel Hwait) Hactive Hschedule)
    as (final & trace & Hsail & Hretired & Hround & Hfinal).
  exists final, trace. exact (conj Hsource (conj Hsail (conj Hretired (conj Hround Hfinal)))).
Qed.

Theorem scalar_exact_board_aligned_store_translation_trap_from_fetch `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id) tlb ic fetch_bus walk (page : bool) fetched t_fetch :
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
  let exc := if page then ExcStorePageFault else ExcStoreAccessFault in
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
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc) ->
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
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw exc code delegated vec h_read htrap sys_final
    Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
    Halign Hsource_data Hwalk Hepc Hsd Hmachine Hvec.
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
  assert (Hbody_controls : scalar_exact_board_sv39_controls 0x80000000 body).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hbody_frame. unfold scalar_exact_board_sv39_control_registers in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; simpl; tauto. }
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  set (ctx := scalar_fault_context false page va (Sail.zeros' 5)).
  assert (Hempty : hart_sbuf h = []) by exact (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary).
  assert (Hh_read_empty : set_sbuf h_read [] = h_read).
  { unfold h_read, set_sbuf, set_icache, set_tlb. destruct h. cbn in Hempty. subst. reflexivity. }
  destruct (scalar_exact_aligned_store_translation_fault_access h_read body rom ram w imm rs1 rs2 walk page
    Hbody Hbody_cache Hbody_controls
    Hpaging Hsatp Hstatus Hlegal HS_body (scalar_board_controls_frame_pmm s body eff Hbody_frame Hpmm)
    Halign Hsource_data Hwalk) as (ti & ta & twrite & Hstore & Hinfo & Haddress & Hvirtual).
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sample)) (sample, mem) false (sample, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  destruct (sail_run_hart_active_scalar_store_trap_from_virtual board h_read sample mem fetched mem body body mem
    step_no w imm rs1 rs2 false ai (ST.Virtaddr va)
    (ST.register_lookup sail_priv_reg body) ctx (sail_pc body) t_dispatch [] t_fetch ti ta twrite
    Hdispatch Hreenter Hsail_fetch Hlanding (R_hart_xregs _ _ Hbody) Hinfo Haddress Hvirtual)
    as (reported & tbody & Hactive & _ & Hoffset).
  assert (Hoffset_zero : Sail.with_excinst_offset
    (ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body)) (ST.Virtaddr va) =
    ST.Trap (ST.register_lookup sail_priv_reg body, ctx, sail_pc body)).
  { change (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
      scalar_address_exception_context (scalar_fault_type false page) va, sail_pc body)) (ST.Virtaddr va) =
      ST.Trap (ST.register_lookup sail_priv_reg body,
        scalar_address_exception_context (scalar_fault_type false page) va, sail_pc body)).
    apply scalar_address_trap_offset_at_base. }
  assert (Hreported : reported = ctx).
  { pose proof (eq_trans Hoffset Hoffset_zero) as Heq. now inversion Heq. }
  subst reported.
  assert (Hbus : bus_txns_step bus (fetch_bus ++ walk) ram ram).
  { exact (bus_txns_step_append bus fetch_bus walk ram ram ram Hfetch_bus Hwalk). }
  assert (Hhtrap_sbuf : hart_sbuf htrap = []).
  { unfold htrap, apply_trap, take_trap. cbn beta zeta. destruct (negb _ && _); exact Hempty. }
  assert (Hhtrap_empty : set_sbuf htrap [] = htrap).
  { unfold set_sbuf. destruct htrap. cbn in Hhtrap_sbuf. subst. reflexivity. }
  assert (Hdrain : bus_txns_step bus (map drain_txn (hart_sbuf htrap)) ram ram).
  { rewrite Hhtrap_sbuf. constructor. }
  assert (Hstore' : store_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h)
    tlb va w (word_to_le_bytes w (read_xreg h rs2)) walk (StoreFault exc va [] tlb)).
  { change (hart_sbuf h_read) with (hart_sbuf h) in Hstore. rewrite Hempty in Hstore.
    rewrite Hempty. exact Hstore. }
  assert (Hdrain_nil : bus_txns_step bus (map drain_txn (hart_sbuf (apply_trap (set_sbuf h_read []) false code va))) ram ram).
  { rewrite Hh_read_empty. exact Hdrain. }
  pose proof (scalar_source_store_fault_macro cfg translate_addr_direct irqs mtime h ram ram ram bus
    w imm rs1 rs2 raw tlb ic tlb fetch_bus walk exc va []
    Hempty Hwait Hnone Hsource_fetch Hstore' Hbus Hdrain_nil) as Hsource.
  change (set_icache (set_tlb h tlb) ic) with h_read in Hsource.
  rewrite Hh_read_empty in Hsource.
  change (apply_trap h_read false (exception_code exc) va) with htrap in Hsource.
  rewrite Hhtrap_empty, Hhtrap_sbuf, app_nil_r in Hsource.
  assert (Hwalk_ok : Forall scalar_ram_load_store_success walk).
  { exact (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb priv AccStore va walk exc ram
      ltac:(lia) Hsource_data Hwalk). }
  assert (Hrequests : scalar_ram_macro_requests board (fetch_bus ++ walk)).
  { eapply scalar_successful_ram_transactions_routable; [apply Forall_app; now split | exact Hbus]. }
  assert (Hschedule : clos_refl_trans SysState
    (fun before after => sys_step board before EvSilent after) sys sys_final).
  { exact (scalar_sail_board_source_macro_realizes_sys_steps 0x80000000
      (scalar_sail_board_ram_trace_routes _) sys h htrap
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) ram
      (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) (scalar_exact_boundary_hart0 _ _ _ _ Hboundary)
      Hrequests Hsource). }
  assert (Hkind : scalar_address_exception exc (scalar_fault_type false page)).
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
  assert (Hbody_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0).
  { rewrite (scalar_board_data_register_frame s fetched body (ST.R_bitvector_64 ST.mhartid)
      Hfetch_frame ltac:(intros; reflexivity)) by (reflexivity || discriminate).
    exact Hmhartid. }
  destruct (scalar_exact_board_ordinary_trap_finalize_from_active 0x80000000 sys h h_read s s_irq body
    step_no exc (scalar_fault_type false page) va _ t_irq tbody Hboundary Hbody_mhartid
    Hkind Hbody Hwait Hbody_devices Hbody_mip Hbody_cache Hbody_frame Hbody_res HS_body
    Hepc Hsd Hmachine Hvec Hirq (R_hart_active h s_irq Hirq_rel Hwait) Hactive Hschedule)
    as (final & trace & Hsail & Hretired & Hround & Hfinal).
  exists final, trace. exact (conj Hsource (conj Hsail (conj Hretired (conj Hround Hfinal)))).
Qed.
