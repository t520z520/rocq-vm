(** * Exact-PMA board rounds for Bare W8 CLINT timer reads *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPostlude
  PCBridge ClockBridge FenceEquiv SailIrqUpdate SailBoardInputs HartStateEquiv ClintEquiv_Profile
  SailScalarPhysicalBus SailPhysicalBus SeqMacroOutcome TryStepSuccess XRegBridge
  IrqEquivTimerProfile IrqEquivSourceMipBridge IrqEquivUpdateFull SigEquiv BoundaryOutcomeAgreement
  ScalarAccessSourceBoardMacro ScalarMstatusModePreservation
  ScalarAccessPaging ScalarAccessPointerMask Sv39EquivPmpScan
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessDeviceLoadMacro
  ScalarAccessBoardMtimecmpRead ScalarAccessBoardMtimecmpFromFetch ScalarAccessBoardClintMacroSchedule BoardMmioTrace
  ScalarAccessFetchDataFrame ScalarAccessCounterGates
  ScalarAccessSampledNoIrq ScalarAccessBoardClintCheckedRead ScalarAccessBoardSoftwareMip
  ScalarAccessBoardControls ScalarAccessBoardPostlude ScalarAccessBoardCachePostlude
  ScalarAccessDirectTranslationCache ScalarAccessBoardTranslationProfile
  ScalarAccessUpdateMip ScalarAccessLoadState ScalarAccessBoardScalarSetup MisaPreservation
  MemComposition RamChunks ScalarPagingProfilePreservation SatpModePreservation LrScEquiv
  PmpEquiv ScalarAccessPmpScan SailScalarPhysicalBusEmbed ScalarAccessPmaRangeComposition ScalarAccessSetupPmm
  ScalarAccessBareTranslation ScalarAccessVirtualRead ScalarAccessBoardBareMtimeReadable
  ScalarAccessBoardBareMtimeLoadMacro WfiBoundary ICacheBoundary ScalarAccessLoadRawDecode
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardSourceFetchTotal ScalarAccessSourceRamTrace ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile ScalarAccessBoardInitialBare
  MacroSchedule ScalarAccessBoardExactPmaFetchFaultSchedule.

Import ListNotations.
Open Scope Z_scope.

Inductive scalar_board_clint_timer_register :=
| ScalarClintMtime
| ScalarClintMtimecmp0.

Definition scalar_board_clint_timer_address (timer : scalar_board_clint_timer_register) : paddr :=
  match timer with
  | ScalarClintMtime => Z_to_bv 64 0x0200BFF8
  | ScalarClintMtimecmp0 => scalar_board_mtimecmp0_addr
  end.

Definition scalar_board_clint_timer_value timer (st : ClintState) : word64 :=
  match timer with
  | ScalarClintMtime => clint_mtime st
  | ScalarClintMtimecmp0 => clint_get_mtimecmp st 0
  end.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma scalar_exact_board_timer_pma timer s mem :
  let pa := scalar_board_clint_timer_address timer in
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions 0x80000000 ->
  forall priv, exists trace,
    sail_run handle
      (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv (ST.Physaddr pa) 8 false)
      (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) trace.
Proof.
  intros pa Htable priv.
  assert (Hpma : pma_check_range cfg pa 8 AccLoad false false = Some pma_mmio_attrs).
  { destruct timer; reflexivity. }
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true).
  { destruct timer; reflexivity. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s false pa 8
    ltac:(lia) Htable ltac:(lia)) as (tpma & Hrun).
  change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa 8 AccLoad false false = Some pma_mmio_attrs) in Hpma.
  cbv beta iota zeta in Hrun. rewrite Hpma, Halign in Hrun.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hrun) as Hphysical.
  exists (tpma ++ []). unfold Sail.check_pma_with_pmp_priority.
  eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hphysical|].
  constructor.
Qed.

Local Lemma scalar_exact_board_bare_timer_virtual_read `{FloatOps}
    timer sys h s rs (imm : mword 12) :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let pa := scalar_board_clint_timer_address timer in
  let value := scalar_board_clint_timer_value timer (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  bv_add (read_xreg h rs) (sext64 imm) = pa ->
  eff = PrivM ->
  R_hart h s ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions 0x80000000 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W8 AccLoad = true ->
  exists info_trace address_trace read_trace,
    sail_run handle (Sail.default_access_info (ST.Load ST.Data))
      (s, mem) ai (s, mem) info_trace /\
    sail_run handle
      (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm) (ST.Load ST.Data) ai 8)
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr pa)) (s, mem) address_trace /\
    sail_run handle (Sail.vmem_read_addr (ST.Virtaddr pa) 8 (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok value) (s, mem) read_trace.
Proof.
  intros cs eff ai pa value mem Hva Hmachine Hhart Hstatus Hpaging HS Hpmm Hhartid Hclint
    Htable Hlegal Hallow.
  destruct (sail_scalar_access_setup_from_pmm_profile board h s mem false W8 rs imm
    Hhart Hstatus Hpaging HS Hpmm) as (ti & ta & tactive & Hinfo & Haddress & Hactive).
  rewrite Hva in Haddress.
  assert (Hinact : translation_active cs eff = false) by (rewrite Hmachine; reflexivity).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) (translation_active cs eff) (s, mem) tactive) in Hactive.
  rewrite Hinact in Hactive.
  destruct (sail_scalar_translate_bare board cs eff pa (ST.Load ST.Data) s mem
    Hpaging Hinact eq_refl) as (ttranslation & Htranslate).
  destruct (scalar_exact_board_timer_pma timer s mem Htable (pmp_sail_priv eff))
    as (tpma & Hpma).
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa 8 eff AccLoad (R_hart_pmp _ _ Hhart) Hlegal ltac:(unfold bv_modulus; lia))
    as (tpmp & Hpmp).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff pa W8 AccLoad))
    (s, mem) tpmp) in Hpmp.
  rewrite Hallow in Hpmp.
  assert (Htranslation_read : exists tvalue, sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr pa) 8 (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok (ST.Physaddr pa, value)) (s, mem) tvalue).
  { destruct timer.
    - destruct (scalar_sail_board_bare_mtime_within_mmio_readable board s mem Hhartid) as [tmmio Hmmio].
      destruct (sail_board_clint_mtime_translate_and_read_value board (sys_clint sys)
        s mem (pmp_sail_priv eff) ttranslation _ tpma tpmp tmmio Hhartid Hclint
        Htranslate Hpma Hpmp Hmmio) as (tread & Hread).
      exists (ttranslation ++ tread). exact Hread.
    - destruct (scalar_sail_board_mtimecmp0_within_mmio_readable board s mem Hhartid) as [tmmio Hmmio].
      destruct (scalar_sail_board_mtimecmp0_translate_and_read_value board (sys_clint sys)
        s mem (pmp_sail_priv eff) ttranslation _ tpma tpmp tmmio Hhartid Hclint
        Htranslate Hpma Hpmp Hmmio) as (tread & Hread).
      exists (ttranslation ++ tread). exact Hread. }
  destruct Htranslation_read as (tvalue & Hvalue).
  set (priv := ST.register_lookup (ST.R_Privilege ST.cur_privilege) s).
  assert (Hpriv : exists trace, sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
      (s, mem) priv (s, mem) trace).
  { unfold priv. eexists. eapply SailRunNext; [reflexivity|constructor]. }
  destruct Hpriv as (tpriv & Hpriv).
  destruct (sail_vmem_read_addr_single_fragment handle
    ltac:(intros T e [regs physical]; reflexivity) (ST.Virtaddr pa) W8 ai (ST.Physaddr pa) value
    (s, mem) (s, mem) priv priv false 8 0 tpriv tactive tvalue tpriv Hpriv
    ltac:(unfold Sail.match_memory_trigger_before; rewrite sail_sdtrig_disabled; reflexivity)
    ltac:(reflexivity) ltac:(destruct timer; reflexivity) ltac:(reflexivity) Hactive Hvalue Hpriv
    ltac:(unfold Sail.match_memory_trigger_after; rewrite sail_sdtrig_disabled; reflexivity))
    as (trace & Hread & _).
  exists ti, ta, trace. exact (conj Hinfo (conj Haddress Hread)).
Qed.

Theorem scalar_exact_board_timer_load_from_matched_fetch_with_controls `{FloatOps}
    timer sys h s step_no (imm : mword 12) (rs rd : reg_id) tlb ic fetch_bus fetched tf :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let addr := scalar_board_clint_timer_address timer in
  let raw := encode_load W8 true imm rs rd in
  let h_read := set_icache (set_tlb h tlb) ic in
  let timer_data := scalar_board_clint_timer_value timer (sys_clint sys) in
  let bytes := word_to_le_bytes W8 timer_data in
  let value := le_bytes_to_sext64 W8 bytes in
  let h_write := write_xreg h_read rd value in
  let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  let txn := (BusLoad addr W8 RData, BusOk timer_data) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) ram fetch_bus
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched tf ->
  icache_byte_matches_ram ram (hart_icache h) ->
  bv_add (read_xreg h rs) (sext64 imm) = addr ->
  eff = PrivM ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff addr W8 AccLoad = true ->
  exists final trace,
    board_mmio_trace board (fetch_bus ++ [txn]) = [txn] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (bus_route_step board (MasterHart 0)) h sys
      (mkHartMacroObservation HRetired (fetch_bus ++ [txn])) h_final sys /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final) /\
    scalar_board_controls_preserved s final.
Proof.
  intros irqs mtime ram mem s_irq sampled cs eff addr raw h_read timer_data bytes value h_write
    h_final sys_final txn Hboundary Hwait Hnone Hmatch Hcoherent Hva Hmachine Hstatus Hprofile
    Hsatp Hpmm0 Hlegal Hallow.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_reg.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware
    Hwait_rel Hreservation Hzero Hmisa Hhartid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true).
  { rewrite Hmisa_reg. reflexivity. }
  destruct Hmatch as (Hsource_fetch & Hfetch_bus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_bus _ Hsource_fetch Hfetch_bus)
    as Hfetch_ok.
  assert (Hrequests : scalar_ram_macro_requests board fetch_bus).
  { eapply scalar_successful_ram_transactions_routable; eassumption. }
  assert (Hrange : Forall (fun req => req_in_range 0x80000000 0x80000000 (fst req) = true) fetch_bus).
  { eapply Forall_impl; [|exact Hrequests]. intros t Hreq. exact (proj1 Hreq). }
  pose proof (scalar_sail_board_ram_trace_routes 0x80000000 fetch_bus sys ram Hsingle
    Hrequests Hfetch_bus) as Hroute.
  replace (scalar_source_board_ram sys ram) with sys in Hroute by (unfold ram; destruct sys; reflexivity).
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram fetch_bus 4
    raw (decode32 raw) tlb ic ram ltac:(lia) Hcoherent Hsource_fetch Hfetch_bus) as [Hicache _].
  unfold raw in Hsource_fetch. rewrite vm_decode_load in Hsource_fetch by (intros; reflexivity).
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { destruct Hzero as [Hcy Hir]. split; unfold s_irq;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq (ST.register_lookup sail_priv_reg s_irq) Hzero_irq)
    as (Hcy & Hir).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  set (body_out := sail_xwrite body rd value).
  set (final := tick_clock_state (successful_try_step_state body_out)).
  destruct (scalar_fetch_data_hart_frame_at 4 h s_irq fetched body tlb ic
    Hirq_rel Hframe ltac:(intros; reflexivity)) as (_ & Hlanding & Hbody & Hnext & Hbody_frame).
  pose proof (scalar_paging_registers_from_hart h_read body eff Hbody Hprofile Hsatp) as Hpaging.
  assert (Hpmm : scalar_pmm_disabled body eff).
  { eapply scalar_board_controls_frame_pmm; [|exact Hpmm0].
    eapply (scalar_board_controls_through_translation s fetched body); [exact Hframe|].
    intros; reflexivity. }
  assert (Hbody_lookup : forall r, r <> sail_tlb_reg ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r r_mip = false ->
    ST.register_lookup r body = ST.register_lookup r s).
  { intros r Htlb Hnextpc Hinc Hreg.
    unfold body, put_sail_nextpc.
    rewrite register_lookup_set_other, Hframe by assumption.
    unfold sampled. rewrite sample_retirement_lookup_other by exact Hinc.
    now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  assert (HS_body : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
  { rewrite Hbody_lookup by (reflexivity || discriminate). exact HS. }
  assert (Hbody_id : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0).
  { rewrite Hbody_lookup by (reflexivity || discriminate).
    exact Hhartid. }
  assert (Hbody_clint : R_clint_hart_zero (sys_clint sys) body).
  { destruct Hdev as [[Hmsip Hcmp Htime] _].
    constructor; rewrite Hbody_lookup by (reflexivity || discriminate); assumption. }
  assert (Hbody_pma : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) body =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Hbody_lookup by (reflexivity || discriminate).
    exact (scalar_exact_board_sv39_pma _ _ Hcontrols). }
  destruct (scalar_exact_board_bare_timer_virtual_read timer sys h_read body rs imm
    Hva Hmachine Hbody Hstatus Hpaging HS_body Hpmm Hbody_id Hbody_clint Hbody_pma Hlegal Hallow)
    as (tinfo & taddr & tread & Hinfo & Haddr & Hread).
  assert (Hbytes : length bytes = 8%nat).
  { unfold bytes. apply length_word_to_le_bytes. }
  assert (Hdata : Z_to_bv 64 (little_endian_to_bv 8 bytes) = timer_data).
  { unfold bytes, word_to_le_bytes.
    exact (Z_to_bv_little_endian_to_bv_to_little_endian 64 8 8 timer_data ltac:(lia) eq_refl). }
  fold timer_data in Hread. rewrite <- Hdata in Hread.
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hinact : translation_active cs eff = false) by (rewrite Hmachine; reflexivity).
  pose proof (TransDirect_Bare cfg cs tlb (hart_priv h) AccLoad addr Hinact) as Hsource_translate.
  assert (Hpma : pma_check_access cfg addr W8 AccLoad false false = Some pma_mmio_attrs).
  { destruct timer; reflexivity. }
  pose proof (R_hart_write_xreg h_read body rd value Hbody) as Hwrite.
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg body_out = ST.HART_ACTIVE tt).
  { apply (R_hart_active h_write body_out Hwrite).
    unfold h_write, h_read, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait. }
  pose proof (R_hart_no_trigger_index h_write body_out Hwrite) as Htrigger.
  assert (Hsource_load : load_scalar_using translate_addr_direct cfg cs (hart_priv h) (hart_sbuf h)
      tlb (bv_add (read_xreg h rs) (sext64 imm)) W8 [txn] (LoadOk bytes tlb)).
  { rewrite Hva, Hbuffer. destruct timer.
    - exact (scalar_bare_mtime_load_chunk translate_addr_direct cfg cs (hart_priv h) tlb
        (sys_clint sys) [] pma_mmio_attrs Hsource_translate Hallow Hpma eq_refl eq_refl).
    - exact (scalar_bare_mtimecmp0_load_chunk translate_addr_direct cfg cs (hart_priv h) tlb
        (sys_clint sys) [] pma_mmio_attrs Hsource_translate Hallow Hpma eq_refl eq_refl). }
  assert (Hbus_projection :
    bus_txns_step (bus_route_step board (MasterHart 0)) (fetch_bus ++ [txn]) sys sys /\
    board_mmio_trace board (fetch_bus ++ [txn]) = [txn]).
  { destruct timer.
    - exact (scalar_sail_board_mtime_route_append 0x80000000 sys s fetch_bus
        Hhartid (sail_board_clint_agrees _ _ Hdev) Hrange Hroute).
    - exact (scalar_sail_board_mtimecmp0_fetch_route 0x80000000 sys s fetch_bus
        Hhartid (sail_board_clint_agrees _ _ Hdev) Hrange Hroute). }
  destruct Hbus_projection as [Hbus Hprojection].
  destruct (scalar_device_load_macro_from_generated_access SysState
    (bus_route_step board (MasterHart 0)) board cfg translate_addr_direct irqs mtime h
    s s_irq fetched body body (sys_rom sys) ram sys step_no false W8 true imm rs rd _ false
    raw tlb ic tlb bytes fetch_bus [txn] ti td [] tf tinfo taddr tread
    (fun _ => eq_refl) Hbytes Hwait Hnone Hbuffer Hsource_fetch Hsource_load Hbus
    Hirq (R_hart_active h s_irq Hirq_rel Hwait) Hdispatch Hreenter Hfetch Hlanding Hinfo
    ltac:(rewrite Hva; exact Haddr) ltac:(rewrite Hva; exact Hread)
    (R_hart_xregs h_read body Hbody) Hnext Hactive_body Htrigger)
    as (trace & Hlabel & Hmacro & _ & _ & Hstate & Houtcome).
  assert (Hboard : board_hart_step board 0%nat sys h (HBus (fetch_bus ++ [txn])) h_final).
  { change (hart_step_direct cfg irqs mtime h (HBus (fetch_bus ++ [txn])) h_final).
    set (h_ret := retire_to h_write (bv_add_Z (hart_pc h) 4)).
    assert (Hret_empty : hart_sbuf h_ret = []).
    { unfold h_ret, h_write, h_read, retire_to, set_csr, set_pc, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); exact Hbuffer. }
    replace h_final with h_ret by (unfold h_final; fold h_ret; now destruct h_ret; cbn in Hret_empty; subst).
    exact (@StepUsing_Load H translate_addr_direct HartEvent (fun _ ev => ev) cfg irqs mtime h
      fetch_bus [txn] 4 raw tlb ic W8 true rd rs (sext64 imm) bytes tlb
      Hwait Hnone Hsource_fetch Hsource_load). }
  pose proof (scalar_sail_board_clint_load_macro_schedule 0x80000000 sys h h_final
      (fetch_bus ++ [txn]) Hhart0 eq_refl Hboard Hbus) as Hschedule.
  destruct (scalar_counter_gates_after_load_write cs s_irq body rd value
    (R_hart_counter_inhibit _ _ Hirq_rel) Hcy Hir Hbody_frame) as (Hcycle & Hretire).
  assert (Hcsr : hart_csr h_write = cs).
  { unfold h_write. rewrite MisaPreservation.write_xreg_preserves_csr. reflexivity. }
  rewrite <- Hcsr in Hcycle, Hretire.
  pose proof (Hstate Hbody Hcycle Hretire) as Hrelated.
  assert (Hdevices : R_sail_board_devices sys_final final).
  { apply (scalar_successful_postlude_ticks_board_devices sys).
    apply scalar_ram_load_wb_preserves_board_devices.
    destruct Hdev as [_ Hsignals]. constructor; [exact Hbody_clint|].
    unfold R_sail_sig in *. now rewrite !Hbody_lookup by (reflexivity || discriminate). }
  assert (Htlb_final : hart_tlb h_final = tlb).
  { unfold h_final, h_write, h_read, retire_to, set_sbuf, set_pc, set_csr, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  assert (Hfinal_cache : R_scalar_direct_translation_cache (hart_tlb h_final) final).
  { rewrite Htlb_final. apply scalar_ram_load_clock_preserves_direct_cache.
    apply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hfetched_cache].
    unfold body, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  assert (Hfinal_controls : scalar_board_controls_preserved s final).
  { intros r Hin. unfold final, body_out.
    rewrite (scalar_board_controls_through_clock _ r Hin),
      (scalar_board_controls_through_xwrite _ _ _ r Hin).
    unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction;
      apply Hbody_lookup; reflexivity || discriminate. }
  assert (Hfinal_mip : scalar_mip_software_frame (hart_csr h_final) final).
  { unfold h_final, h_write, retire_to. cbn [set_sbuf set_pc set_csr hart_csr].
    rewrite MisaPreservation.write_xreg_preserves_csr.
    eapply scalar_software_mip_frame_congr with (cs := cs) (s := s_irq);
      [reflexivity|reflexivity| |].
    - unfold final, body_out, sail_mip_raw, r_mip, body, put_sail_nextpc.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia).
      rewrite register_lookup_set_other, Hframe by (reflexivity || discriminate).
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys_final h_final final).
  { exact (scalar_board_macro_execution_from_ram_postlude board step_no sys h s
      h_final final ram trace Hschedule Hmacro eq_refl Hrelated Hdevices Hfinal_cache
      Hfinal_controls Hfinal_mip). }
  assert (Hwait_final : R_wfi_boundary h_final final).
  { apply R_wfi_boundary_active. unfold h_final, h_write, h_read, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait. }
  assert (Hfinal_reservation : R_sail_reservation (hart_reservation h_final) final).
  { assert (Hkept : hart_reservation h_final = hart_reservation h).
    { unfold h_final, h_write, h_read, retire_to, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
    unfold R_sail_reservation in *. rewrite Hkept.
    unfold final, body_out.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate).
    now rewrite Hbody_lookup by (reflexivity || discriminate). }
  assert (Hfinal_mhartid : ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0).
  { unfold final, body_out.
    rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
    rewrite sail_xwrite_lookup_other_number by (cbn [ST.num_of_register_bitvector_64]; lia).
    exact Hbody_id. }
  exists final, trace. split; [exact Hprojection|]. split; [exact Hlabel|].
  split; [exact Hmacro|]. split; [exact (Houtcome (R_hart_active h s Hrel Hwait))|].
  split; [exact (scalar_board_clocked_macro_from_controls _ _ _ _ _ _ _ _ Hexecution Hfinal_controls)|].
  split.
  2: { split; [|exact Hfinal_controls].
       change (icache_byte_matches_ram ram (hart_icache h_final)).
       unfold h_final, h_write, h_read, retire_to, write_xreg.
       destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache. }
  constructor; try assumption.
  - intros hid Hhid.
    change (<[0%nat := h_final]> (sys_harts sys) !! hid = None).
    rewrite lookup_insert_ne by congruence. now apply Hsingle.
  - change (<[0%nat := h_final]> (sys_harts sys) !! 0%nat = Some h_final). apply lookup_insert_eq.
  - reflexivity.
  - eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hfinal_controls.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto.
  - exact (scalar_board_clock_filters_preserved s final Hfinal_controls Hzero).
  - exact (scalar_board_silent_schedule_preserves_misa board sys sys_final Hschedule Hmisa).
Qed.

Theorem scalar_exact_board_timer_load_from_matched_fetch `{FloatOps}
    timer sys h s step_no (imm : mword 12) (rs rd : reg_id) tlb ic fetch_bus fetched tf :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let addr := scalar_board_clint_timer_address timer in
  let raw := encode_load W8 true imm rs rd in
  let h_read := set_icache (set_tlb h tlb) ic in
  let timer_data := scalar_board_clint_timer_value timer (sys_clint sys) in
  let bytes := word_to_le_bytes W8 timer_data in
  let value := le_bytes_to_sext64 W8 bytes in
  let h_write := write_xreg h_read rd value in
  let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  let txn := (BusLoad addr W8 RData, BusOk timer_data) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) ram fetch_bus
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched tf ->
  icache_byte_matches_ram ram (hart_icache h) ->
  bv_add (read_xreg h rs) (sext64 imm) = addr ->
  eff = PrivM ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff addr W8 AccLoad = true ->
  exists final trace,
    board_mmio_trace board (fetch_bus ++ [txn]) = [txn] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (bus_route_step board (MasterHart 0)) h sys
      (mkHartMacroObservation HRetired (fetch_bus ++ [txn])) h_final sys /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final).
Proof.
  intros irqs mtime ram mem s_irq sampled cs eff addr raw h_read timer_data bytes value h_write
    h_final sys_final txn Hboundary Hwait Hnone Hmatch Hcoherent Hva Hmachine Hstatus Hprofile
    Hsatp Hpmm0 Hlegal Hallow.
  destruct (scalar_exact_board_timer_load_from_matched_fetch_with_controls timer sys h s step_no imm rs rd
    tlb ic fetch_bus fetched tf Hboundary Hwait Hnone Hmatch Hcoherent Hva Hmachine Hstatus Hprofile
    Hsatp Hpmm0 Hlegal Hallow)
    as (final & trace & Hprojection & Hsource & Hrun & Hobserve & Hclock & Hnext & Hcache & _).
  exists final, trace.
  exact (conj Hprojection (conj Hsource (conj Hrun (conj Hobserve (conj Hclock (conj Hnext Hcache)))))).
Qed.

(** A raw sampled LOAD at either timer address has the same clocked round
    when the effective privilege is M and the source PMP allows the read. *)
Theorem scalar_exact_board_timer_load_actual_sampled_fetch `{FloatOps}
    timer initial_ram disk sectors sys h s step_no raw rd rs delta fetched tf :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let addr := scalar_board_clint_timer_address timer in
  let timer_data := scalar_board_clint_timer_value timer (sys_clint sys) in
  let bytes := word_to_le_bytes W8 timer_data in
  let value := le_bytes_to_sext64 W8 bytes in
  let txn := (BusLoad addr W8 RData, BusOk timer_data) in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
  decode32 raw = Some (I_Load W8 true rd rs delta) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) tf ->
  bv_add (read_xreg h rs) delta = addr ->
  eff = PrivM ->
  scalar_pmm_disabled s PrivM ->
  pmp_check (csr_pmp cs) eff addr W8 AccLoad = true ->
  exists txns tlb ic final trace,
    let h_read := set_icache (set_tlb h tlb) ic in
    let h_final := set_sbuf (retire_to (write_xreg h_read rd value) (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
    board_mmio_trace board (txns ++ [txn]) = [txn] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
      h sys (mkHartMacroObservation HRetired (txns ++ [txn])) h_final sys /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final).
Proof.
  intros irqs mtime ram mem sampled cs eff addr timer_data bytes value txn
    Hreach Hboundary Hwait Hnone Hop Hdecode Hcoherent Hactual Hva Hmachine Hpmm_m Hallow.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & _).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched tf
    Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (txns & tlb & ic & Hmatch & _).
  destruct (scalar_load_raw_decode raw W8 true rd rs delta Hop Hdecode) as (imm & Hraw & Hdelta & _).
  subst raw delta.
  assert (Hpmm : scalar_pmm_disabled s eff) by now rewrite Hmachine.
  destruct (scalar_exact_board_timer_load_from_matched_fetch timer sys h s step_no imm rs rd
    tlb ic txns fetched tf Hboundary Hwait Hnone Hmatch Hcoherent Hva Hmachine Hstatus Hpaging Hsatp
    Hpmm Hlegal Hallow)
    as (final & trace & Hprojection & Hmain & Hrun & Houtcome & Hclocked & Hexact & Hicache).
  exists txns, tlb, ic, final, trace.
  exact (conj Hprojection (conj Hmain (conj Hrun (conj Houtcome
    (conj Hclocked (conj Hexact Hicache)))))).
Qed.

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_timer_load_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  exists raw fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h,
      related sys h s ->
      mem = board_memory sys ->
      exists timer rd rs delta,
        let cs := hart_csr h in
        let eff := effective_priv cs (hart_priv h) AccLoad in
        let addr := scalar_board_clint_timer_address timer in
        bv_extract 0 7 raw = Z_to_bv 7 0x03 /\
        decode32 raw = Some (I_Load W8 true rd rs delta) /\
        bv_add (read_xreg h rs) delta = addr /\
        eff = PrivM /\
        scalar_pmm_disabled s PrivM /\
        pmp_check (csr_pmp cs) eff addr W8 AccLoad = true.

Theorem scalar_exact_board_timer_load_round i sys h s :
  related sys h s ->
  scalar_exact_board_timer_load_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated (_ & _ & Hactive & Hdispatch & raw & fetched & tf & Hfetch & Hpolicy).
  destruct (Hpolicy sys h Hrelated eq_refl) as (timer & rd & rs & delta & Hop & Hdecode
    & Hva & Hmachine & Hpmm & Hallow).
  destruct Hrelated as (Hreach & Hcoherent & Hboundary).
  assert (Hwait : hart_wait h = false)
    by exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_timer_load_actual_sampled_fetch timer initial_ram disk sectors
    sys h s (input_step_no i) raw rd rs delta fetched tf
    Hreach Hboundary Hwait Hnone Hop Hdecode Hcoherent Hfetch Hva Hmachine Hpmm Hallow)
    as (txns & tlb & ic & final & trace & _ & _ & Hrun & _ & [[Hsource _ _] _] & Hnext & Hcache).
  eexists _, _, final, trace. split; [exact Hsource|]. split; [exact Hrun|].
  split; [|exact (conj Hcache Hnext)].
  eapply rt_trans; [exact Hreach|].
  now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
Qed.

End Replay.
