(** * Bare CLINT mtimecmp[0] LOAD at a matched instruction boundary *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPostlude
  PCBridge ClockBridge FenceEquiv SailIrqUpdate SailBoardInputs HartStateEquiv ClintEquiv_Profile
  SailScalarPhysicalBus SailPhysicalBus SeqMacroOutcome TryStepSuccess XRegBridge
  IrqEquivTimerProfile IrqEquivSourceMipBridge IrqEquivUpdateFull SigEquiv BoundaryOutcomeAgreement ScalarAccessSourceBoardMacro ScalarMstatusModePreservation
  ScalarAccessPaging ScalarAccessPointerMask ScalarAccessBootPma Sv39EquivPmpScan
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessDeviceLoadMacro
  ScalarAccessBoardMtimecmpRead ScalarAccessBoardMtimecmpFromFetch ScalarAccessBoardClintMacroSchedule BoardMmioTrace
  ScalarAccessFetchDataFrame ScalarAccessCounterGates
  ScalarAccessSampledNoIrq ScalarAccessBoardClintCheckedRead ScalarAccessBoardSoftwareMip
  ScalarAccessBoardControls ScalarAccessBoardPostlude ScalarAccessBoardCachePostlude
  ScalarAccessDirectTranslationCache ScalarAccessBoardTranslationProfile
  ScalarAccessUpdateMip ScalarAccessLoadState ScalarAccessBoardScalarSetup MisaPreservation
  MemComposition RamChunks ScalarPagingProfilePreservation SatpModePreservation LrScEquiv.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_sail_board_mtimecmp0_load_macro_from_fetch_framed `{FloatOps}
    (with_frames : bool) ram_size sys h s step_no (imm : mword 12) (rs rd : reg_id) raw tlb ic fetch_bus :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let handle := sail_scalar_physical_effects board in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let h_read := set_icache (set_tlb h tlb) ic in
  let compare := clint_get_mtimecmp (sys_clint sys) 0 in
  let bytes := word_to_le_bytes W8 compare in
  let value := le_bytes_to_sext64 W8 bytes in
  let h_write := write_xreg h_read rd value in
  let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  let txn := (BusLoad scalar_mtimecmp0_pa W8 RData, BusOk compare) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (Some (I_Load W8 true rd rs (sext64 imm))) tlb ic) ->
  Forall (fun req => req_in_range 0x80000000 ram_size (fst req) = true) fetch_bus ->
  bus_txns_step (bus_route_step board (MasterHart 0)) fetch_bus sys sys ->
  (exists fetched tr,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base (encode_load W8 true imm rs rd))
        (fetched, mem) tr /\
      R_scalar_direct_translation_cache tlb fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  bv_add (read_xreg h rs) (sext64 imm) = scalar_mtimecmp0_pa ->
  eff = PrivM ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff scalar_mtimecmp0_pa W8 AccLoad = true ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists final trace,
    board_mmio_trace board (fetch_bus ++ [txn]) = [txn] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (bus_route_step board (MasterHart 0)) h sys
      (mkHartMacroObservation HRetired (fetch_bus ++ [txn])) h_final sys /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    if with_frames then
      R_scalar_board_boundary sys_final h_final final /\
      scalar_board_controls_preserved s final /\
      hart_wait h_final = false /\
      hart_reservation h_final = hart_reservation h /\
      ST.register_lookup sail_reservation_addr_reg final = ST.register_lookup sail_reservation_addr_reg s
    else R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime ram mem handle s_irq sampled cs eff h_read compare bytes value h_write
    h_final sys_final txn Hboundary HS Hwait Hnone Hsource_fetch Hrange Hroute Hmatch Hhartid Hva Hmachine
    Hstatus Hprofile Hsatp Hpmm0 Hlegal Hallow Hcy Hir.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware].
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Hdispatch).
  destruct Hmatch as (fetched & tf & Hfetch & Hfetched_cache & Hframe).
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
    sail_rva20s64_pma_regions).
  { rewrite Hbody_lookup by (reflexivity || discriminate).
    exact (scalar_board_sv39_pma _ Hcontrols). }
  destruct (scalar_sail_board_bare_mtimecmp0_virtual_read_from_profile board sys h_read body rs imm
    Hva Hmachine Hbody Hstatus Hpaging HS_body Hpmm Hbody_id Hbody_clint Hbody_pma Hlegal Hallow)
    as (tinfo & taddr & tpaging & tread & Hinfo & Haddr & Hpg & Hread).
  assert (Hbytes : length bytes = 8%nat).
  { unfold bytes. apply length_word_to_le_bytes. }
  assert (Hdata : Z_to_bv 64 (little_endian_to_bv 8 bytes) = compare).
  { unfold bytes, word_to_le_bytes.
    exact (Z_to_bv_little_endian_to_bv_to_little_endian 64 8 8 compare ltac:(lia) eq_refl). }
  fold compare in Hread. rewrite <- Hdata in Hread.
  assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
    (ST.register_lookup sail_priv_reg sampled)) (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hinact : translation_active cs eff = false) by (rewrite Hmachine; reflexivity).
  pose proof (TransDirect_Bare cfg cs tlb (hart_priv h) AccLoad scalar_mtimecmp0_pa Hinact) as Hsource_translate.
  assert (Hpma : pma_check_access cfg scalar_mtimecmp0_pa W8 AccLoad false false = Some pma_mmio_attrs).
  { reflexivity. }
  pose proof (R_hart_write_xreg h_read body rd value Hbody) as Hwrite.
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg body_out = ST.HART_ACTIVE tt).
  { apply (R_hart_active h_write body_out Hwrite).
    unfold h_write, h_read, write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait. }
  pose proof (R_hart_no_trigger_index h_write body_out Hwrite) as Htrigger.
  assert (Hsource_load : load_scalar_using translate_addr_direct cfg cs (hart_priv h) (hart_sbuf h)
      tlb (bv_add (read_xreg h rs) (sext64 imm)) W8 [txn] (LoadOk bytes tlb)).
  { rewrite Hva, Hbuffer.
    apply (scalar_bare_mtimecmp0_load_chunk translate_addr_direct cfg cs (hart_priv h) tlb
      (sys_clint sys) [] pma_mmio_attrs Hsource_translate Hallow Hpma eq_refl eq_refl). }
  destruct (scalar_sail_board_mtimecmp0_fetch_route ram_size sys s fetch_bus
    Hhartid (sail_board_clint_agrees _ _ Hdev) Hrange Hroute) as [Hbus Hprojection].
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
  pose proof (scalar_sail_board_clint_load_macro_schedule ram_size sys h h_final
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
  exists final, trace. split; [exact Hprojection|]. split; [exact Hlabel|]. split; [exact Hmacro|].
  split; [exact (Houtcome (R_hart_active h s Hrel Hwait))|].
  split; [exact Hexecution|].
  assert (Hfinal_boundary : R_scalar_board_boundary sys_final h_final final).
  { apply (scalar_macro_execution_boundary _ _ _ _ _ _ _ _ Hexecution). constructor; assumption. }
  destruct with_frames; [|exact Hfinal_boundary].
  split; [exact Hfinal_boundary|]. split; [exact Hfinal_controls|].
  split.
  - unfold h_final, h_write, h_read, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hwait.
  - split.
    + unfold h_final, h_write, h_read, retire_to, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); reflexivity.
    + unfold final, body_out.
      rewrite tick_clock_lookup_other, successful_try_step_state_lookup_other by reflexivity.
      rewrite sail_xwrite_lookup_other_bucket by (intros; discriminate).
      apply Hbody_lookup; reflexivity || discriminate.
Qed.

Definition scalar_sail_board_mtimecmp0_load_macro_from_fetch `{FloatOps} :=
  scalar_sail_board_mtimecmp0_load_macro_from_fetch_framed false.

Definition scalar_sail_board_mtimecmp0_load_macro_with_frames_from_fetch `{FloatOps} :=
  scalar_sail_board_mtimecmp0_load_macro_from_fetch_framed true.
