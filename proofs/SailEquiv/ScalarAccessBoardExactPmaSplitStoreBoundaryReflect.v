(** * Close the exact board boundary of an actual split RAM STORE retirement *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv FenceEquiv PCBridge ClockBridge
  SailIrqUpdate IrqEquivTimerProfile ScalarAccessUpdateMip SailBoardInputs IrqEquivUpdateFull
  MemComposition ScalarAccessSampledNoIrq ScalarAccessPointerMask ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardControls ScalarAccessBoardTraceRegisterFrame
  ScalarAccessBoardClockProfile ScalarAccessBoardMisaProfile ScalarAccessBoardCachePostlude
  ScalarAccessBoardTranslationProfile ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro
  ScalarAccessBoardClockSchedule ScalarAccessBoardSoftwareMip ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessExecuteStore ScalarAccessGeometry ScalarAccessAlignedLoadFrameMacro
  ScalarAccessBoardExactPmaStoreErrorOrigin ScalarAccessMacroObservation
  ScalarAccessBoardExactPmaSplitStoreExecuteReflect ScalarAccessBoardExactPmaSplitStoreRetirementReflect
  ScalarAccessBoardExactPmaStoreBoardFinish BoundaryOutcomeAgreement SeqMacroOutcome.

Open Scope Z_scope.
Import ListNotations.

Theorem scalar_exact_board_split_store_boundary_reflects `{FloatOps}
    sys h s step_no w (imm : bv 12) rs1 rs2
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace :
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
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let width := width_bytes_Z w in
  let room := 4096 - bv_unsigned va mod 4096 in
  let second := width - room in
  let va_high := @add_vec_int 64 va room in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let low_bytes := firstn (Z.to_nat room) bytes in
  let high_bytes := skipn (Z.to_nat room) bytes in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  translation_active cs eff = true ->
  room < width ->
  scalar_exact_board_split_store_ram_base (set_tlb h tlb1) ram va room bytes ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  (exists pa_low pa_high mid_tlb tlb2 walk_low walk_high,
    let low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes in
    let high_buffer := sbuf_enqueue_bytes_aux pa_high high_bytes in
    let before_drains := mem_write_bytes ram pa_low low_bytes in
    let final_ram := mem_write_bytes before_drains pa_high high_bytes in
    let data_txns := walk_low ++ scalar_drain_txns low_buffer ++ walk_high in
    let h_read := set_icache (set_tlb h tlb2) ic1 in
    let retired := set_sbuf (retire_to (set_sbuf h_read high_buffer) (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys final_ram) in
    translate_addr_direct cfg cs tlb1 priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
    translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high tlb2) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired ((fetch_txns ++ data_txns) ++ scalar_drain_txns high_buffer))
      retired final_ram /\
    R_hart retired final /\
    R_scalar_direct_translation_cache tlb2 final /\
    waiting = false /\ final_mem = mkSailPhysicalMemory rom final_ram /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired /\
    Forall scalar_ram_load_store_success (data_txns ++ scalar_drain_txns high_buffer) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final retired final /\
    scalar_board_controls_preserved s final) \/
  (exists fault_priv context fault_pc executed t_virtual,
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) width
        (scalar_store_payload w (read_xreg h rs2)) (ST.Store ST.Data) false false false)
      (entry, mem) (Values.Err (ST.Trap (fault_priv, context, fault_pc))) executed t_virtual /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
      (sail_exception_outcome context)).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw entry width room second va_high bytes low_bytes high_bytes Hboundary
    Hwait Hnone Hmatched Hpaging Hsatp Hstatus Hlegal Hpmm Hpaged Hcross Hphysical Hrun.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_reg.
  pose proof Hboundary as Hboundary_full.
  destruct Hboundary as [Hsingle Hhart0 Hempty Hrel Hdev Hinitial_cache Hcontrols
    Hsoftware Hwaiting Hreservation Hzero Hmisa Hmhartid].
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa_reg; reflexivity).
  set (s_irq := sail_mip_before_callback s).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (t_update & Hupdate & Hirq_rel & Hmip & Hmask).
  destruct Hmatched as (Hsource_fetch & Hfetch_bus & _ & Hsail_fetch
    & Hfetched & Hfetched_cache & Hfetch_frame).
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource_fetch Hfetch_bus)
    as Hsafe_fetch.
  unfold raw in Hsource_fetch. rewrite vm_decode_store in Hsource_fetch.
  assert (Hentry_cache : R_scalar_direct_translation_cache tlb1 entry).
  { apply (scalar_direct_cache_lookup_frame tlb1 fetched); [|exact Hfetched_cache].
    unfold entry, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  pose proof (scalar_board_controls_through_translation s fetched entry Hfetch_frame
    ltac:(reflexivity)) as Hentry_frame.
  assert (Hentry_controls : scalar_exact_board_sv39_controls 0x80000000 entry).
  { eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
    intros r Hin. apply Hentry_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq))
    (MachineWord.N_to_word 1 1) = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
    Hirq_rel HS_irq Hmip Hmask Hnone) as (t_irq & Hirq).
  assert (Hreenter : sail_run handle
    (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) false (sample_retirement_state s_irq, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hzero_irq : scalar_board_clock_filters_clear s_irq).
  { destruct Hzero as [Hcy Hir]. split; unfold s_irq;
    rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear s_irq (ST.register_lookup sail_priv_reg s_irq) Hzero_irq)
    as (Hcycle & Hretire).
  assert (Hroom : 0 < room < width).
  { split; [|exact Hcross].
    unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
  assert (Hwidth_range : 1 <= width <= 8).
  { destruct w; cbv [width width_bytes_Z width_bytes]; lia. }
  assert (Hsplit : @Sail.split_on_page_boundary 64 va width = ST.returnM (room, second)).
  { pose proof (sail_scalar_page_split va width Hwidth_range) as Hsplit.
    unfold scalar_first_page_bytes in Hsplit. fold room in Hsplit.
    now rewrite Z.min_r in Hsplit by lia. }
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_frame Hpmm) as Hpmm_entry.
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hirq_active.
  destruct (scalar_exact_board_split_store_retirement_reflects
    h s s_irq fetched rom ram irqs mtime tlb1 ic1 fetch_txns step_no false w rs1 rs2 imm room false
    t_update t_irq [] t_fetch waiting final final_mem trace Hwait Hempty Hnone
    Hsource_fetch Hfetch_bus (R_hart_active h s Hrel Hwait) Hirq_rel Hupdate Hirq Hreenter
    Hsail_fetch Hfetch_frame Hentry_cache Hpaging Hsatp Hstatus
    Hpmm_entry Hentry_controls Hlegal Hroom Hsplit Hpaged Hphysical Hcycle Hretire Hrun)
    as [(pa_low & pa_high & translated & mid_tlb & tlb2 & walk_low & walk_high
      & Hlow & Hhigh & Hsource & Hrelated & Hcache & Hwaiting' & Hmemory & Hobserve
      & Hdata_safe & Htranslation_frame & Hend)
      | (observed & (fault_regs, fault_mem) & t_active & error & executed & t_virtual
        & Hactive & Herror & Hexit)].
  - left.
    set (low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes).
    set (high_buffer := sbuf_enqueue_bytes_aux pa_high high_bytes).
    set (before_drains := mem_write_bytes ram pa_low low_bytes).
    set (after := mem_write_bytes before_drains pa_high high_bytes).
    set (data_txns := walk_low ++ scalar_drain_txns low_buffer ++ walk_high).
    rewrite Hwaiting', Hmemory in Hrun.
    assert (Hsafe : Forall scalar_ram_load_store_success
      ((fetch_txns ++ data_txns) ++ scalar_drain_txns high_buffer)).
    { rewrite <- app_assoc. apply Forall_app. exact (conj Hsafe_fetch Hdata_safe). }
    pose proof (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask) as Hmip_frame.
    destruct (scalar_exact_board_store_finish_from_reflection sys h s step_no fetched translated tlb2 ic1
      high_buffer after fetch_txns data_txns final trace Hboundary_full Hwait Hmip_frame Hfetch_frame
      Htranslation_frame Hsafe Hsource Hrelated Hcache Hend Hrun) as (Hclocked & Hboundary_final & Hcontrol_final).
    exists pa_low, pa_high, mid_tlb, tlb2, walk_low, walk_high.
    split; [exact Hlow|]. split; [exact Hhigh|].
    split; [exact Hsource|]. split; [exact Hrelated|]. split; [exact Hcache|].
    split; [exact Hwaiting'|]. split; [exact Hmemory|]. split; [exact Hobserve|].
    exact (conj Hdata_safe (conj Hclocked (conj Hboundary_final Hcontrol_final))).
  - right.
    destruct (scalar_fetch_data_hart_frame h s_irq fetched entry tlb1 ic1 Hirq_rel Hfetch_frame
      (fun r _ => eq_refl)) as (Hentry_rel & _ & _).
    assert (Hdata : R_hart (set_tlb h tlb1) entry).
    { destruct Hentry_rel as [Hpc Hx Hpriv Hmc Hsc Hex Hcnt Hinh Hf Hfc Hpmp Hw Hb].
      destruct Hb. constructor; try assumption. constructor; assumption. }
    destruct (scalar_exact_board_store_virtual_error_is_trap 0x80000000 (set_tlb h tlb1) entry mem
      rs1 imm w (scalar_store_payload w (read_xreg h rs2)) error executed t_virtual
      Hdata Hpaging Hsatp Hstatus Hpmm_entry Herror) as (fault_priv & context & fault_pc & ->).
    destruct Hexit as [-> _].
    exists fault_priv, context, fault_pc, executed, t_virtual. split; [exact Herror|].
    eapply sail_scalar_macro_observes_active;
      [exact Hupdate|exact Hirq_active|exact Hactive|exact Hrun|reflexivity].
Qed.
