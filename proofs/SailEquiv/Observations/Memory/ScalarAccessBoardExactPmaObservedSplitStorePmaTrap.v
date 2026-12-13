(** * Close observed split STORE PMA denials on classified virtual fragments *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  MemComposition ScalarAccessPointerMask ScalarMstatusModePreservation ClockBridge PCBridge IrqEquivUpdateFull
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardClockSchedule ScalarAccessBoardSourceWalk ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaMisalignedRamStorePmaFaultReplay
  ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmaFaultReplay
  ScalarAccessBoardExactPmaObservedSplitStorePmpTrap
  ScalarAccessBoardExactPmaFetchReplay
  PmpEquiv HartStateEquiv FenceEquiv ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaSplitStoreWriteReflect
  ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaSplitStoreVirtualFaultReflect ScalarAccessVirtualWrite
  ScalarAccessExecuteStore ScalarAccessStoreMacro ScalarAccessSourceGeometry
  ScalarAccessAlignedVirtualLoad ScalarAccessMisalignedRam ScalarAccessPaging
  Sv39EquivWalkBody Sv39EquivWalkRun ScalarAccessBoardExactPmaStoreFragmentErrorReflect
  ScalarAccessBoardExactPmaSplitStoreTranslationFaultReflect
  ScalarAccessBoardExactPmaObservedSplitStoreTranslationTrap
  ScalarAccessBoardExactPmaObservedStoreTrapEndpoints.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_observed_split_store_pma_trap_boundary `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id) tlb ic first
    fetch_txns fetched t_fetch waiting final final_mem trace reported :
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
  let width := width_bytes_Z w in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let second := width - first in
  let low_bytes := firstn len_low (word_to_le_bytes w (read_xreg h rs2)) in
  let raw := encode_store w imm rs1 rs2 in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = false ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) ->
  translation_active cs eff = true ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (forall target,
    sail_exception_outcome reported = HTrap false (exception_code ExcStoreAccessFault) target ->
    let code := exception_code ExcStoreAccessFault in
    let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  ((exists pa tlb' walk,
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') /\
      bus_txns_step bus walk ram ram /\
      pma_check_range cfg pa first AccStore false false = None /\
      sail_exception_outcome reported = HTrap false (exception_code ExcStoreAccessFault) va) \/
   (exists pa_low mid_tlb pa_high tlb' walk_low walk_high,
      let mid_ram := mem_write_bytes ram pa_low low_bytes in
      translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
      bus_txns_step bus walk_low ram ram /\
      translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high tlb') /\
      bus_txns_step bus walk_high mid_ram mid_ram /\
      scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len_low pma_ram_attrs) = None /\
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len_low = true /\
      pma_check_range cfg pa_high second AccStore false false = None /\
      sail_exception_outcome reported = HTrap false (exception_code ExcStoreAccessFault) va_high)) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  exists htrap sys_final final_ram data_txns target retained_tlb,
    waiting = false /\
    final_mem = mkSailPhysicalMemory rom final_ram /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (sail_exception_outcome reported) (fetch_txns ++ data_txns)) htrap final_ram /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (sail_exception_outcome reported) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    sys_ram sys_final = final_ram /\ hart_icache htrap = ic /\ hart_tlb htrap = retained_tlb /\
    sail_exception_outcome reported = HTrap false (exception_code ExcStoreAccessFault) target.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va width va_high len_low second low_bytes raw
    Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign
    Hbounds Hsplit Hactive Hepc Hsd Htrap Hbranch Hactual.
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _
    (proj1 Hfetch) (proj1 (proj2 Hfetch))) as Hsafe.
  destruct Hbranch as [(pa & tlb' & walk & Htranslate & Hwalk & Hpma & Hlabel) |
    (pa_low & mid_tlb & pa_high & tlb' & walk_low & walk_high
      & Hlow & Hwalk_low & Hhigh & Hwalk_high & Hallow & Hrange_low & Hpma & Hlabel)].
  - destruct (Htrap _ Hlabel) as [Hmachine Hvec].
    destruct (scalar_exact_board_misaligned_store_initial_pma_fault_from_fetch
      sys h s step_no w imm rs1 rs2 tlb ic pa tlb' first fetch_txns walk fetched t_fetch
      Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign
      (or_introl (conj Hactive (conj Hbounds Hsplit))) Hpma Htranslate Hwalk
      Hepc Hsd Hmachine Hvec)
      as (kfinal & ktrace & _ & Hsource & Hrun & Hobserve & Hclock & Hboundary').
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
      as (Hwaiting & Hend & Hmem & Htrace).
    subst kfinal ktrace. rewrite Hwaiting.
    do 2 eexists. exists ram, walk, va, tlb'. rewrite Hlabel.
    refine (conj eq_refl (conj Hmem (conj Hsource (conj Hobserve (conj Hclock (conj Hboundary' _)))))).
    destruct (scalar_exact_store_trap_source_endpoint_frames sys h tlb' ic ram
      ExcStoreAccessFault va) as (Hram & Hcache).
    exact (conj Hram (conj Hcache (conj (ScalarAccessBoardExactPmaObservedSplitStorePmpTrap.scalar_split_store_pmp_trap_tlb_frame _ _ _ _) eq_refl))).
  - destruct (Htrap _ Hlabel) as [Hmachine Hvec].
    destruct (scalar_exact_board_two_fragment_store_high_pma_fault_from_fetch
      sys h s step_no w imm rs1 rs2 tlb ic pa_low mid_tlb pa_high tlb' first
      fetch_txns walk_low walk_high fetched t_fetch
      Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm
      Hmisalign Hbounds Hsplit Hactive Hlow Hhigh Hwalk_low Hwalk_high Hallow Hrange_low
      Hpma Hepc Hsd Hmachine Hvec)
      as (kfinal & ktrace & _ & Hsource & Hrun & Hobserve & Hclock & Hboundary' & _).
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
      as (Hwaiting & Hend & Hmem & Htrace).
    subst kfinal ktrace. rewrite Hwaiting.
    do 2 eexists. exists (mem_write_bytes ram pa_low low_bytes).
    eexists. exists va_high, tlb'. rewrite Hlabel.
    refine (conj eq_refl (conj Hmem (conj Hsource (conj Hobserve (conj Hclock (conj Hboundary' _)))))).
    destruct (scalar_exact_store_trap_source_endpoint_frames sys h tlb' ic (mem_write_bytes ram pa_low low_bytes)
      ExcStoreAccessFault va_high) as (Hram & Hcache).
    exact (conj Hram (conj Hcache (conj (ScalarAccessBoardExactPmaObservedSplitStorePmpTrap.scalar_split_store_pmp_trap_tlb_frame _ _ _ _) eq_refl))).
Qed.


Theorem scalar_exact_board_split_store_pma_trap_boundary_from_classified_residual `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id) tlb ic first
    fetch_txns fetched t_fetch waiting final final_mem trace entry reported :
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
  let width := width_bytes_Z w in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let payload := scalar_store_payload w (read_xreg h rs2) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let low_piece := scalar_virtual_store_piece width payload 0 first in
  let second := width - first in
  let low_bytes := firstn len_low (word_to_le_bytes w (read_xreg h rs2)) in
  let raw := encode_store w imm rs1 rs2 in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) ->
  translation_active cs eff = true ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (forall target,
    sail_exception_outcome reported = HTrap false (exception_code ExcStoreAccessFault) target ->
    let code := exception_code ExcStoreAccessFault in
    let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  R_hart (set_tlb h tlb) entry ->
  R_scalar_direct_translation_cache tlb entry ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  ((exists pa tlb' walk,
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') /\
      bus_txns_step bus walk ram ram /\
      pma_check_range cfg pa first AccStore false false = None /\
      sail_exception_outcome reported = HTrap false (exception_code ExcStoreAccessFault) va) \/
   (exists pa_low mid_tlb pa_high tlb' walk_low walk_high low_final t_low,
      let mid_ram := mem_write_bytes ram pa_low low_bytes in
      translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
      bus_txns_step bus walk_low ram ram /\
      sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
        (ST.Store ST.Data) ai false false false) (entry, mem) (Values.Ok true) low_final t_low /\
      translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high tlb') /\
      bus_txns_step bus walk_high mid_ram mid_ram /\
      pma_check_range cfg pa_high second AccStore false false = None /\
      sail_exception_outcome reported = HTrap false (exception_code ExcStoreAccessFault) va_high)) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  exists htrap sys_final final_ram data_txns target retained_tlb,
    waiting = false /\
    final_mem = mkSailPhysicalMemory rom final_ram /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (sail_exception_outcome reported) (fetch_txns ++ data_txns)) htrap final_ram /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (sail_exception_outcome reported) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    sys_ram sys_final = final_ram /\ hart_icache htrap = ic /\ hart_tlb htrap = retained_tlb /\
    sail_exception_outcome reported = HTrap false (exception_code ExcStoreAccessFault) target.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va width va_high len_low payload
    ai low_piece second low_bytes raw Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus
    Hlegal Hpmm Hbounds Hsplit Hactive Hepc Hsd Htrap Hentry Hcache Hcontrols Hroute Hpmaclass Hactual.
  assert (Hmisalign : is_aligned va w = false).
  { destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hplan).
    fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
    assert (Hsecond : (0 <? width - first) = true) by (apply Z.ltb_lt; lia).
    rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
    destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate Hplan. }
  refine (scalar_exact_board_observed_split_store_pma_trap_boundary
    sys h s step_no w imm rs1 rs2 tlb ic first fetch_txns fetched t_fetch waiting final final_mem trace reported
    Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign
    Hbounds Hsplit Hactive Hepc Hsd Htrap _ Hactual).
  destruct Hpmaclass as [Hlow_class | Hhigh_class]; [now left|right].
  destruct Hhigh_class as (pa_low & mid_tlb & pa_high & tlb' & walk_low & walk_high
    & low_final & t_low & Hlow & Hwalk_low & Hlow_run & Hhigh & Hwalk_high & Hpma & Hlabel).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hwidth_low : Z.of_nat len_low = first) by (unfold len_low; apply Z2Nat.id; lia).
  assert (Hlen_low : (1 <= len_low <= 8)%nat) by (split; apply Nat2Z.inj_le; rewrite Hwidth_low; lia).
  destruct (ScalarAccessBoardExactPmaObservedSplitStoreTranslationTrap.scalar_exact_board_reflected_store_low_write_permissions
    0x80000000 (set_tlb h tlb) entry rom ram va len_low first ai low_piece pa_low mid_tlb walk_low low_final t_low
    Hsize Hwidth_low Hlen_low Hentry Hcache Hpaging Hsatp Hcontrols Hlegal eq_refl
    Hroute Hlow Hwalk_low Hlow_run) as (Hallow & Hrange_low).
  exists pa_low, mid_tlb, pa_high, tlb', walk_low, walk_high.
  exact (conj Hlow (conj Hwalk_low (conj Hhigh (conj Hwalk_high
    (conj Hallow (conj Hrange_low (conj Hpma Hlabel))))))).
Qed.
