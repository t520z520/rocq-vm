(** * Source endpoint frames for observed STORE translation traps *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  MemComposition ScalarAccessPointerMask ScalarMstatusModePreservation ClockBridge IrqEquivUpdateFull
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardClockSchedule ScalarAccessBoardControls ScalarAccessBoardSourceWalk ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaMisalignedRamStoreEarlyFaultReplay
  ScalarAccessBoardExactPmaTwoFragmentRamStoreFaultReplay
  PmpEquiv HartStateEquiv ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaSplitStoreWriteReflect
  ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaSplitStoreVirtualFaultReflect ScalarAccessVirtualWrite
  ScalarAccessExecuteStore ScalarAccessStoreMacro ScalarAccessSourceGeometry
  ScalarAccessAlignedVirtualLoad ScalarAccessMisalignedRam ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaObservedSplitStoreTranslationTrap
  ScalarAccessBoardExactPmaObservedSingletonStoreTranslationTrap
  ScalarAccessBoardExactPmaSingletonStoreVirtualFaultReflect ScalarAccessBoardExactPmaFetchReplay.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_exact_store_trap_source_endpoint_frames sys h tlb ic ram exc fva :
  let htrap := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code exc) fva in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  sys_ram sys_final = ram /\ hart_icache htrap = ic.
Proof.
  cbv zeta. split; [reflexivity|].
  unfold apply_trap, take_trap. cbn beta zeta.
  destruct (negb _ && _)%bool; reflexivity.
Qed.

Theorem scalar_exact_board_observed_split_store_translation_trap_boundary_framed `{FloatOps}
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
  let low_bytes := firstn len_low (word_to_le_bytes w (read_xreg h rs2)) in
  let raw := encode_store w imm rs1 rs2 in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  Forall scalar_ram_load_store_success fetch_txns ->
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
  (forall exc,
    let code := exception_code exc in
    let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  ((exists exc walk,
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc) /\
      bus_txns_step bus walk ram ram /\
      sail_exception_outcome reported = HTrap false (exception_code exc) va) \/
   (exists pa_low mid_tlb exc walk_low walk_high,
      let mid_ram := mem_write_bytes ram pa_low low_bytes in
      translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
      bus_txns_step bus walk_low ram ram /\
      translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransFault exc) /\
      bus_txns_step bus walk_high mid_ram mid_ram /\
      scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len_low pma_ram_attrs) = None /\
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low len_low = true /\
      sail_exception_outcome reported = HTrap false (exception_code exc) va_high)) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  exists htrap sys_final final_ram data_txns,
    waiting = false /\
    final_mem = mkSailPhysicalMemory rom final_ram /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (sail_exception_outcome reported) (fetch_txns ++ data_txns)) htrap final_ram /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (sail_exception_outcome reported) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    sys_ram sys_final = final_ram /\ hart_icache htrap = ic /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va width va_high len_low low_bytes raw
    Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign
    Hbounds Hsplit Hactive Hepc Hsd Htrap Hbranch Hactual.
  destruct Hbranch as [(exc & walk & Htranslate & Hwalk & Hlabel) |
    (pa_low & mid_tlb & exc & walk_low & walk_high & Hlow & Hwalk_low & Hhigh & Hwalk_high
      & Hallow & Hrange & Hlabel)].
  - destruct (Htrap exc) as [Hmachine Hvec].
    destruct (scalar_exact_board_misaligned_store_initial_translation_fault_from_fetch_with_controls
      sys h s step_no w imm rs1 rs2 tlb ic first exc fetch_txns walk fetched t_fetch
      Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm
      (or_introl (conj Hbounds Hsplit)) Hactive Htranslate Hwalk Hepc Hsd Hmachine Hvec)
      as (kfinal & ktrace & _ & Hsource & Hrun & Hobserve & Hclock & Hboundary' & Hfinal_controls).
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
      as (Hwaiting & Hend & Hmem & Htrace).
    subst kfinal ktrace. rewrite Hwaiting.
    do 2 eexists. exists ram, walk. rewrite Hlabel.
    refine (conj eq_refl (conj Hmem (conj Hsource (conj Hobserve (conj Hclock (conj Hboundary' _)))))).
    destruct (scalar_exact_store_trap_source_endpoint_frames sys h tlb ic ram exc va)
      as (Hram & Hicache).
    exact (conj Hram (conj Hicache Hfinal_controls)).
  - destruct (Htrap exc) as [Hmachine Hvec].
    destruct (scalar_exact_board_two_fragment_store_high_fault_from_fetch_with_controls
      sys h s step_no w imm rs1 rs2 tlb ic pa_low mid_tlb first exc fetch_txns walk_low walk_high
      fetched t_fetch Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm
      Hmisalign Hbounds Hsplit Hactive Hlow Hhigh Hwalk_low Hwalk_high Hallow Hrange
      Hepc Hsd Hmachine Hvec)
      as (kfinal & ktrace & _ & Hsource & Hrun & Hobserve & Hclock & Hboundary' & Hfinal_controls & _).
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
      as (Hwaiting & Hend & Hmem & Htrace).
    subst kfinal ktrace. rewrite Hwaiting.
    do 2 eexists. exists (mem_write_bytes ram pa_low low_bytes).
    eexists. rewrite Hlabel.
    refine (conj eq_refl (conj Hmem (conj Hsource (conj Hobserve (conj Hclock (conj Hboundary' _)))))).
    destruct (scalar_exact_store_trap_source_endpoint_frames sys h mid_tlb ic
      (mem_write_bytes ram pa_low low_bytes) exc va_high) as (Hram & Hicache).
    exact (conj Hram (conj Hicache Hfinal_controls)).
Qed.

Theorem scalar_exact_board_split_store_translation_trap_boundary_from_virtual_framed `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id) tlb ic first
    fetch_txns fetched t_fetch waiting final final_mem trace entry fault_priv reported fault_pc executed t_virtual :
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
  let low_bytes := firstn len_low (word_to_le_bytes w (read_xreg h rs2)) in
  let raw := encode_store w imm rs1 rs2 in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  Forall scalar_ram_load_store_success fetch_txns ->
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
  (forall exc,
    let code := exception_code exc in
    let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  R_hart (set_tlb h tlb) entry ->
  R_scalar_direct_translation_cache tlb entry ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  scalar_pmm_disabled entry eff ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) width payload
      (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Err (ST.Trap (fault_priv, reported, fault_pc))) executed t_virtual ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  (exists htrap sys_final final_ram data_txns,
    waiting = false /\
    final_mem = mkSailPhysicalMemory rom final_ram /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (sail_exception_outcome reported) (fetch_txns ++ data_txns)) htrap final_ram /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (sail_exception_outcome reported) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    sys_ram sys_final = final_ram /\ hart_icache htrap = ic /\
    scalar_board_controls_preserved s final) \/
  (exists pa pbmt translated t_translate,
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      (entry, mem) (Values.Ok (pa, pbmt, tt)) translated t_translate) \/
  (exists pa_low mid_regs mid_tlb walk_low tlow pa pbmt translated t_translate,
    let mid_ram := mem_write_bytes ram pa_low low_bytes in
    let mid_mem := mkSailPhysicalMemory rom mid_ram in
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
    bus_txns_step bus walk_low ram ram /\
    bus_txns_step bus (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)) ram mid_ram /\
    sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
      (ST.Store ST.Data) ai false false false) (entry, mem) (Values.Ok true) (mid_regs, mid_mem) tlow /\
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va_high) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      (mid_regs, mid_mem) (Values.Ok (pa, pbmt, tt)) translated t_translate).

Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va width va_high len_low payload
    ai low_piece low_bytes raw Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal
    Hpmm Hbounds Hsplit Hactive Hepc Hsd Htrap Hentry Hcache Hcontrols Hpmm_entry Hroute Hvirtual Hactual.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hwidth_low : Z.of_nat len_low = first) by (unfold len_low; apply Z2Nat.id; lia).
  assert (Hlen_low : (1 <= len_low <= 8)%nat) by (split; apply Nat2Z.inj_le; rewrite Hwidth_low; lia).
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hplan).
  fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  assert (Hsecond : (0 <? width - first) = true) by (apply Z.ltb_lt; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hmisalign : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate Hplan. }
  set (data_hart := set_tlb h tlb).
  destruct (scalar_exact_board_split_store_virtual_translation_fault_reflects 0x80000000
    data_hart entry rom ram rs1 imm w first payload (ST.Trap (fault_priv, reported, fault_pc))
    executed t_virtual Hsize Hbounds Hsplit Hactive Hentry Hcache Hpaging Hsatp Hcontrols Hlegal
    Hstatus Hpmm_entry Hroute Hvirtual)
    as (error & ti & ta & tw & tpre & tpaging & _ & _ & _ & _ & _ & _ & _ & Hphase).
  pose proof (scalar_store_payload_agrees w (read_xreg h rs2)) as Hbytes.
  fold width payload in Hbytes.
  destruct Hphase as [Hlow | [Hhigh | [Hphysical_low | Hphysical_high]]].
  - left.
    refine (scalar_exact_board_observed_split_store_translation_trap_boundary_framed
      sys h s step_no w imm rs1 rs2 tlb ic first fetch_txns fetched t_fetch waiting final final_mem trace reported
      Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign
      Hbounds Hsplit Hactive Hepc Hsd Htrap _ Hactual).
    left.
    destruct Hlow as (ctx & exc & walk & tlow & Htranslate & _ & Hwalk & _ & Hreported & Hlabel & _).
    assert (Hctx : ctx = reported) by congruence. subst ctx.
    exists exc, walk. exact (conj Htranslate (conj Hwalk Hlabel)).
  - left.
    refine (scalar_exact_board_observed_split_store_translation_trap_boundary_framed
      sys h s step_no w imm rs1 rs2 tlb ic first fetch_txns fetched t_fetch waiting final final_mem trace reported
      Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign
      Hbounds Hsplit Hactive Hepc Hsd Htrap _ Hactual).
    right.
    destruct Hhigh as (pa_low & mid_regs & mid_tlb & ctx & exc & walk_low & walk_high
      & tlow & thigh & Hlow & Hwalk_low & _ & Hhigh & Hwalk_high & _ & _ & _
      & Hreported & Hlabel & _ & _ & _ & Hlow_run & _ & _).
    assert (Hctx : ctx = reported) by congruence. subst ctx.
    destruct (ScalarAccessBoardExactPmaObservedSplitStoreTranslationTrap.scalar_exact_board_reflected_store_low_write_permissions 0x80000000 data_hart entry
      rom ram va len_low first ai low_piece pa_low mid_tlb walk_low _ tlow
      Hsize Hwidth_low Hlen_low Hentry Hcache Hpaging Hsatp Hcontrols Hlegal eq_refl
      Hroute Hlow Hwalk_low Hlow_run) as (Hallow & Hrange).
    assert (Hwalk_high' : bus_txns_step bus walk_high
      (mem_write_bytes ram pa_low low_bytes) (mem_write_bytes ram pa_low low_bytes)).
    { unfold low_bytes. rewrite <- Hbytes. exact Hwalk_high. }
    exists pa_low, mid_tlb, exc, walk_low, walk_high.
    exact (conj Hlow (conj Hwalk_low (conj Hhigh (conj Hwalk_high' (conj Hallow (conj Hrange Hlabel)))))).
  - right. left.
    destruct Hphysical_low as (pa & pbmt & translated & t_translate & tlow & _ & Htranslated & _).
    now exists pa, pbmt, translated, t_translate.
  - right. right.
    destruct Hphysical_high as (pa_low & mid_regs & mid_tlb & walk_low & tlow
      & pa & pbmt & translated & t_translate & thigh & Hlow & Hwalk_low & Hdrain
      & _ & _ & _ & Hlow_run & _ & Htranslated & _).
    exists pa_low, mid_regs, mid_tlb, walk_low, tlow, pa, pbmt, translated, t_translate.
    split; [exact Hlow|]. split; [exact Hwalk_low|].
    unfold low_bytes.
    rewrite <- Hbytes.
    exact (conj Hdrain (conj Hlow_run Htranslated)).
Qed.

Theorem scalar_exact_board_singleton_store_translation_trap_boundary_from_virtual_framed `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id) tlb ic
    fetch_txns fetched t_fetch waiting final final_mem trace entry fault_priv reported fault_pc executed t_virtual :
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
  let payload := scalar_store_payload w (read_xreg h rs2) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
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
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (forall exc,
    sail_exception_outcome reported = HTrap false (exception_code exc) va ->
    let code := exception_code exc in
    let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
    let vec := if delegated then csr_stvec cs else csr_mtvec cs in
    (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
    (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1)) ->
  R_hart (set_tlb h tlb) entry ->
  R_scalar_direct_translation_cache tlb entry ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  scalar_pmm_disabled entry eff ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) width payload
      (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Err (ST.Trap (fault_priv, reported, fault_pc))) executed t_virtual ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  (exists exc walk,
    let htrap := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code exc) va in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc) /\
    bus_txns_step bus walk ram ram /\
    sail_exception_outcome reported = HTrap false (exception_code exc) va /\
    waiting = false /\
    final_mem = mem /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (sail_exception_outcome reported) (fetch_txns ++ walk)) htrap ram /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (sail_exception_outcome reported) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    sys_ram sys_final = ram /\ hart_icache htrap = ic /\
    scalar_board_controls_preserved s final) \/
  (exists pa pbmt translated t_translate,
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      (entry, mem) (Values.Ok (pa, pbmt, tt)) translated t_translate).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va width payload ai raw
    Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hranges
    Hepc Hsd Htrap Hentry Hcache Hcontrols Hpmm_entry Hvirtual Hactual.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  set (data_hart := set_tlb h tlb).
  destruct (scalar_exact_board_singleton_store_virtual_translation_fault_reflects 0x80000000
    data_hart entry rom ram rs1 imm w payload (ST.Trap (fault_priv, reported, fault_pc))
    executed t_virtual Hsize Hranges Hentry Hcache Hpaging Hsatp Hcontrols Hlegal
    Hstatus Hpmm_entry Hvirtual)
    as (error & ti & ta & tw & tpre & tpaging & t_fragment & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hphase).
  destruct Hphase as [(ctx & original & exc & walk & t_translate & t_trap
    & Htranslate & _ & Hwalk & _ & Hreported & Hlabel & _) |
    (pa & pbmt & translated & t_translate & Htranslated)].
  - left.
    assert (Hctx : ctx = reported) by congruence. subst ctx.
    assert (Hactive : translation_active cs eff = true) by (inversion Htranslate; assumption).
    pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _
      (proj1 Hfetch) (proj1 (proj2 Hfetch))) as Hsafe.
    destruct (Htrap exc Hlabel) as [Hmachine Hvec].
    destruct (scalar_exact_board_misaligned_store_initial_translation_fault_from_fetch_with_controls
      sys h s step_no w imm rs1 rs2 tlb ic 0 exc fetch_txns walk fetched t_fetch
      Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm
      (or_intror Hranges) Hactive Htranslate Hwalk Hepc Hsd Hmachine Hvec)
      as (kfinal & ktrace & _ & Hsource & Hrun & Hobserve & Hclock & Hboundary' & Hfinal_controls).
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
      as (Hwaiting & Hend & Hmem & Htrace).
    subst kfinal ktrace.
    exists exc, walk.
    split; [exact Htranslate|]. split; [exact Hwalk|]. split; [exact Hlabel|].
    rewrite Hlabel, Hwaiting.
    refine (conj eq_refl (conj Hmem (conj Hsource (conj Hobserve (conj Hclock (conj Hboundary' _)))))).
    destruct (scalar_exact_store_trap_source_endpoint_frames sys h tlb ic ram exc va)
      as (Hram & Hicache).
    exact (conj Hram (conj Hicache Hfinal_controls)).
  - right. now exists pa, pbmt, translated, t_translate.
Qed.
