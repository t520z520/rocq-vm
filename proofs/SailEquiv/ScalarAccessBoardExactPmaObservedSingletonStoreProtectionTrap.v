(** * Close observed singleton STORE PMA or RAM PMP denial after actual translation *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  MemComposition ScalarAccessPointerMask ScalarMstatusModePreservation ClockBridge PCBridge IrqEquivUpdateFull
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan Sv39EquivWalkBody
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardClockSchedule ScalarAccessBoardControls ScalarAccessBoardSourceWalk ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaMisalignedRamStoreEarlyFaultReplay
  ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessSourceBoardMacro
  PmpEquiv HartStateEquiv ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaSplitStoreWriteReflect
  ScalarAccessBoardExactPmaSingletonStoreVirtualFaultReflect ScalarAccessVirtualWrite
  ScalarAccessExecuteStore ScalarAccessStoreMacro ScalarAccessSourceGeometry
  ScalarAccessBoardExactPmaSplitStoreVirtualFaultReflect ScalarAccessPaging
  ScalarAccessBoardExactPmaRamWriteErrorReflect ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaObservedSplitStorePmpTrap ScalarAccessBoardExactPmaObservedStoreTrapEndpoints
  ScalarAccessBoardExactPmaObservedSingletonStorePmaTrap
  ScalarAccessBoardExactPmaMisalignedRamStorePmpFaultReplay ScalarAccessBoardExactPmaAlignedStorePmpTrap
  ScalarAccessBoardExactPmaRamRange ScalarAccessAlignedSource ScalarAccessAlignedRange
  ScalarAccessAlignedPmpDenial ScalarAccessTranslatedAlignment ScalarAccessVirtualTranslationFault.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_exact_scalar_store_singleton_range_fault cfg cs priv tlb va w bytes walk result :
  cfg_sail_scalar_access cfg = true ->
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccStore)) va w = [(va, width_bytes w)] ->
  scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(va, width_bytes w)] bytes walk result ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk result.
Proof.
  intros Hcfg Halign Hranges Hrange.
  unfold store_scalar_using. rewrite Hcfg, Halign. cbn [negb andb].
  now rewrite Hranges.
Qed.

Local Lemma scalar_exact_aligned_store_pmp_denial cs eff va pa w fault :
  is_aligned pa w = true ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa (width_bytes w) pma_ram_attrs) = Some fault ->
  pmp_check (csr_pmp cs) eff pa w AccStore = false /\ scalar_fault_address va pa fault = va.
Proof.
  intros Halign Hdenied.
  pose proof (ScalarAccessAlignedRange.scalar_aligned_checks_are_single cs eff AccStore pa w pma_ram_attrs Halign)
    as Hchecks.
  assert (Hdenied_single :
    scalar_first_denied [(pa, w, pmp_check (csr_pmp cs) eff pa w AccStore)] = Some fault).
  { exact (eq_trans (eq_sym (f_equal scalar_first_denied Hchecks)) Hdenied). }
  destruct (pmp_check (csr_pmp cs) eff pa w AccStore);
    cbn [scalar_first_denied] in Hdenied_single; [discriminate|].
  injection Hdenied_single as <-. split; [reflexivity|].
  unfold scalar_fault_address. now rewrite Z.sub_diag, bv_add_Z_0.
Qed.

Theorem scalar_exact_board_singleton_store_protection_trap_boundary_from_virtual_with_controls `{FloatOps}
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
  let len := width_bytes w in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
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
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)] ->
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
  scalar_pmm_disabled entry eff ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) width payload
      (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Err (ST.Trap (fault_priv, reported, fault_pc))) executed t_virtual ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  (exists pa tlb' walk translated target,
    let htrap := apply_trap (set_icache (set_tlb h tlb') ic) false (exception_code ExcStoreAccessFault) target in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') /\
    bus_txns_step bus walk ram ram /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
      (StoreFault ExcStoreAccessFault target [] tlb') /\
    sail_exception_outcome reported = HTrap false (exception_code ExcStoreAccessFault) target /\
    executed = (translated, mem) /\
    waiting = false /\
    final_mem = mem /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (sail_exception_outcome reported) (fetch_txns ++ walk)) htrap ram /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (sail_exception_outcome reported) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    sys_ram sys_final = ram /\ hart_icache htrap = ic /\ hart_tlb htrap = tlb' /\
    scalar_board_controls_preserved s final) \/
  (exists exc walk,
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc) /\
    bus_txns_step bus walk ram ram /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
      (StoreFault exc va [] tlb) /\
    sail_exception_outcome reported = HTrap false (exception_code exc) va /\
    executed = (entry, mem)) \/
  (exists pa tlb' walk translated t_translate attrs,
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') /\
    bus_txns_step bus walk ram ram /\
    pma_check_range cfg pa width AccStore false false = Some attrs /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = false /\
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      (entry, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) t_translate).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va width payload ai len bytes raw
    Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hranges
    Hepc Hsd Htrap Hentry Hcache Hcontrols Hpmm_entry Hvirtual Hactual.
  destruct (scalar_exact_board_singleton_store_pma_trap_boundary_from_virtual_with_controls
    sys h s step_no w imm rs1 rs2 tlb ic fetch_txns fetched t_fetch waiting final final_mem trace
    entry fault_priv reported fault_pc executed t_virtual
    Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hranges
    Hepc Hsd (Htrap va) Hentry Hcache Hcontrols Hpmm_entry Hvirtual Hactual)
    as [(pa & tlb' & walk & translated & Hsource & Hwalk & Hpma & Hlabel & Hend & Hresult)
        | [(exc & walk & Hsource & Hwalk & Hlabel & Hend)
          | [(pa & tlb' & walk & fault & translated & Hsource & Hwalk & Hrange & Hdenied & Hlabel & Hend)
            | Hdevice]]].
  - left.
    assert (Hstore : store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
      (StoreFault ExcStoreAccessFault va [] tlb')).
    { destruct (is_aligned va w) eqn:Halign.
      - unfold store_scalar_using. rewrite Halign, andb_false_r, split_access_chunks_aligned.
        + apply StoreChunks_Fault. eapply StoreChunk_PmpPmaFault; [exact Hsource|now right].
        + now apply ScalarAccessAlignedSource.scalar_aligned_remainder.
      - eapply scalar_exact_scalar_store_singleton_range_fault;
          [reflexivity|exact Halign|exact Hranges|].
        eapply ScalarWriteRangesPmaFault; [exact Hsource|exact Hpma]. }
    exists pa, tlb', walk, translated, va.
    exact (conj Hsource (conj Hwalk (conj Hstore (conj Hlabel (conj Hend Hresult))))).
  - right. left. exists exc, walk.
    split; [exact Hsource|]. split; [exact Hwalk|].
    split.
    + exact (ScalarAccessVirtualTranslationFault.scalar_store_translation_fault_source
        translate_addr_direct cfg cs priv [] tlb va w bytes walk exc (or_intror eq_refl) Hranges Hsource).
    + exact (conj Hlabel Hend).
  - left.
    set (target := scalar_fault_address va pa fault).
    set (htrap := apply_trap (set_icache (set_tlb h tlb') ic) false (exception_code ExcStoreAccessFault) target).
    set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram)).
    pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _
      (proj1 Hfetch) (proj1 (proj2 Hfetch))) as Hsafe.
    destruct (Htrap target Hlabel) as [Hmachine Hvec].
    assert (Hpaired :
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
        (StoreFault ExcStoreAccessFault target [] tlb') /\
      exists kfinal ktrace,
        hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
          (mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) target)
            (fetch_txns ++ walk)) htrap ram /\
        sail_macro_step handle step_no false (fun _ => true) s mem false kfinal mem ktrace /\
        sail_macro_observes_hart_outcome handle step_no false s mem false ktrace
          (HTrap false (exception_code ExcStoreAccessFault) target) /\
        scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap kfinal /\
        R_scalar_exact_board_boundary 0x80000000 sys_final htrap kfinal /\
        scalar_board_controls_preserved s kfinal).
    { destruct (is_aligned va w) eqn:Halign.
      - pose proof (translate_addr_direct_success_preserves_alignment _ _ _ _ _ _ _ _ _ _
          Hsource Halign) as Hpa.
        destruct (scalar_exact_aligned_store_pmp_denial cs eff va pa w fault Hpa Hdenied)
          as [Hpmp Htarget].
        fold target in Htarget. unfold sys_final, htrap. rewrite Htarget.
        split.
        + exact (scalar_aligned_store_pmp_denied_source translate_addr_direct cfg cs priv [] tlb tlb'
            va pa w bytes walk Halign Hsource Hpmp).
        + change (range_contains (vb_ram_base board) (vb_ram_size board) pa w = true) in Hrange.
          exact (scalar_exact_board_aligned_store_protection_trap_from_fetch_with_controls
            sys h s step_no w imm rs1 rs2 tlb ic pa tlb' fetch_txns walk fetched t_fetch
            Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Halign
            Hsource Hwalk (or_introl Hpmp) Hepc Hsd Hmachine Hvec).
      - assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
        assert (Hlen : (1 <= len <= 8)%nat) by (destruct w; cbv [len width_bytes]; lia).
        pose proof (proj1 (scalar_exact_board_ram_range_permissions 0x80000000 entry pa len true
          Hsize Hlen Hrange (scalar_exact_board_sv39_pma _ _ Hcontrols))) as Hpma.
        split.
        + eapply scalar_exact_scalar_store_singleton_range_fault;
            [reflexivity|exact Halign|exact Hranges|].
          eapply ScalarWriteRangesPmpFault with (pa := pa) (attrs := pma_ram_attrs) (fault := fault).
          * exact Hsource.
          * exact Hpma.
          * exact Hdenied.
        + assert (Hrange_width : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board)
            pa (Z.to_nat width) = true).
          { change (sail_physical_byte_range (vb_ram_base board) (vb_ram_size board)
              pa (Z.to_nat (Z.of_nat len)) = true). now rewrite Nat2Z.id. }
          assert (Hdenied_width : scalar_first_denied
            (scalar_physical_checks cs eff AccStore pa (Z.to_nat width) pma_ram_attrs) = Some fault).
          { change (scalar_first_denied
              (scalar_physical_checks cs eff AccStore pa (Z.to_nat (Z.of_nat len)) pma_ram_attrs) = Some fault).
            now rewrite Nat2Z.id. }
          destruct (scalar_exact_board_misaligned_store_initial_pmp_fault_from_fetch_with_controls
            sys h s step_no w imm rs1 rs2 tlb ic pa fault tlb' width fetch_txns walk fetched t_fetch
            Hboundary Hwait Hnone Hsafe Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Halign
            (or_intror (conj eq_refl Hranges)) Hrange_width Hdenied_width Hsource Hwalk
            Hepc Hsd Hmachine Hvec) as (kfinal & ktrace & _ & Hcanonical).
          now exists kfinal, ktrace. }
    destruct Hpaired as (Hstore & kfinal & ktrace & Hstep & Hrun & Hobserve & Hclock & Hboundary' & Hfinal_controls).
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hrun)
      as (Hwaiting & Hend_regs & Hmem & Htrace).
    subst kfinal ktrace.
    exists pa, tlb', walk, translated, target.
    split; [exact Hsource|]. split; [exact Hwalk|]. split; [exact Hstore|].
    split; [exact Hlabel|]. split; [exact Hend|]. rewrite Hlabel, Hwaiting.
    refine (conj eq_refl (conj Hmem (conj Hstep (conj Hobserve (conj Hclock (conj Hboundary' _)))))).
    destruct (scalar_exact_store_trap_source_endpoint_frames sys h tlb' ic ram ExcStoreAccessFault target)
      as (Hram & Hicache).
    exact (conj Hram (conj Hicache
      (conj (ScalarAccessBoardExactPmaObservedSplitStorePmpTrap.scalar_split_store_pmp_trap_tlb_frame _ _ _ _) Hfinal_controls))).
  - right. right. exact Hdevice.
Qed.

Theorem scalar_exact_board_singleton_store_protection_trap_boundary_from_virtual `{FloatOps}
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
  let len := width_bytes w in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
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
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)] ->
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
  scalar_pmm_disabled entry eff ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) width payload
      (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Err (ST.Trap (fault_priv, reported, fault_pc))) executed t_virtual ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  (exists pa tlb' walk translated target,
    let htrap := apply_trap (set_icache (set_tlb h tlb') ic) false (exception_code ExcStoreAccessFault) target in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') /\
    bus_txns_step bus walk ram ram /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
      (StoreFault ExcStoreAccessFault target [] tlb') /\
    sail_exception_outcome reported = HTrap false (exception_code ExcStoreAccessFault) target /\
    executed = (translated, mem) /\
    waiting = false /\
    final_mem = mem /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (sail_exception_outcome reported) (fetch_txns ++ walk)) htrap ram /\
    sail_macro_observes_hart_outcome handle step_no false s mem waiting trace (sail_exception_outcome reported) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    sys_ram sys_final = ram /\ hart_icache htrap = ic /\ hart_tlb htrap = tlb') \/
  (exists exc walk,
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc) /\
    bus_txns_step bus walk ram ram /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
      (StoreFault exc va [] tlb) /\
    sail_exception_outcome reported = HTrap false (exception_code exc) va /\
    executed = (entry, mem)) \/
  (exists pa tlb' walk translated t_translate attrs,
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') /\
    bus_txns_step bus walk ram ram /\
    pma_check_range cfg pa width AccStore false false = Some attrs /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = false /\
    sail_run handle
      (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
      (entry, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) t_translate).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va width payload ai len bytes raw
    Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hranges
    Hepc Hsd Htrap Hentry Hcache Hcontrols Hpmm_entry Hvirtual Hactual.
  destruct (scalar_exact_board_singleton_store_protection_trap_boundary_from_virtual_with_controls
    sys h s step_no w imm rs1 rs2 tlb ic fetch_txns fetched t_fetch waiting final final_mem trace
    entry fault_priv reported fault_pc executed t_virtual
    Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hranges
    Hepc Hsd Htrap Hentry Hcache Hcontrols Hpmm_entry Hvirtual Hactual)
    as [(pa & tlb' & walk & translated & target & Hsource & Hwalk & Hdata & Hlabel & Hend
      & Hwaiting & Hmem & Hstep & Hobserve & Hclock & Hboundary' & Hram & Hicache & Htlb & _) | Hresidual].
  - left. exists pa, tlb', walk, translated, target.
    split; [exact Hsource|]. split; [exact Hwalk|]. split; [exact Hdata|]. split; [exact Hlabel|].
    split; [exact Hend|]. split; [exact Hwaiting|]. split; [exact Hmem|]. split; [exact Hstep|].
    split; [exact Hobserve|]. split; [exact Hclock|]. split; [exact Hboundary'|].
    exact (conj Hram (conj Hicache Htlb)).
  - right. exact Hresidual.
Qed.
