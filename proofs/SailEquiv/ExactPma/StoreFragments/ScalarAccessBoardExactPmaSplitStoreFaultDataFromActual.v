(** * Reflect an actual split STORE fault with its complete generated data state *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  MemComposition RamChunks ICacheBoundary ScalarAccessPointerMask ScalarAccessBoardSourceTranslationFault ScalarMstatusModePreservation ClockBridge PCBridge IrqEquivUpdateFull
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardClockSchedule ScalarAccessBoardControls ScalarAccessBoardSourceWalk ScalarAccessSourceRamTrace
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
  ScalarAccessBoardExactPmaObservedStoreTrapEndpoints
  ScalarAccessBoardExactPmaMisalignedRamStoreEarlyFaultReplay ScalarAccessBoardExactPmaTwoFragmentRamStoreFaultReplay
  ScalarAccessBoardExactPmaObservedSplitStorePmpTrap ScalarAccessBoardExactPmaObservedSplitStorePmaTrap
  ScalarAccessBoardExactPmaRamRange ScalarAccessWriteRangeSource ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaWriteProtectionReflect ScalarAccessBoardExactPmaStoreTranslationContext
  ScalarAccessTranslateWrite ScalarAccessBoardExactPmaSplitStoreAccessFaultFromActual
  ScalarAccessBoardExactPmaMisalignedRamStorePmaFaultReplay ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmaFaultReplay
  ScalarAccessBoardExactPmaMisalignedRamStorePmpFaultReplay ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmpFaultReplay.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Local Lemma scalar_exact_board_translated_store_fragment_physical_fault_context
    ram_size h s rom ram (va : vaddr) len ai (payload : mword (8 * Z.of_nat len))
    physical pbmt translated t_translate error final trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  0 < ram_size <= 0x80000000 ->
  (1 <= len <= 8)%nat ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls ram_size s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true) ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Ok (physical, pbmt, tt)) translated t_translate ->
  sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) (Z.of_nat len) payload
    (ST.Store ST.Data) ai false false false) (s, mem) (Values.Err error) final trace ->
  exists pa target tlb' walk body,
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') /\
    bus_txns_step bus walk ram ram /\
    final = (body, mem) /\
    R_hart (set_tlb h tlb') body /\
    R_scalar_direct_translation_cache tlb' body /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r s) /\
    error = ST.Trap (ST.register_lookup sail_priv_reg body,
      scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target, sail_pc body) /\
    ((pma_check_range cfg pa (Z.of_nat len) AccStore false false = None /\ target = va) \/
     exists fault,
       scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = Some fault /\
       target = scalar_fault_address va pa fault /\
       sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true).
Proof.
  intros board cfg handle bus mem cs priv eff Hsize Hlen Hhart Hcache Hpaging Hsatp Hcontrols
    Hlegal Hinfo Hgva Hroute Htranslated Hactual.
  rewrite Hinfo in Htranslated.
  destruct (scalar_exact_board_translation_reflects ram_size 0 h s rom ram AccStore va
    (Values.Ok (physical, pbmt, tt)) translated t_translate
    Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Sv39PermStore Htranslated)
    as (walk & [pa tlb'|exc] & Hsource & Hwalk & _ & Hresult).
  2: { destruct Hresult as (context & fault & Herror & _). discriminate Herror. }
  destruct Hresult as (Haddress & Hmemory & Hbody & Hbody_cache & Hframe).
  injection Haddress as Haddress Hpbmt. subst physical pbmt.
  destruct translated as [body body_mem]. cbn in Hmemory. subst body_mem.
  pose proof (scalar_exact_board_sv39_controls_after_translation ram_size s body Hframe Hcontrols)
    as Hbody_controls.
  pose proof (scalar_paging_registers_from_hart (set_tlb h tlb') body eff Hbody Hpaging Hsatp)
    as Hprofile.
  destruct (sail_scalar_is_vmem_active_board board mem cs eff body Hprofile) as (t_paging & Hpaging_run).
  rewrite <- Hinfo in Hpaging_run.
  destruct Hbody_controls as [Htable Hhtif _ _ _].
  destruct (scalar_exact_board_translated_write_protection_error_reflects ram_size
    cs priv (hart_tlb h) tlb' s body rom ram va pa len ai payload walk t_translate t_paging
    error final trace Hsize Hlen Htable Hhtif Hinfo Hgva (R_hart_pmp _ _ Hbody)
    Hlegal (Hroute pa walk tlb' Hsource Hwalk) Hsource Htranslated Hpaging_run Hactual)
    as (target & Hranged_fault & Herror & Hfinal & Hclassification).
  exists pa, target, tlb', walk, body.
  exact (conj Hsource (conj Hwalk (conj Hfinal (conj Hbody
    (conj Hbody_cache (conj Hframe (conj Herror Hclassification))))))).
Qed.

Local Lemma scalar_split_store_translation_error_has_context
    h s rom ram va width ai (payload : mword (8 * width)) outcome final trace exc walk :
  let mem := mkSailPhysicalMemory rom ram in
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv (effective_priv (hart_csr h) (hart_priv h) AccStore) ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  translate_addr_direct cfg (hart_csr h) (hart_tlb h) (hart_priv h) AccStore va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
  sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) width payload
    (ST.Store ST.Data) ai false false false) (s, mem) (Values.Err outcome) final trace ->
  exists exception,
    scalar_address_exception exc exception /\
    outcome = ST.Trap (ST.register_lookup sail_priv_reg s,
      scalar_address_exception_context exception va, sail_pc s).
Proof.
  intros mem Hinfo Hhart Hcache Hcontrols Hpaging Hsatp Hlegal Htranslate Hwalk Hactual.
  destruct (scalar_exact_board_store_translation_fault_context h s rom ram va walk exc
    Hhart Hcache Hcontrols Hpaging Hsatp Hlegal Htranslate Hwalk)
    as (exception & t_context & Hkind & Hcanonical_context & _).
  assert (Htrap_return : exists tr,
    sail_run handle (Sail.trap (scalar_address_exception_context exception va)) (s, mem)
      (ST.Trap (ST.register_lookup sail_priv_reg s,
        scalar_address_exception_context exception va, sail_pc s)) (s, mem) tr).
  { unfold Sail.trap, sail_priv_reg, sail_pc. eexists.
    econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap_return as [t_expected Htrap_return].
  rewrite <- Hinfo in Hcanonical_context.
  pose proof (sail_translate_and_write_scalar_translation_fault handle va width payload ai
    (scalar_address_exception_context exception va) (s, mem) (s, mem) (s, mem)
    (ST.Trap (ST.register_lookup sail_priv_reg s,
      scalar_address_exception_context exception va, sail_pc s)) t_context t_expected
    Hcanonical_context Htrap_return) as Hexpected.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hexpected) as (Hresult & _).
  injection Hresult as Hinner.
  now exists exception.
Qed.

Local Lemma scalar_split_store_low_write_preserves_icache ram ic pa first w value :
  let len := Z.to_nat first in
  let bytes := firstn len (word_to_le_bytes w value) in
  0 < first < width_bytes_Z w ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
  icache_byte_matches_ram ram ic ->
  (forall addr b, ic !! addr = Some b ->
    bv_unsigned addr < bv_unsigned pa \/ bv_unsigned pa + first <= bv_unsigned addr) ->
  icache_byte_matches_ram (mem_write_bytes ram pa bytes) ic.
Proof.
  intros len bytes Hfirst Hrange Hcoherent Hdisjoint addr b Hhit.
  assert (Hlength : Z.of_nat (length bytes) = first).
  { unfold bytes, len. rewrite length_firstn, length_word_to_le_bytes.
    replace (width_bytes w) with (Z.to_nat (width_bytes_Z w)) by (destruct w; reflexivity).
    rewrite Nat.min_l by (apply Z2Nat.inj_le; lia).
    apply Z2Nat.id. lia. }
  rewrite mem_write_bytes_frame.
  - exact (Hcoherent addr b Hhit).
  - rewrite Hlength. unfold sail_physical_byte_range in Hrange.
    apply bool_decide_eq_true_1 in Hrange.
    assert (Hlen : Z.of_nat len = first) by (unfold len; apply Z2Nat.id; lia).
    change (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + Z.of_nat len <= 0x100000000) in Hrange.
    rewrite Hlen in Hrange.
    change (bv_unsigned pa + first < 18446744073709551616). lia.
  - rewrite Hlength. exact (Hdisjoint addr b Hhit).
Qed.

Theorem scalar_exact_board_split_store_fault_data_from_actual
    h s rom ram rs1 rs2 (imm : bv 12) w first outcome final trace ic :
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let width := width_bytes_Z w in
  let va_high := @add_vec_int 64 va first in
  let second := width - first in
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat second in
  let payload := scalar_store_payload w (read_xreg h rs2) in
  let low_bytes := firstn len_low (word_to_le_bytes w (read_xreg h rs2)) in
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len_low = true) ->
  (forall pa_low mid_tlb walk_low,
    let mid_ram := mem_write_bytes ram pa_low low_bytes in
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
    bus_txns_step bus walk_low ram ram ->
    forall pa walk tlb',
      translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk (TransOk pa tlb') ->
      bus_txns_step bus walk mid_ram mid_ram ->
      pma_check_range cfg pa second AccStore false false = None \/
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len_high = true) ->
  icache_byte_matches_ram ram ic ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    forall addr b, ic !! addr = Some b ->
      bv_unsigned addr < bv_unsigned pa \/ bv_unsigned pa + first <= bv_unsigned addr) ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) width payload
      (ST.Store ST.Data) false false false)
    (s, mem) (Values.Err outcome) final trace ->
  exists exc exception target data_tlb data_txns data_ram body,
    scalar_address_exception exc exception /\
    outcome = Sail.with_excinst_offset
      (ST.Trap (ST.register_lookup sail_priv_reg body,
        scalar_address_exception_context exception target, sail_pc body)) (ST.Virtaddr va) /\
    store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w
      (word_to_le_bytes w (read_xreg h rs2)) data_txns
      (StoreFault exc target [] data_tlb) /\
    bus_txns_step bus data_txns ram data_ram /\
    Forall scalar_ram_load_store_success data_txns /\
    final = (body, mkSailPhysicalMemory rom data_ram) /\
    R_hart (set_tlb h data_tlb) body /\
    R_scalar_direct_translation_cache data_tlb body /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r s) /\
    icache_byte_matches_ram data_ram ic.
Proof.
  intros mem cs priv eff va width va_high second len_low len_high payload low_bytes
    Hbounds Hsplit Hactive Hentry Hcache Hpaging Hsatp Hcontrols Hlegal Hstatus Hpmm
    Hroute_low Hroute_high Hcoherent Hdisjoint Hvirtual.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hwidth_low : Z.of_nat len_low = first) by (unfold len_low; apply Z2Nat.id; lia).
  assert (Hwidth_high : Z.of_nat len_high = second) by (unfold len_high, second; apply Z2Nat.id; lia).
  assert (Hlen_low : (1 <= len_low <= 8)%nat).
  { split; apply Nat2Z.inj_le; rewrite Hwidth_low; lia. }
  assert (Hlen_high : (1 <= len_high <= 8)%nat).
  { split; apply Nat2Z.inj_le; rewrite Hwidth_high; unfold second; lia. }
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  set (low_piece := scalar_virtual_store_piece width payload 0 first).
  set (high_piece := scalar_virtual_store_piece width payload first second).
  assert (Hallow_low : forall stored low_final low_trace,
    sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
      (ST.Store ST.Data) ai false false false) (s, mem) (Values.Ok stored) low_final low_trace ->
    forall pa walk data_tlb,
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa data_tlb) ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa).
  { intros stored low_final low_trace _ pa walk data_tlb Hlow Hwalk.
    pose proof (Hroute_low pa walk data_tlb Hlow Hwalk) as Hrange.
    unfold sail_physical_byte_range in Hrange.
    apply bool_decide_eq_true_1 in Hrange as [Hbase _]. exact Hbase. }
  destruct (scalar_exact_board_split_store_virtual_translation_fault_reflects_with_low_success_route
    0x80000000 h s rom ram rs1 imm w first payload outcome
    final trace Hsize Hbounds Hsplit Hactive Hentry Hcache Hpaging Hsatp Hcontrols Hlegal
    Hstatus Hpmm Hallow_low Hvirtual)
    as (error & ti & ta & tw & tpre & tpaging & _ & _ & _ & Hresult & _ & _ & _ & Hphase).
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hplan).
  fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  change (scalar_virtual_ranges true va w =
    if true && (0 <? second) then [(va, len_low); (va_high, len_high)] else [(va, width_bytes w)])
    in Hplan.
  assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hmisalign : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate Hplan. }
  pose proof (scalar_store_payload_agrees w (read_xreg h rs2)) as Hbytes.
  fold width payload in Hbytes.
  destruct Hphase as [Hlow | [Hhigh | [Hphysical_low | Hphysical_high]]].
  - destruct Hlow as (reported & exc & walk & tlow & Htranslate & Hstore & Hwalk & Hfinal &
      _ & _ & Hlow_run & _).
    destruct (scalar_split_store_translation_error_has_context h s rom ram va first ai low_piece
      error final tlow exc walk eq_refl Hentry Hcache Hcontrols Hpaging Hsatp Hlegal
      Htranslate Hwalk Hlow_run) as (exception & Hkind & Hinner).
    pose proof (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs
      (hart_tlb h) priv AccStore va walk exc ram Hsize Htranslate Hwalk) as Hsafe.
    exists exc, exception, va, (hart_tlb h), walk, ram, s.
    split; [exact Hkind|]. split; [now rewrite Hresult, Hinner|].
    split; [rewrite <- Hbytes; exact Hstore|]. split; [exact Hwalk|].
    split; [exact Hsafe|]. split; [exact Hfinal|].
    replace (set_tlb h (hart_tlb h)) with h by (destruct h; reflexivity).
    exact (conj Hentry (conj Hcache (conj (fun _ _ => eq_refl) Hcoherent))).
  - destruct Hhigh as (pa_low & mid_regs & mid_tlb & reported & exc & walk_low & walk_high
      & tlow & thigh & Hlow & Hwalk_low & Hdrain & Hhigh & Hwalk_high & Hstore & Hbus &
      Hfinal & _ & _ & Hmid_rel & Hmid_cache & Hframe & Hlow_run & Hhigh_run & _).
    set (body_ram := mem_write_bytes ram pa_low
      (firstn len_low (bv_to_little_endian width 8 (bv_unsigned payload)))).
    assert (Hbody_ram : body_ram = mem_write_bytes ram pa_low low_bytes).
    { unfold body_ram, low_bytes. rewrite <- Hbytes. reflexivity. }
    pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 s mid_regs
      Hframe Hcontrols) as Hmid_controls.
    destruct (scalar_split_store_translation_error_has_context (set_tlb h mid_tlb) mid_regs rom
      body_ram va_high second ai high_piece error final thigh exc walk_high eq_refl Hmid_rel
      Hmid_cache Hmid_controls Hpaging Hsatp Hlegal Hhigh Hwalk_high Hhigh_run)
      as (exception & Hkind & Hinner).
    pose proof (scalar_direct_success_translation_load_store_trace cfg cs (hart_tlb h) priv
      AccStore va walk_low pa_low mid_tlb Hlow) as Hlow_safe.
    pose proof (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs mid_tlb
      priv AccStore va_high walk_high exc body_ram Hsize Hhigh Hwalk_high) as Hhigh_safe.
    destruct (ScalarAccessBoardExactPmaObservedSplitStoreTranslationTrap.scalar_exact_board_reflected_store_low_write_permissions
      0x80000000 h s rom ram va len_low first ai low_piece pa_low mid_tlb walk_low _ tlow
      Hsize Hwidth_low Hlen_low Hentry Hcache Hpaging Hsatp Hcontrols Hlegal eq_refl
      (fun pa0 walk0 tlb0 Htr Hbus =>
        Hallow_low true _ tlow Hlow_run pa0 walk0 tlb0 Htr Hbus)
      Hlow Hwalk_low Hlow_run) as (_ & Hrange_low).
    assert (Hcache_frame : icache_byte_matches_ram body_ram ic).
    { rewrite Hbody_ram.
      exact (scalar_split_store_low_write_preserves_icache ram ic pa_low first w (read_xreg h rs2)
        Hbounds Hrange_low Hcoherent (Hdisjoint pa_low walk_low mid_tlb Hlow Hwalk_low)). }
    change (final = (mid_regs, mkSailPhysicalMemory rom body_ram)) in Hfinal.
    exists exc, exception, va_high, mid_tlb,
      (walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ walk_high), body_ram, mid_regs.
    split; [exact Hkind|]. split; [now rewrite Hresult, Hinner|].
    split.
    { unfold low_bytes. rewrite <- Hbytes. exact Hstore. }
    split.
    { rewrite Hbody_ram. unfold low_bytes. rewrite <- Hbytes. exact Hbus. }
    split.
    { apply Forall_app. split; [exact Hlow_safe|].
      apply Forall_app. split; [apply scalar_drain_trace_succeeds|exact Hhigh_safe]. }
    exact (conj Hfinal (conj Hmid_rel (conj Hmid_cache (conj Hframe Hcache_frame)))).
  - destruct Hphysical_low as (pa & pbmt & translated & t_translate & tlow & Hlow_run & Htranslated & _).
    destruct (ScalarAccessBoardExactPmaSplitStoreTranslationFaultReflect.scalar_split_store_fragment_error_at_nat_width
      handle (ST.Virtaddr va) ai len_low first low_piece (s, mem) error final tlow
      Hwidth_low Hlow_run) as (low_payload & Hfragment).
    destruct (scalar_exact_board_translated_store_fragment_physical_fault_context 0x80000000
      h s rom ram va len_low ai low_payload pa pbmt translated t_translate error final tlow
      Hsize Hlen_low Hentry Hcache Hpaging Hsatp Hcontrols Hlegal eq_refl Hgva
      (fun pa0 walk0 tlb0 Htr Hbus => or_intror (Hroute_low pa0 walk0 tlb0 Htr Hbus))
      Htranslated Hfragment)
      as (pa' & target & tlb' & walk & body & Hsource & Hwalk & Hfinal & Hbody &
        Hbody_cache & Hframe & Hinner & Hprotection).
    pose proof (scalar_direct_success_translation_load_store_trace cfg cs (hart_tlb h) priv AccStore
      va walk pa' tlb' Hsource) as Hsafe.
    exists ExcStoreAccessFault, (ST.E_SAMO_Access_Fault tt), target, tlb', walk, ram, body.
    split; [constructor|]. split; [now rewrite Hresult, Hinner|].
    split.
    { unfold store_scalar_using. change (cfg_sail_scalar_access cfg) with true.
      rewrite Hmisalign. cbn [negb andb].
      change (scalar_write_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
        (scalar_virtual_ranges (translation_active cs eff) va w)
        (word_to_le_bytes w (read_xreg h rs2)) walk (StoreFault ExcStoreAccessFault target [] tlb')).
      rewrite Hactive, Hplan.
      exact (ScalarAccessBoardExactPmaSplitStoreAccessFaultFromActual.scalar_split_store_protection_range_source
        h s (hart_tlb h) va len_low pa' tlb' walk (word_to_le_bytes w (read_xreg h rs2))
        [(va_high, len_high)] target Hlen_low Hcontrols Hsource Hprotection). }
    exact (conj Hwalk (conj Hsafe (conj Hfinal (conj Hbody
      (conj Hbody_cache (conj Hframe Hcoherent)))))).
  - destruct Hphysical_high as (pa_low & mid_regs & mid_tlb & walk_low & tlow & pa & pbmt &
      translated & t_translate & thigh & Hlow & Hwalk_low & Hdrain & Hmid_rel & Hmid_cache & Hframe &
      Hlow_run & Hhigh_run & Htranslated & _).
    set (body_ram := mem_write_bytes ram pa_low
      (firstn len_low (bv_to_little_endian width 8 (bv_unsigned payload)))).
    set (body_mem := mkSailPhysicalMemory rom body_ram).
    assert (Hbody_ram : body_ram = mem_write_bytes ram pa_low low_bytes).
    { unfold body_ram, low_bytes. rewrite <- Hbytes. reflexivity. }
    pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 s mid_regs
      Hframe Hcontrols) as Hmid_controls.
    destruct (ScalarAccessBoardExactPmaSplitStoreTranslationFaultReflect.scalar_split_store_fragment_error_at_nat_width
      handle (ST.Virtaddr va_high) ai len_high second high_piece (mid_regs, body_mem) error final
      thigh Hwidth_high Hhigh_run) as (high_payload & Hfragment).
    assert (Hphysical_route : forall pa0 walk0 tlb0,
      translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk0 (TransOk pa0 tlb0) ->
      bus_txns_step bus walk0 body_ram body_ram ->
      pma_check_range cfg pa0 (Z.of_nat len_high) AccStore false false = None \/
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa0 len_high = true).
    { intros pa0 walk0 tlb0 Htr Hserved.
      rewrite Hbody_ram in Hserved. rewrite Hwidth_high.
      exact (Hroute_high pa_low mid_tlb walk_low Hlow Hwalk_low pa0 walk0 tlb0 Htr Hserved). }
    destruct (scalar_exact_board_translated_store_fragment_physical_fault_context 0x80000000
      (set_tlb h mid_tlb) mid_regs rom body_ram va_high len_high ai high_payload pa pbmt
      translated t_translate error final thigh Hsize Hlen_high Hmid_rel Hmid_cache Hpaging Hsatp
      Hmid_controls Hlegal eq_refl Hgva Hphysical_route Htranslated Hfragment)
      as (pa' & target & tlb' & walk_high & body & Hsource & Hwalk_high & Hfinal & Hbody &
        Hbody_cache & Hframe_high & Hinner & Hprotection).
    destruct (ScalarAccessBoardExactPmaObservedSplitStoreTranslationTrap.scalar_exact_board_reflected_store_low_write_permissions
      0x80000000 h s rom ram va len_low first ai low_piece pa_low mid_tlb walk_low _ tlow
      Hsize Hwidth_low Hlen_low Hentry Hcache Hpaging Hsatp Hcontrols Hlegal eq_refl
      (fun pa0 walk0 tlb0 Htr Hbus =>
        Hallow_low true _ tlow Hlow_run pa0 walk0 tlb0 Htr Hbus)
      Hlow Hwalk_low Hlow_run) as (Hallow & Hrange_low).
    pose proof (proj1 (scalar_exact_board_ram_range_permissions 0x80000000 s pa_low len_low true
      Hsize Hlen_low Hrange_low (scalar_exact_board_sv39_pma _ _ Hcontrols))) as Hpma_low.
    set (bytes := word_to_le_bytes w (read_xreg h rs2)).
    set (drains := scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)).
    assert (Hhigh : scalar_write_ranges translate_addr_direct cfg cs priv [] mid_tlb
      [(va_high, len_high)] (skipn len_low bytes) walk_high
      (StoreFault ExcStoreAccessFault target [] tlb')).
    { exact (ScalarAccessBoardExactPmaSplitStoreAccessFaultFromActual.scalar_split_store_protection_range_source
        h mid_regs mid_tlb va_high len_high pa' tlb' walk_high (skipn len_low bytes) [] target
        Hlen_high Hmid_controls Hsource Hprotection). }
    pose proof (scalar_ram_write_range_prepend translate_addr_direct cfg cs priv
      (hart_tlb h) va pa_low len_low mid_tlb pma_ram_attrs bytes [(va_high, len_high)] walk_low walk_high
      (StoreFault ExcStoreAccessFault target [] tlb') Hlow Hpma_low eq_refl Hallow) as Hprepend.
    cbv zeta in Hprepend. cbn [scalar_commit_fragment fst snd] in Hprepend.
    specialize (Hprepend Hhigh).
    pose proof (scalar_direct_success_translation_load_store_trace cfg cs (hart_tlb h) priv
      AccStore va walk_low pa_low mid_tlb Hlow) as Hlow_safe.
    pose proof (scalar_direct_success_translation_load_store_trace cfg cs mid_tlb priv
      AccStore va_high walk_high pa' tlb' Hsource) as Hhigh_safe.
    assert (Hcache_frame : icache_byte_matches_ram body_ram ic).
    { rewrite Hbody_ram.
      exact (scalar_split_store_low_write_preserves_icache ram ic pa_low first w (read_xreg h rs2)
        Hbounds Hrange_low Hcoherent (Hdisjoint pa_low walk_low mid_tlb Hlow Hwalk_low)). }
    change (R_hart (set_tlb h tlb') body) in Hbody.
    assert (Hdata_frame : forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r s).
    { intros r Hneq. rewrite Hframe_high by exact Hneq. exact (Hframe r Hneq). }
    exists ExcStoreAccessFault, (ST.E_SAMO_Access_Fault tt), target, tlb',
      (walk_low ++ drains ++ walk_high), body_ram, body.
    split; [constructor|]. split; [now rewrite Hresult, Hinner|].
    split.
    { unfold store_scalar_using. change (cfg_sail_scalar_access cfg) with true.
      rewrite Hmisalign. cbn [negb andb].
      change (scalar_write_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
        (scalar_virtual_ranges (translation_active cs eff) va w)
        bytes (walk_low ++ drains ++ walk_high) (StoreFault ExcStoreAccessFault target [] tlb')).
      rewrite Hactive, Hplan. exact Hprepend. }
    split.
    { assert (Hdrain_source : bus_txns_step bus drains ram body_ram).
      { rewrite Hbody_ram. unfold drains, low_bytes, bytes. rewrite <- Hbytes. exact Hdrain. }
      apply bus_txns_step_append with (s1 := ram); [exact Hwalk_low|].
      apply bus_txns_step_append with (s1 := body_ram); [exact Hdrain_source|exact Hwalk_high]. }
    split.
    { apply Forall_app. split; [exact Hlow_safe|].
      apply Forall_app. split; [apply scalar_drain_trace_succeeds|exact Hhigh_safe]. }
    exact (conj Hfinal (conj Hbody (conj Hbody_cache (conj Hdata_frame Hcache_frame)))).
Qed.
