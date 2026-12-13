(** * Reflect actual split STORE translation faults before or after a low commit *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv ClockBridge PCBridge FenceEquiv
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv BoundaryOutcomeAgreement
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaStoreTranslationFaultReflect ScalarAccessBoardExactPmaSplitStoreWriteReflect
  ScalarAccessBoardExactPmaRamRange ScalarAccessBoardExactPmaTwoFragmentRamStoreFault
  ScalarAccessVirtualWrite ScalarAccessVirtualWriteSplitInversion ScalarAccessWriteRangeSource
  ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad ScalarAccessMisalignedRam
  MemComposition RamChunks.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_split_store_fragment_error_at_nat_width {S} (handle : effect_handler_on S)
    va ai len width (data : mword (8 * width)) state outcome final trace :
  Z.of_nat len = width ->
  sail_run handle (Sail.translate_and_write_value va width data (ST.Store ST.Data) ai false false false)
    state (Values.Err outcome) final trace ->
  exists payload : mword (8 * Z.of_nat len),
    sail_run handle (Sail.translate_and_write_value va (Z.of_nat len) payload
      (ST.Store ST.Data) ai false false false)
      state (Values.Err outcome) final trace.
Proof. intros <- Hrun. now exists data. Qed.

Theorem scalar_exact_board_split_store_translation_fault_reflects_with_low_success_route
    ram_size h s rom ram (va : vaddr) w ai first
    (data : mword (8 * width_bytes_Z w)) outcome final trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory rom ram in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let low_piece := scalar_virtual_store_piece width data 0 first in
  let high_piece := scalar_virtual_store_piece width data first second in
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat second in
  let bytes := bv_to_little_endian width 8 (bv_unsigned data) in
  let low_bytes := firstn len_low bytes in
  let reg := ST.R_Privilege ST.cur_privilege in
  0 < ram_size <= 0x80000000 ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls ram_size s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  (forall reported low_final low_trace,
    sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
      (ST.Store ST.Data) ai false false false) (s, mem) (Values.Ok reported) low_final low_trace ->
    forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Err outcome) final trace ->
  exists tpre tpaging,
    sail_run handle (ST.Defs.read_reg reg) (s, mem) (ST.register_lookup reg s) (s, mem) tpre /\
    sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) (s, mem) true (s, mem) tpaging /\
    ((exists context exc walk tlow,
        translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransFault exc) /\
        store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes walk
          (StoreFault exc va [] (hart_tlb h)) /\
        bus_txns_step bus walk ram ram /\
        final = (s, mem) /\
        outcome = ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s) /\
        sail_exception_outcome context = HTrap false (exception_code exc) va /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
          (ST.Store ST.Data) ai false false false) (s, mem) (Values.Err outcome) final tlow /\
        trace = tpre ++ tpaging ++ tlow) \/
     (exists pa_low mid_regs mid_tlb context exc walk_low walk_high tlow thigh,
        let mid_ram := mem_write_bytes ram pa_low low_bytes in
        let mid_mem := mkSailPhysicalMemory rom mid_ram in
        let low_drain := scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) in
        let txns := walk_low ++ low_drain ++ walk_high in
        translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
        bus_txns_step bus walk_low ram ram /\
        bus_txns_step bus low_drain ram mid_ram /\
        translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransFault exc) /\
        bus_txns_step bus walk_high mid_ram mid_ram /\
        store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes txns
          (StoreFault exc va_high [] mid_tlb) /\
        bus_txns_step bus txns ram mid_ram /\
        final = (mid_regs, mid_mem) /\
        outcome = ST.Trap (ST.register_lookup sail_priv_reg mid_regs, context, sail_pc mid_regs) /\
        sail_exception_outcome context = HTrap false (exception_code exc) va_high /\
        R_hart (set_tlb h mid_tlb) mid_regs /\
        R_scalar_direct_translation_cache mid_tlb mid_regs /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r mid_regs = ST.register_lookup r s) /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
          (ST.Store ST.Data) ai false false false) (s, mem) (Values.Ok true) (mid_regs, mid_mem) tlow /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va_high) second high_piece
          (ST.Store ST.Data) ai false false false)
          (mid_regs, mid_mem) (Values.Err outcome) final thigh /\
        trace = tpre ++ tpaging ++ tlow ++ thigh) \/
     (exists pa pbmt translated t_translate tlow,
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
          (ST.Store ST.Data) ai false false false) (s, mem) (Values.Err outcome) final tlow /\
        sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
          (s, mem) (Values.Ok (pa, pbmt, tt)) translated t_translate /\
        trace = tpre ++ tpaging ++ tlow) \/
     (exists pa_low mid_regs mid_tlb walk_low tlow pa pbmt translated t_translate thigh,
        let mid_ram := mem_write_bytes ram pa_low low_bytes in
        let mid_mem := mkSailPhysicalMemory rom mid_ram in
        translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
        bus_txns_step bus walk_low ram ram /\
        bus_txns_step bus (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)) ram mid_ram /\
        R_hart (set_tlb h mid_tlb) mid_regs /\
        R_scalar_direct_translation_cache mid_tlb mid_regs /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r mid_regs = ST.register_lookup r s) /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
          (ST.Store ST.Data) ai false false false) (s, mem) (Values.Ok true) (mid_regs, mid_mem) tlow /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va_high) second high_piece
          (ST.Store ST.Data) ai false false false)
          (mid_regs, mid_mem) (Values.Err outcome) final thigh /\
        sail_run handle (Sail.translateAddr (ST.Virtaddr va_high) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
          (mid_regs, mid_mem) (Values.Ok (pa, pbmt, tt)) translated t_translate /\
        trace = tpre ++ tpaging ++ tlow ++ thigh)).
Proof.
  intros board cfg handle base size bus cs priv eff mem width second va_high low_piece high_piece
    len_low len_high bytes low_bytes reg Hsize Hbounds Hsplit Hactive Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Hinfo Hroute Hactual.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hlen_low_Z : Z.of_nat len_low = first) by (unfold len_low; apply Z2Nat.id; lia).
  assert (Hlen_high_Z : Z.of_nat len_high = second) by (unfold len_high; apply Z2Nat.id; unfold second; lia).
  assert (Hlen_low : (1 <= len_low <= 8)%nat) by (split; apply Nat2Z.inj_le; rewrite Hlen_low_Z; lia).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s
    (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp)) as [tpaging Hpage].
  rewrite <- Hinfo, Hactive in Hpage.
  assert (Hpre : exists tr, sail_run handle (ST.Defs.read_reg reg)
    (s, mem) (ST.register_lookup reg s) (s, mem) tr)
      by (eexists; econstructor; [reflexivity|constructor]).
  destruct Hpre as [tpre Hpre].
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hplan).
  fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hodd : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate Hplan. }
  destruct (sail_vmem_write_addr_two_fragments_inversion board (ST.Virtaddr va) w ai first
    data (Values.Err outcome) (s, mem) final (ST.register_lookup reg s) tpre tpaging trace Hbounds
    Hpre ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl Hsplit Hpage Hactual)
    as [(err & tlow & Hlow_run & Hreported & Htrace)
      | (mid & low_commit & tlow & high_result & thigh & Hlow_run & Hhigh_run & Hreported & Htrace)].
  - injection Hreported as Herr. subst err.
    exists tpre, tpaging. split; [exact Hpre|]. split; [exact Hpage|].
    destruct (scalar_split_store_fragment_error_at_nat_width handle (ST.Virtaddr va)
      ai len_low first low_piece (s, mem) outcome final tlow Hlen_low_Z Hlow_run) as (payload & Hfragment).
    destruct (scalar_exact_board_translated_store_error_reflects_translation ram_size h s rom ram va
      len_low ai payload outcome final tlow Hsize Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo Hfragment)
      as [(context & exc & walk & t_translate & t_trap & _ & _ & _ & Hend & Houtcome & Hlabel
          & Htrans & Hbus & _ & Hfault_ranges)
        | (pa & pbmt & translated & t_translate & Htranslated)].
    + left.
      assert (Hfault : store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes walk
        (StoreFault exc va [] (hart_tlb h))).
      { apply (proj2 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
          va w bytes walk (StoreFault exc va [] (hart_tlb h)) eq_refl Hodd)).
        change (scalar_write_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
          (scalar_virtual_ranges (translation_active cs eff) va w) bytes walk
          (StoreFault exc va [] (hart_tlb h))).
        rewrite Hactive, Hplan. exact (Hfault_ranges [] [(va_high, len_high)] bytes). }
      exists context, exc, walk, tlow.
      exact (conj Htrans (conj Hfault (conj Hbus (conj Hend (conj Houtcome
        (conj Hlabel (conj Hlow_run Htrace))))))).
    + right. right. left. exists pa, pbmt, translated, t_translate, tlow.
      exact (conj Hlow_run (conj Htranslated Htrace)).
  - destruct high_result as [high_commit | error]; [discriminate Hreported|].
    injection Hreported as Herr. subst error.
    exists tpre, tpaging. split; [exact Hpre|]. split; [exact Hpage|].
    destruct (ScalarAccessBoardExactPmaSplitStoreWriteReflect.scalar_exact_board_store_fragment_write_reflects_at_width
      ram_size h s rom ram va len_low ai first low_piece low_commit mid tlow Hsize Hlen_low_Z Hlen_low
      Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo
      (Hroute low_commit mid tlow Hlow_run) Hlow_run)
      as (pa_low & mid_regs & mid_tlb & walk_low & Htrans_low & Hwalk_low & _ & Hdrain_low
        & Hmid & Hmid_rel & Hmid_cache & Hframe & Hallow_low & Hrange_low & Hcommit).
    subst low_commit.
    assert (Hlow_bytes : bv_to_little_endian first 8 (bv_unsigned low_piece) = low_bytes)
      by exact (scalar_split_store_low_piece_bytes width first data Hbounds).
    rewrite Hlow_bytes in Hdrain_low, Hmid.
    set (mid_ram := mem_write_bytes ram pa_low low_bytes).
    set (mid_mem := mkSailPhysicalMemory rom mid_ram).
    change (mid = (mid_regs, mid_mem)) in Hmid. subst mid.
    pose proof (scalar_exact_board_sv39_controls_after_translation ram_size s mid_regs
      Hframe Hcontrols) as Hcontrols_high.
    destruct (scalar_split_store_fragment_error_at_nat_width handle (ST.Virtaddr va_high)
      ai len_high second high_piece (mid_regs, mid_mem) outcome final thigh Hlen_high_Z Hhigh_run)
      as (payload & Hfragment).
    destruct (scalar_exact_board_translated_store_error_reflects_translation ram_size (set_tlb h mid_tlb)
      mid_regs rom mid_ram va_high len_high ai payload outcome final thigh
      Hsize Hmid_rel Hmid_cache Hpaging Hsatp Hcontrols_high Hlegal Hinfo Hfragment)
      as [(context & exc & walk_high & t_translate & t_trap & _ & _ & _ & Hend & Houtcome & Hlabel
          & Htrans_high & Hwalk_high & _ & Hfault_ranges)
        | (pa & pbmt & translated & t_translate & Htranslated)].
    + right. left.
      pose proof (scalar_exact_board_sv39_pma _ _ Hcontrols_high) as Htable_low.
      destruct (scalar_exact_board_ram_range_permissions ram_size mid_regs pa_low len_low true
        Hsize Hlen_low Hrange_low Htable_low) as (Hpma_low & _).
      set (low_drain := scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)).
      set (txns := walk_low ++ low_drain ++ walk_high).
      assert (Hsource : scalar_write_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
        (scalar_virtual_ranges (translation_active cs eff) va w) bytes txns (StoreFault exc va_high [] mid_tlb)).
      { rewrite Hactive, Hplan.
        pose proof (scalar_ram_write_range_prepend translate_addr_direct cfg cs priv (hart_tlb h)
          va pa_low len_low mid_tlb pma_ram_attrs bytes [(va_high, len_high)] walk_low walk_high
          (StoreFault exc va_high [] mid_tlb) Htrans_low Hpma_low eq_refl Hallow_low) as Hprepend.
        cbv zeta in Hprepend. cbn [scalar_commit_fragment fst snd] in Hprepend.
        exact (Hprepend (Hfault_ranges [] [] (skipn len_low bytes))). }
      assert (Hfault : store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes txns
        (StoreFault exc va_high [] mid_tlb)).
      { exact (proj2 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
          va w bytes txns (StoreFault exc va_high [] mid_tlb) eq_refl Hodd) Hsource). }
      assert (Hbus : bus_txns_step bus txns ram mid_ram).
      { unfold txns. apply bus_txns_step_append with (s1 := ram); [exact Hwalk_low|].
        now apply bus_txns_step_append with (s1 := mid_ram). }
      exists pa_low, mid_regs, mid_tlb, context, exc, walk_low, walk_high, tlow, thigh.
      split; [exact Htrans_low|]. split; [exact Hwalk_low|]. split; [exact Hdrain_low|].
      split; [exact Htrans_high|]. split; [exact Hwalk_high|]. split; [exact Hfault|].
      split; [exact Hbus|]. split; [exact Hend|]. split; [exact Houtcome|]. split; [exact Hlabel|].
      split; [exact Hmid_rel|]. split; [exact Hmid_cache|]. split; [exact Hframe|].
      exact (conj Hlow_run (conj Hhigh_run Htrace)).
    + right. right. right.
      exists pa_low, mid_regs, mid_tlb, walk_low, tlow, pa, pbmt, translated, t_translate, thigh.
      split; [exact Htrans_low|]. split; [exact Hwalk_low|]. split; [exact Hdrain_low|].
      split; [exact Hmid_rel|]. split; [exact Hmid_cache|]. split; [exact Hframe|].
      exact (conj Hlow_run (conj Hhigh_run (conj Htranslated Htrace))).
Qed.

Theorem scalar_exact_board_split_store_translation_fault_reflects
    ram_size h s rom ram (va : vaddr) w ai first
    (data : mword (8 * width_bytes_Z w)) outcome final trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let mem := mkSailPhysicalMemory rom ram in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let low_piece := scalar_virtual_store_piece width data 0 first in
  let high_piece := scalar_virtual_store_piece width data first second in
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat second in
  let bytes := bv_to_little_endian width 8 (bv_unsigned data) in
  let low_bytes := firstn len_low bytes in
  let reg := ST.R_Privilege ST.cur_privilege in
  0 < ram_size <= 0x80000000 ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls ram_size s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Err outcome) final trace ->
  exists tpre tpaging,
    sail_run handle (ST.Defs.read_reg reg) (s, mem) (ST.register_lookup reg s) (s, mem) tpre /\
    sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) (s, mem) true (s, mem) tpaging /\
    ((exists context exc walk tlow,
        translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransFault exc) /\
        store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes walk
          (StoreFault exc va [] (hart_tlb h)) /\
        bus_txns_step bus walk ram ram /\
        final = (s, mem) /\
        outcome = ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s) /\
        sail_exception_outcome context = HTrap false (exception_code exc) va /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
          (ST.Store ST.Data) ai false false false) (s, mem) (Values.Err outcome) final tlow /\
        trace = tpre ++ tpaging ++ tlow) \/
     (exists pa_low mid_regs mid_tlb context exc walk_low walk_high tlow thigh,
        let mid_ram := mem_write_bytes ram pa_low low_bytes in
        let mid_mem := mkSailPhysicalMemory rom mid_ram in
        let low_drain := scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) in
        let txns := walk_low ++ low_drain ++ walk_high in
        translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
        bus_txns_step bus walk_low ram ram /\
        bus_txns_step bus low_drain ram mid_ram /\
        translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransFault exc) /\
        bus_txns_step bus walk_high mid_ram mid_ram /\
        store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes txns
          (StoreFault exc va_high [] mid_tlb) /\
        bus_txns_step bus txns ram mid_ram /\
        final = (mid_regs, mid_mem) /\
        outcome = ST.Trap (ST.register_lookup sail_priv_reg mid_regs, context, sail_pc mid_regs) /\
        sail_exception_outcome context = HTrap false (exception_code exc) va_high /\
        R_hart (set_tlb h mid_tlb) mid_regs /\
        R_scalar_direct_translation_cache mid_tlb mid_regs /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r mid_regs = ST.register_lookup r s) /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
          (ST.Store ST.Data) ai false false false) (s, mem) (Values.Ok true) (mid_regs, mid_mem) tlow /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va_high) second high_piece
          (ST.Store ST.Data) ai false false false)
          (mid_regs, mid_mem) (Values.Err outcome) final thigh /\
        trace = tpre ++ tpaging ++ tlow ++ thigh) \/
     (exists pa pbmt translated t_translate tlow,
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
          (ST.Store ST.Data) ai false false false) (s, mem) (Values.Err outcome) final tlow /\
        sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
          (s, mem) (Values.Ok (pa, pbmt, tt)) translated t_translate /\
        trace = tpre ++ tpaging ++ tlow) \/
     (exists pa_low mid_regs mid_tlb walk_low tlow pa pbmt translated t_translate thigh,
        let mid_ram := mem_write_bytes ram pa_low low_bytes in
        let mid_mem := mkSailPhysicalMemory rom mid_ram in
        translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
        bus_txns_step bus walk_low ram ram /\
        bus_txns_step bus (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)) ram mid_ram /\
        R_hart (set_tlb h mid_tlb) mid_regs /\
        R_scalar_direct_translation_cache mid_tlb mid_regs /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r mid_regs = ST.register_lookup r s) /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va) first low_piece
          (ST.Store ST.Data) ai false false false) (s, mem) (Values.Ok true) (mid_regs, mid_mem) tlow /\
        sail_run handle (Sail.translate_and_write_value (ST.Virtaddr va_high) second high_piece
          (ST.Store ST.Data) ai false false false)
          (mid_regs, mid_mem) (Values.Err outcome) final thigh /\
        sail_run handle (Sail.translateAddr (ST.Virtaddr va_high) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
          (mid_regs, mid_mem) (Values.Ok (pa, pbmt, tt)) translated t_translate /\
        trace = tpre ++ tpaging ++ tlow ++ thigh)).
Proof.
  intros board cfg handle base size bus cs priv eff mem width second va_high low_piece high_piece
    len_low len_high bytes low_bytes reg Hsize Hbounds Hsplit Hactive Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Hinfo Hroute Hactual.
  exact (scalar_exact_board_split_store_translation_fault_reflects_with_low_success_route
    ram_size h s rom ram va w ai first data outcome final trace Hsize Hbounds Hsplit Hactive
    Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo (fun _ _ _ _ => Hroute) Hactual).
Qed.
