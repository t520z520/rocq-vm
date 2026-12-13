(** * Reflect an actual split RAM STORE with the low bytes committed before the high walk *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv FenceEquiv
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaStoreFragmentWriteReflect ScalarAccessBoardExactPmaRamRange
  ScalarAccessBoardExactPmaStoreFragmentFromRamBase
  ScalarAccessBoardExactPmaTwoFragmentRamStore ScalarAccessBoardExactPmaTwoFragmentRamStoreFault
  ScalarAccessVirtualWrite ScalarAccessVirtualWriteSplitInversion ScalarAccessWriteRangeSource
  ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad ScalarAccessMisalignedRam
  ScalarAccessSourceRamTrace MemComposition RamChunks.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_exact_board_store_fragment_write_reflects_at_width
    ram_size h s rom ram va len ai bytes_width (data : mword (8 * bytes_width)) reported final trace :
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
  let bytes := bv_to_little_endian bytes_width 8 (bv_unsigned data) in
  0 < ram_size <= 0x80000000 ->
  Z.of_nat len = bytes_width ->
  (1 <= len <= 8)%nat ->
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
  sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) bytes_width data (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Ok reported) final trace ->
  exists pa s' tlb' walk,
    let buffer := sbuf_enqueue_bytes_aux pa bytes in
    let final_ram := mem_write_bytes ram pa bytes in
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') /\
    bus_txns_step bus walk ram ram /\
    scalar_write_ranges translate_addr_direct cfg cs priv [] (hart_tlb h) [(va, len)]
      bytes walk (StoreOk buffer tlb') /\
    bus_txns_step bus (scalar_drain_txns buffer) ram final_ram /\
    final = (s', mkSailPhysicalMemory rom final_ram) /\
    R_hart (set_tlb h tlb') s' /\
    R_scalar_direct_translation_cache tlb' s' /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r s' = ST.register_lookup r s) /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None /\
    sail_physical_byte_range base size pa len = true /\
    reported = true.
Proof.
  intros board cfg handle base size bus cs priv eff mem bytes Hsize Hwidth Hlen
    Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo Hroute Hrun.
  subst bytes_width.
  pose proof (scalar_exact_board_observed_store_fragment_route_from_ram_base
    ram_size h s rom ram va len ai data reported final trace Hsize Hlen Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Hinfo Hroute Hrun) as Hallowed.
  destruct (scalar_exact_board_observed_store_fragment_write_reflects
    ram_size h s rom ram va len ai data reported final trace Hsize Hlen Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Hinfo Hallowed Hrun)
    as (pa & s' & tlb' & walk & translate_trace & writes_trace & _ & Htrans & _ & Hwalk
      & Hsource & Hdrain & _ & Hreported & Hend & _ & Hrel & Hcache_out & Hframe).
  exists pa, s', tlb', walk.
  destruct (Hallowed pa walk tlb' Htrans Hwalk) as (Hpermit & Hcontained).
  exact (conj Htrans (conj Hwalk (conj Hsource (conj Hdrain
    (conj Hend (conj Hrel (conj Hcache_out (conj Hframe
      (conj Hpermit (conj Hcontained Hreported)))))))))).
Qed.

Definition scalar_exact_board_split_store_reflection
    ram_size h s rom ram (va : vaddr) w first bytes (final : ST.regstate * SailPhysicalMemory) : Prop :=
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let second := width_bytes_Z w - first in
  let va_high := @add_vec_int 64 va first in
  let low_bytes := firstn (Z.to_nat first) bytes in
  let high_bytes := skipn (Z.to_nat first) bytes in
  exists pa_low pa_high mid_regs final_regs mid_tlb final_tlb walk_low walk_high,
    let mid_ram := mem_write_bytes ram pa_low low_bytes in
    let final_ram := mem_write_bytes mid_ram pa_high high_bytes in
    let low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes in
    let high_buffer := sbuf_enqueue_bytes_aux pa_high high_bytes in
    let txns := walk_low ++ scalar_drain_txns low_buffer ++ walk_high in
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
    bus_txns_step bus walk_low ram ram /\
    bus_txns_step bus (scalar_drain_txns low_buffer) ram mid_ram /\
    translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high final_tlb) /\
    bus_txns_step bus walk_high mid_ram mid_ram /\
    store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes txns
      (StoreOk high_buffer final_tlb) /\
    bus_txns_step bus txns ram mid_ram /\
    bus_txns_step bus (scalar_drain_txns high_buffer) mid_ram final_ram /\
    bus_txns_step bus (txns ++ scalar_drain_txns high_buffer) ram final_ram /\
    Forall scalar_ram_load_store_success (txns ++ scalar_drain_txns high_buffer) /\
    final = (final_regs, mkSailPhysicalMemory rom final_ram) /\
    R_hart (set_tlb h mid_tlb) mid_regs /\
    R_scalar_direct_translation_cache mid_tlb mid_regs /\
    R_hart (set_tlb h final_tlb) final_regs /\
    R_scalar_direct_translation_cache final_tlb final_regs /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r final_regs = ST.register_lookup r s).

Theorem scalar_exact_board_split_store_write_reflects_reported
    ram_size h s rom ram (va : vaddr) w ai first
    (data : mword (8 * width_bytes_Z w)) reported final trace :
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
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat second in
  let bytes := bv_to_little_endian width 8 (bv_unsigned data) in
  let low_bytes := firstn len_low bytes in
  let high_bytes := skipn len_low bytes in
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
  (forall pa_low walk_low mid_tlb,
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
    bus_txns_step bus walk_low ram ram ->
    0x80000000 <= bv_unsigned pa_low) ->
  (forall pa_low walk_low mid_tlb,
    let mid_ram := mem_write_bytes ram pa_low low_bytes in
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
    bus_txns_step bus walk_low ram ram ->
    forall pa_high walk_high final_tlb,
      translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high final_tlb) ->
      bus_txns_step bus walk_high mid_ram mid_ram ->
      0x80000000 <= bv_unsigned pa_high) ->
  sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Ok reported) final trace ->
  reported = true /\
  scalar_exact_board_split_store_reflection ram_size h s rom ram va w first bytes final.
Proof.
  intros board cfg handle base size bus cs priv eff mem width second va_high len_low len_high
    bytes low_bytes high_bytes Hsize Hbounds Hsplit Hactive Hhart Hcache Hpaging Hsatp Hcontrols
    Hlegal Hinfo Hroute_low Hroute_high Hrun.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hlen_low_Z : Z.of_nat len_low = first) by (unfold len_low; apply Z2Nat.id; lia).
  assert (Hlen_high_Z : Z.of_nat len_high = second) by (unfold len_high; apply Z2Nat.id; unfold second; lia).
  assert (Hlen_low : (1 <= len_low <= 8)%nat) by (split; apply Nat2Z.inj_le; rewrite Hlen_low_Z; lia).
  assert (Hlen_high : (1 <= len_high <= 8)%nat)
    by (split; apply Nat2Z.inj_le; rewrite Hlen_high_Z; unfold second; lia).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s
    (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp)) as [tpage Hpage].
  rewrite <- Hinfo, Hactive in Hpage.
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists tr, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) tr)
    by (eexists; econstructor; [reflexivity|constructor]).
  destruct Hpre as [tpre Hpre].
  destruct (sail_vmem_write_addr_two_fragments_inversion board (ST.Virtaddr va) w ai first
    data (Values.Ok reported) (s, mem) final current tpre tpage trace Hbounds Hpre
    ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl Hsplit Hpage Hrun)
    as [(err & failed_trace & Hfailed & Houtcome & _)
      | (mid & low_commit & tlow & high_result & thigh & Hlow_run & Hhigh_run & Houtcome & _)].
  { discriminate Houtcome. }
  destruct high_result as [high_commit | error]; [|discriminate Houtcome].
  destruct (scalar_exact_board_store_fragment_write_reflects_at_width
    ram_size h s rom ram va len_low ai first (scalar_virtual_store_piece width data 0 first) low_commit mid tlow
    Hsize Hlen_low_Z Hlen_low Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo Hroute_low Hlow_run)
    as (pa_low & mid_regs & mid_tlb & walk_low & Htrans_low & Hwalk_low & _ & Hdrain_low
      & Hmid & Hmid_rel & Hmid_cache & Hframe_low & Hallow_low & Hrange_low & Hlow_commit).
  rewrite (scalar_split_store_low_piece_bytes width first data Hbounds) in Hdrain_low, Hmid.
  set (mid_ram := mem_write_bytes ram pa_low low_bytes).
  change (mid = (mid_regs, mkSailPhysicalMemory rom mid_ram)) in Hmid. subst mid.
  pose proof (scalar_exact_board_sv39_controls_after_translation ram_size s mid_regs
    Hframe_low Hcontrols) as Hcontrols_high.
  destruct (scalar_exact_board_store_fragment_write_reflects_at_width
    ram_size (set_tlb h mid_tlb) mid_regs rom mid_ram va_high len_high ai second
    (scalar_virtual_store_piece width data first second) high_commit final thigh
    Hsize Hlen_high_Z Hlen_high Hmid_rel Hmid_cache Hpaging Hsatp Hcontrols_high Hlegal Hinfo
    (Hroute_high pa_low walk_low mid_tlb Htrans_low Hwalk_low) Hhigh_run)
    as (pa_high & final_regs & final_tlb & walk_high & Htrans_high & Hwalk_high & Hsource_high
      & Hdrain_high & Hend & Hfinal_rel & Hfinal_cache & Hframe_high & _ & _ & Hhigh_commit).
  set (high_payload := bv_to_little_endian second 8
    (bv_unsigned (scalar_virtual_store_piece width data first second))).
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] mid_tlb [(va_high, len_high)]
    high_payload walk_high (StoreOk (sbuf_enqueue_bytes_aux pa_high high_payload) final_tlb))
    in Hsource_high.
  change (bus_txns_step bus (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_high high_payload))
    mid_ram (mem_write_bytes mid_ram pa_high high_payload)) in Hdrain_high.
  change (final = (final_regs, mkSailPhysicalMemory rom
    (mem_write_bytes mid_ram pa_high high_payload))) in Hend.
  assert (Hhigh_bytes : high_payload = high_bytes).
  { exact (scalar_split_store_high_piece_bytes width first data Hbounds). }
  rewrite Hhigh_bytes in Hsource_high, Hdrain_high, Hend.
  pose proof (scalar_exact_board_sv39_pma _ _ Hcontrols_high) as Htable_low.
  destruct (scalar_exact_board_ram_range_permissions ram_size mid_regs pa_low len_low true
    Hsize Hlen_low Hrange_low Htable_low) as (Hpma_low & _).
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hplan).
  fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hodd : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate Hplan. }
  set (low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes).
  set (high_buffer := sbuf_enqueue_bytes_aux pa_high high_bytes).
  set (txns := walk_low ++ scalar_drain_txns low_buffer ++ walk_high).
  assert (Hsource : scalar_write_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
    (scalar_virtual_ranges (translation_active cs eff) va w) bytes txns (StoreOk high_buffer final_tlb)).
  { rewrite Hactive, Hplan.
    pose proof (scalar_ram_write_range_prepend translate_addr_direct cfg cs priv (hart_tlb h)
      va pa_low len_low mid_tlb pma_ram_attrs bytes [(va_high, len_high)] walk_low walk_high
      (StoreOk high_buffer final_tlb) Htrans_low Hpma_low eq_refl Hallow_low) as Hprepend.
    cbv zeta in Hprepend. cbn [scalar_commit_fragment fst snd] in Hprepend.
    exact (Hprepend Hsource_high). }
  assert (Hstore : store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes txns
    (StoreOk high_buffer final_tlb)).
  { exact (proj2 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
      va w bytes txns (StoreOk high_buffer final_tlb) eq_refl Hodd) Hsource). }
  assert (Hdata_bus : bus_txns_step bus txns ram mid_ram).
  { unfold txns. apply bus_txns_step_append with (s1 := ram); [exact Hwalk_low|].
    now apply bus_txns_step_append with (s1 := mid_ram). }
  assert (Hsuccess : Forall scalar_ram_load_store_success (txns ++ scalar_drain_txns high_buffer)).
  { apply Forall_app. split; [|apply scalar_drain_trace_succeeds].
    unfold txns. apply Forall_app. split.
    - exact (scalar_direct_success_translation_load_store_trace
        cfg cs (hart_tlb h) priv AccStore va walk_low pa_low mid_tlb Htrans_low).
    - apply Forall_app. split; [apply scalar_drain_trace_succeeds|].
      exact (scalar_direct_success_translation_load_store_trace
        cfg cs mid_tlb priv AccStore va_high walk_high pa_high final_tlb Htrans_high). }
  split.
  { rewrite Hlow_commit, Hhigh_commit in Houtcome. now injection Houtcome. }
  exists pa_low, pa_high, mid_regs, final_regs, mid_tlb, final_tlb, walk_low, walk_high.
  cbn beta zeta. split; [exact Htrans_low|]. split; [exact Hwalk_low|]. split; [exact Hdrain_low|].
  split; [exact Htrans_high|]. split; [exact Hwalk_high|]. split; [exact Hstore|].
  split; [exact Hdata_bus|]. split; [exact Hdrain_high|].
  split; [eapply bus_txns_step_append; eassumption|]. split; [exact Hsuccess|].
  split; [exact Hend|]. split; [exact Hmid_rel|]. split; [exact Hmid_cache|].
  split; [exact Hfinal_rel|]. split; [exact Hfinal_cache|].
  intros r Hneq. rewrite Hframe_high, Hframe_low by exact Hneq. reflexivity.
Qed.

Theorem scalar_exact_board_split_store_write_reflects
    ram_size h s rom ram (va : vaddr) w ai first
    (data : mword (8 * width_bytes_Z w)) final trace :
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
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat second in
  let bytes := bv_to_little_endian width 8 (bv_unsigned data) in
  let low_bytes := firstn len_low bytes in
  let high_bytes := skipn len_low bytes in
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
  (forall pa_low walk_low mid_tlb,
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
    bus_txns_step bus walk_low ram ram ->
    sail_physical_byte_range base size pa_low len_low = true) ->
  (forall pa_low walk_low mid_tlb,
    let mid_ram := mem_write_bytes ram pa_low low_bytes in
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
    bus_txns_step bus walk_low ram ram ->
    forall pa_high walk_high final_tlb,
      translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high final_tlb) ->
      bus_txns_step bus walk_high mid_ram mid_ram ->
      sail_physical_byte_range base size pa_high len_high = true) ->
  sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Ok true) final trace ->
  exists pa_low pa_high mid_regs final_regs mid_tlb final_tlb walk_low walk_high,
    let mid_ram := mem_write_bytes ram pa_low low_bytes in
    let final_ram := mem_write_bytes mid_ram pa_high high_bytes in
    let low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes in
    let high_buffer := sbuf_enqueue_bytes_aux pa_high high_bytes in
    let txns := walk_low ++ scalar_drain_txns low_buffer ++ walk_high in
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
    bus_txns_step bus walk_low ram ram /\
    bus_txns_step bus (scalar_drain_txns low_buffer) ram mid_ram /\
    translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high final_tlb) /\
    bus_txns_step bus walk_high mid_ram mid_ram /\
    store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes txns
      (StoreOk high_buffer final_tlb) /\
    bus_txns_step bus txns ram mid_ram /\
    bus_txns_step bus (scalar_drain_txns high_buffer) mid_ram final_ram /\
    bus_txns_step bus (txns ++ scalar_drain_txns high_buffer) ram final_ram /\
    Forall scalar_ram_load_store_success (txns ++ scalar_drain_txns high_buffer) /\
    final = (final_regs, mkSailPhysicalMemory rom final_ram) /\
    R_hart (set_tlb h mid_tlb) mid_regs /\
    R_scalar_direct_translation_cache mid_tlb mid_regs /\
    R_hart (set_tlb h final_tlb) final_regs /\
    R_scalar_direct_translation_cache final_tlb final_regs /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r final_regs = ST.register_lookup r s).
Proof.
  intros board cfg handle base size bus cs priv eff mem width second va_high len_low len_high
    bytes low_bytes high_bytes Hsize Hbounds Hsplit Hactive Hhart Hcache Hpaging Hsatp Hcontrols
    Hlegal Hinfo Hroute_low Hroute_high Hrun.
  assert (Hbase_low : forall pa_low walk_low mid_tlb,
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
    bus_txns_step bus walk_low ram ram ->
    0x80000000 <= bv_unsigned pa_low).
  { intros pa_low walk_low mid_tlb Htrans Hwalk.
    specialize (Hroute_low pa_low walk_low mid_tlb Htrans Hwalk).
    unfold sail_physical_byte_range in Hroute_low. apply bool_decide_eq_true_1 in Hroute_low.
    exact (proj1 Hroute_low). }
  assert (Hbase_high : forall pa_low walk_low mid_tlb,
    let mid_ram := mem_write_bytes ram pa_low low_bytes in
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
    bus_txns_step bus walk_low ram ram ->
    forall pa_high walk_high final_tlb,
      translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransOk pa_high final_tlb) ->
      bus_txns_step bus walk_high mid_ram mid_ram ->
      0x80000000 <= bv_unsigned pa_high).
  { intros pa_low walk_low mid_tlb mid_ram Htrans_low Hwalk_low pa_high walk_high final_tlb Htrans_high Hwalk_high.
    specialize (Hroute_high pa_low walk_low mid_tlb Htrans_low Hwalk_low pa_high walk_high final_tlb Htrans_high Hwalk_high).
    unfold sail_physical_byte_range in Hroute_high. apply bool_decide_eq_true_1 in Hroute_high.
    exact (proj1 Hroute_high). }
  exact (proj2 (scalar_exact_board_split_store_write_reflects_reported
    ram_size h s rom ram va w ai first data true final trace Hsize Hbounds Hsplit Hactive Hhart Hcache
    Hpaging Hsatp Hcontrols Hlegal Hinfo Hbase_low Hbase_high Hrun)).
Qed.
