(** * Reflect an actual paged split RAM LOAD into two consecutive source reads *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv FenceEquiv
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache Sv39EquivPmpScan
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaLoadFragmentFromRamBase
  ScalarAccessBoardExactPmaTwoFragmentRamLoad ScalarAccessVirtualReadSplitInversion
  ScalarAccessVirtualRamReadSplit ScalarAccessVirtualReadPacking ScalarAccessSourceGeometry
  ScalarAccessSourceRamTrace ScalarAccessAlignedVirtualLoad ScalarAccessMisalignedRam
  ScalarAccessReadRam MemComposition RamChunks.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Local Lemma scalar_exact_board_load_fragment_read_reflects_at_width
    h s rom ram va pa len ai width (payload : mword (8 * width)) final trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory rom ram in
  Z.of_nat len = width ->
  (1 <= len <= 8)%nat ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  0x80000000 <= bv_unsigned pa ->
  sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) width
    (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (ST.Physaddr pa, payload)) final trace ->
  exists s' tlb' walk reads,
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] (hart_tlb h) [(va, len)]
      (walk ++ reads) (LoadOk (mem_read_bytes ram pa len) tlb') /\
    bus_txns_step bus (walk ++ reads) ram ram /\
    Forall scalar_ram_load_store_success (walk ++ reads) /\
    bv_unsigned payload = little_endian_to_bv 8 (mem_read_bytes ram pa len) /\
    final = (s', mem) /\
    R_hart (set_tlb h tlb') s' /\
    R_scalar_direct_translation_cache tlb' s' /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r s' = ST.register_lookup r s).
Proof.
  intros cs priv eff mem Hwidth Hlen Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo Hbase Hrun.
  subst width.
  destruct (scalar_exact_board_load_fragment_read_reflects_from_ram_base
    h s rom ram va pa len ai payload final trace
    ltac:(lia) Hlen Hhart Hcache Hpaging Hsatp Hcontrols Hlegal Hinfo (fun _ _ _ _ => Hbase) Hrun)
    as (s' & tlb' & walk & reads & Hsrc & Hrange_src & Hbus & Hsuccess & Hpayload & Hfinal & Hrel & Hcache' & Hframe).
  assert (Hdata : bv_unsigned payload = little_endian_to_bv 8 (mem_read_bytes ram pa len)).
  { rewrite Hpayload. unfold scalar_ram_read_payload.
    exact (ScalarAccessBoardExactPmaTwoFragmentRamLoad.scalar_ram_read_fragment_payload_unsigned
      ram pa len (Z.of_nat len) eq_refl). }
  exists s', tlb', walk, reads.
  exact (conj Hsrc (conj Hrange_src (conj Hbus (conj Hsuccess (conj Hdata
    (conj Hfinal (conj Hrel (conj Hcache' Hframe)))))))).
Qed.

Theorem scalar_exact_board_split_load_read_reflects
    h s rom ram (va : vaddr) w ai first (payload : mword (8 * width_bytes_Z w)) final trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory rom ram in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let lo := Z.to_nat first in
  let hi := Z.to_nat second in
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  (forall pa data low_end low_trace,
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
      (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok (ST.Physaddr pa, data)) low_end low_trace ->
    0x80000000 <= bv_unsigned pa) ->
  (forall mid mid_tlb pa data high_end high_trace,
    R_hart (set_tlb h mid_tlb) mid ->
    R_scalar_direct_translation_cache mid_tlb mid ->
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va_high) second
      (ST.Load ST.Data) ai false false false)
      (mid, mem) (Values.Ok (ST.Physaddr pa, data)) high_end high_trace ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok payload) final trace ->
  exists pa_low pa_high mid_tlb final_tlb walk_low reads_low walk_high reads_high mid_regs final_regs,
    let bytes := mem_read_bytes ram pa_low lo ++ mem_read_bytes ram pa_high hi in
    let txns := (walk_low ++ reads_low) ++ (walk_high ++ reads_high) in
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
    translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransOk pa_high final_tlb) /\
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w txns (LoadOk bytes final_tlb) /\
    bus_txns_step bus txns ram ram /\
    Forall scalar_ram_load_store_success txns /\
    payload = Z_to_bv _ (little_endian_to_bv 8 bytes) /\
    final = (final_regs, mem) /\
    R_hart (set_tlb h mid_tlb) mid_regs /\
    R_scalar_direct_translation_cache mid_tlb mid_regs /\
    R_hart (set_tlb h final_tlb) final_regs /\
    R_scalar_direct_translation_cache final_tlb final_regs /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r final_regs = ST.register_lookup r s).
Proof.
  intros cs priv eff mem width second va_high lo hi Hbounds Hsplit Hactive Hhart Hcache
    Hpaging Hsatp Hcontrols Hlegal Hinfo Hallow_low Hallow_high Hrun.
  assert (Hwidth : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hlo_nat : Z.of_nat lo = first) by (unfold lo; apply Z2Nat.id; lia).
  assert (Hhi_nat : Z.of_nat hi = second) by (unfold hi; apply Z2Nat.id; unfold second; lia).
  assert (Hlo : (1 <= lo <= 8)%nat) by (split; apply Nat2Z.inj_le; rewrite Hlo_nat; lia).
  assert (Hhi : (1 <= hi <= 8)%nat) by (split; apply Nat2Z.inj_le; rewrite Hhi_nat; unfold second; lia).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s
    (scalar_paging_registers_from_hart h s eff Hhart Hpaging Hsatp)) as [tpage Hpage].
  rewrite <- Hinfo, Hactive in Hpage.
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists tpre, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) tpre)
    by (eexists; econstructor; [reflexivity|constructor]).
  destruct Hpre as [tpre Hpre].
  destruct (sail_vmem_read_addr_two_fragments_success_inversion board (ST.Virtaddr va) w ai
    first payload (s, mem) final current tpre tpage trace Hbounds Hpre
    ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl Hsplit Hpage
    ltac:(intros; apply MemComposition.memory_trigger_after_disabled) Hrun)
    as ([pa_low] & low & [pa_high] & high & mid & tlow & thigh & post_priv & tpost
      & Hlow_run & Hhigh_run & _ & Hpacked & _).
  pose proof (Hallow_low pa_low low mid tlow Hlow_run) as Hlow_ram.
  destruct (scalar_exact_board_load_fragment_read_reflects_at_width h s rom ram
    va pa_low lo ai first low mid tlow Hlo_nat Hlo Hhart Hcache Hpaging Hsatp Hcontrols Hlegal
    Hinfo Hlow_ram Hlow_run)
    as (mid_regs & mid_tlb & walk_low & reads_low & Htrans_low & Hsource_low & Hbus_low & Hsuccess_low
      & Hdata_low & Hmid & Hmid_rel & Hmid_cache & Hframe_low).
  subst mid.
  pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 s mid_regs
    Hframe_low Hcontrols) as Hcontrols_high.
  pose proof (Hallow_high mid_regs mid_tlb pa_high high final thigh Hmid_rel Hmid_cache Hhigh_run)
    as Hhigh_ram.
  destruct (scalar_exact_board_load_fragment_read_reflects_at_width (set_tlb h mid_tlb) mid_regs rom ram
    va_high pa_high hi ai second high final thigh Hhi_nat Hhi Hmid_rel Hmid_cache Hpaging Hsatp
    Hcontrols_high Hlegal Hinfo Hhigh_ram Hhigh_run)
    as (final_regs & final_tlb & walk_high & reads_high & Htrans_high & Hsource_high & Hbus_high & Hsuccess_high
      & Hdata_high & Hend & Hfinal_rel & Hfinal_cache & Hframe_high).
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hplan).
  fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hodd : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate Hplan. }
  set (bytes_low := mem_read_bytes ram pa_low lo).
  set (bytes_high := mem_read_bytes ram pa_high hi).
  set (txns := (walk_low ++ reads_low) ++ (walk_high ++ reads_high)).
  assert (Hread_ranges : scalar_read_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
    (scalar_virtual_ranges (translation_active cs eff) va w) txns
    (LoadOk (bytes_low ++ bytes_high) final_tlb)).
  { rewrite Hactive, Hplan.
    exact (ScalarAccessVirtualRamReadSplit.scalar_read_ranges_cons_success
      translate_addr_direct cfg cs priv [] (hart_tlb h) mid_tlb va lo
      (walk_low ++ reads_low) bytes_low [(va_high, hi)] (walk_high ++ reads_high) _
      Hsource_low Hsource_high). }
  assert (Hload : load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w txns
    (LoadOk (bytes_low ++ bytes_high) final_tlb)).
  { apply (proj2 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv [] (hart_tlb h)
      va w txns (LoadOk (bytes_low ++ bytes_high) final_tlb) eq_refl Hodd)).
    exact Hread_ranges. }
  assert (Hlength : Z.of_nat (length bytes_low) = first).
  { unfold bytes_low. now rewrite length_mem_read_bytes. }
  pose proof (scalar_read_join_fragments_bytes w first low high bytes_low bytes_high
    Hbounds Hlength Hdata_low Hdata_high) as Hjoin.
  exists pa_low, pa_high, mid_tlb, final_tlb, walk_low, reads_low, walk_high, reads_high, mid_regs, final_regs.
  cbn beta zeta. split; [exact Htrans_low|]. split; [exact Htrans_high|]. split; [exact Hload|].
  split.
  { unfold txns. eapply bus_txns_step_append; eassumption. }
  split; [apply Forall_app; exact (conj Hsuccess_low Hsuccess_high)|].
  split; [exact (eq_trans Hpacked Hjoin)|]. split; [exact Hend|].
  split; [exact Hmid_rel|]. split; [exact Hmid_cache|]. split; [exact Hfinal_rel|].
  split; [exact Hfinal_cache|].
  intros r Hneq. rewrite Hframe_high, Hframe_low by exact Hneq. reflexivity.
Qed.
