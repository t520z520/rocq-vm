(** * Composition of two successful translated RAM read fragments *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessVirtualRead ScalarAccessVirtualReadPacking
  ScalarAccessSourceGeometry MemComposition RamChunks.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_read_ranges_cons_success translate cfg cs priv sbuf tlb mid
    va len reads bytes rest tail result :
  scalar_read_ranges translate cfg cs priv sbuf tlb [(va, len)] reads (LoadOk bytes mid) ->
  scalar_read_ranges translate cfg cs priv sbuf mid rest tail result ->
  scalar_read_ranges translate cfg cs priv sbuf tlb ((va, len) :: rest) (reads ++ tail)
    (match result with
     | LoadOk later tlb' => LoadOk (bytes ++ later) tlb'
     | LoadFault exc fault tlb' => LoadFault exc fault tlb'
     end).
Proof.
  intros Hhead Hrest. inversion Hhead; subst; try discriminate.
  match goal with
  | H : scalar_read_ranges _ _ _ _ _ _ [] _ _ |- _ => inversion H; subst; clear H
  end.
  match goal with H : LoadOk _ _ = LoadOk _ _ |- _ => inversion H; subst end.
  rewrite !app_nil_r, <- app_assoc.
  eapply ScalarReadRangesNext; eassumption.
Qed.

Theorem scalar_virtual_ram_load_two_ranges_agree bcfg cfg translate cs priv tlb mid_tlb final_tlb
    s mid final rom ram (va : vaddr) (pa_low pa_high : paddr) (w : AccessWidth) first ai
    (low : mword (8 * first)) (high : mword (8 * (width_bytes_Z w - first)))
    paging_trace low_trace high_trace source_low source_high reads_low reads_high :
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let bytes_low := mem_read_bytes ram pa_low (Z.to_nat first) in
  let bytes_high := mem_read_bytes ram pa_high (Z.to_nat second) in
  let mem := mkSailPhysicalMemory rom ram in
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs (effective_priv cs priv AccLoad) = true ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) (s, mem) true (s, mem) paging_trace ->
  scalar_read_ranges translate cfg cs priv [] tlb [(va, Z.to_nat first)] source_low
    (LoadOk bytes_low mid_tlb) ->
  scalar_read_ranges translate cfg cs priv [] mid_tlb [(va_high, Z.to_nat second)] source_high
    (LoadOk bytes_high final_tlb) ->
  bus_txns_step (ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg)) reads_low ram ram ->
  bus_txns_step (ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg)) reads_high ram ram ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translate_and_read_value (ST.Virtaddr va) first (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (ST.Physaddr pa_low, low)) (mid, mem) low_trace ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translate_and_read_value (ST.Virtaddr va_high) second (ST.Load ST.Data) ai false false false)
    (mid, mem) (Values.Ok (ST.Physaddr pa_high, high)) (final, mem) high_trace ->
  bv_unsigned low = little_endian_to_bv 8 bytes_low ->
  bv_unsigned high = little_endian_to_bv 8 bytes_high ->
  exists pre post,
    scalar_read_ranges translate cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccLoad)) va w)
      (source_low ++ source_high) (LoadOk (bytes_low ++ bytes_high) final_tlb) /\
    bus_txns_step (ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg))
      (reads_low ++ reads_high) ram ram /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok (Z_to_bv _ (little_endian_to_bv 8 (bytes_low ++ bytes_high))))
      (final, mem) (pre ++ paging_trace ++ low_trace ++ high_trace ++ post).
Proof.
  intros width second va_high bytes_low bytes_high mem Hlength Hsplit Hactive Hpaging
    Hlow Hhigh Hreads_low Hreads_high Hsaillow Hsailhigh Hbyteslow Hbyteshigh.
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hab & Hplan).
  fold width in Hab. rewrite Hsplit in Hab. injection Hab as <- <-.
  assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hsource : scalar_read_ranges translate cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccLoad)) va w)
      (source_low ++ source_high) (LoadOk (bytes_low ++ bytes_high) final_tlb)).
  { rewrite Hactive, Hplan.
    exact (scalar_read_ranges_cons_success translate cfg cs priv [] tlb mid_tlb
      va (Z.to_nat first) source_low bytes_low _ _ _ Hlow Hhigh). }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  set (post_priv := ST.register_lookup reg final).
  assert (Hpre : exists pre, sail_run (sail_scalar_physical_effects bcfg)
      (ST.Defs.read_reg reg) (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity | constructor]. }
  assert (Hpost : exists post, sail_run (sail_scalar_physical_effects bcfg)
      (ST.Defs.read_reg reg) (final, mem) post_priv (final, mem) post).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hpre as [pre Hpre]. destruct Hpost as [post Hpost].
  pose proof (sail_vmem_read_addr_two_fragments (sail_scalar_physical_effects bcfg)
    ltac:(intros; destruct st; reflexivity) (ST.Virtaddr va) w ai first
    (ST.Physaddr pa_low) (ST.Physaddr pa_high) low high
    (s, mem) (mid, mem) (final, mem) current post_priv pre paging_trace low_trace high_trace post
    Hlength Hpre ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl
    Hsplit Hpaging Hsaillow Hsailhigh Hpost ltac:(apply MemComposition.memory_trigger_after_disabled))
    as Hread.
  assert (Hlen : Z.of_nat (length bytes_low) = first).
  { unfold bytes_low. rewrite length_mem_read_bytes. apply Z2Nat.id. lia. }
  exists pre, post. split; [exact Hsource | split].
  - eapply bus_txns_step_append; eassumption.
  - rewrite (scalar_read_join_fragments_bytes w first low high bytes_low bytes_high
      Hlength Hlen Hbyteslow Hbyteshigh) in Hread. exact Hread.
Qed.
