(** * Two successful virtual RAM store fragments with the first commit before the second translation *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessVirtualWrite ScalarAccessWriteRangeSource
  ScalarAccessSourceGeometry MemComposition RamChunks StoreBuffer.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_virtual_ram_store_two_ranges_agree bcfg cfg translate cs priv tlb mid_tlb final_tlb
    s mid final rom ram final_ram (va : vaddr) (pa_low : paddr) (w : AccessWidth) first ai attrs
    (data : mword (8 * width_bytes_Z w))
    paging_trace low_trace high_trace walk_low source_high high_buffer :
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let bytes := bv_to_little_endian width 8 (bv_unsigned data) in
  let low_bytes := firstn (Z.to_nat first) bytes in
  let low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
  let mem := mkSailPhysicalMemory rom ram in
  let mid_mem := mkSailPhysicalMemory rom mid_ram in
  let final_mem := mkSailPhysicalMemory rom final_ram in
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs (effective_priv cs priv AccStore) = true ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) (s, mem) true (s, mem) paging_trace ->
  translate cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
  pma_check_range cfg pa_low first AccStore false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied
    (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore
      pa_low (Z.to_nat first) attrs) = None ->
  vb_ram_base bcfg <= bv_unsigned pa_low ->
  bv_unsigned pa_low + first <= vb_ram_base bcfg + vb_ram_size bcfg ->
  bv_unsigned pa_low + first < bv_modulus 64 ->
  scalar_write_ranges translate cfg cs priv [] mid_tlb [(va_high, Z.to_nat second)]
    (skipn (Z.to_nat first) bytes) source_high (StoreOk high_buffer final_tlb) ->
  bus_txns_step (ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg))
    (scalar_drain_txns high_buffer) mid_ram final_ram ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translate_and_write_value (ST.Virtaddr va) first (scalar_virtual_store_piece width data 0 first)
      (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Ok true) (mid, mid_mem) low_trace ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.translate_and_write_value (ST.Virtaddr va_high) second
      (scalar_virtual_store_piece width data first second) (ST.Store ST.Data) ai false false false)
    (mid, mid_mem) (Values.Ok true) (final, final_mem) high_trace ->
  exists pre,
    scalar_write_ranges translate cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccStore)) va w)
      bytes (walk_low ++ scalar_drain_txns low_buffer ++ source_high) (StoreOk high_buffer final_tlb) /\
    bus_txns_step (ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg))
      (scalar_drain_txns low_buffer ++ scalar_drain_txns high_buffer) ram final_ram /\
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Ok true) (final, final_mem) (pre ++ paging_trace ++ low_trace ++ high_trace).
Proof.
  intros width second va_high bytes low_bytes low_buffer mid_ram mem mid_mem final_mem
    Hlength Hsplit Hactive Hpaging Htranslate Hpma Hram Hallowed Hlo Hhi Hwrap
    Hsource_high Hdrain_high Hsail_low Hsail_high.
  assert (Hnat : Z.of_nat (Z.to_nat first) = first) by (apply Z2Nat.id; lia).
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hab & Hplan).
  fold width in Hab. rewrite Hsplit in Hab. injection Hab as <- <-.
  assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  pose proof (scalar_ram_write_range_prepend translate cfg cs priv tlb va pa_low (Z.to_nat first)
    mid_tlb attrs bytes [(va_high, Z.to_nat second)] walk_low source_high (StoreOk high_buffer final_tlb)
    Htranslate ltac:(now rewrite Hnat) Hram Hallowed) as Hprepend.
  cbv zeta in Hprepend. fold low_bytes low_buffer in Hprepend.
  cbn [scalar_commit_fragment fst snd] in Hprepend.
  specialize (Hprepend Hsource_high).
  pose proof (scalar_ram_write_fragment_drains (vb_ram_base bcfg) (vb_ram_size bcfg)
    ram pa_low (Z.to_nat first) bytes Hlo ltac:(now rewrite Hnat) ltac:(now rewrite Hnat)) as Hdrain_low.
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists pre, sail_run (sail_scalar_physical_effects bcfg)
      (ST.Defs.read_reg reg) (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hpre as [pre Hpre].
  exists pre. split; [now rewrite Hactive, Hplan | split].
  - eapply bus_txns_step_append; [exact Hdrain_low | exact Hdrain_high].
  - eapply sail_vmem_write_addr_two_fragments; eauto using MemComposition.memory_trigger_before_disabled.
Qed.
