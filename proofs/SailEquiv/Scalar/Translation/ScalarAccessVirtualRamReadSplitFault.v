(** * A high-half translation fault after a successful scalar RAM read fragment *)
From Stdlib Require Import List ZArith Lia Bool.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement MemComposition
  ScalarAccessSourceGeometry ScalarAccessVirtualRamReadSplit
  ScalarAccessVirtualReadSplitFault ScalarAccessMisalignedRam RamChunks.

Import ListNotations.
Open Scope Z_scope.

(** The two phases share initial RAM. The successful low fragment keeps
    its reads and TLB update even though the complete load faults. The
    high fragment runs the actual failing translation and performs no
    data read. *)
Theorem scalar_virtual_ram_load_high_translation_fault_agrees
    bcfg cfg translate cs priv tlb mid_tlb s mid final rom ram
    (va : vaddr) (pa_low : paddr) (w : AccessWidth) first ai
    (low : mword (8 * first)) exc ctx
    walk_low reads_low walk_high paging_trace low_trace high_walk_trace :
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let bytes_low := mem_read_bytes ram pa_low (Z.to_nat first) in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let bus := ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg) in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg final, ctx, sail_pc final) in
  cfg_sail_scalar_access cfg = true ->
  is_aligned va w = false ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs (effective_priv cs priv AccLoad) = true ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) paging_trace ->
  scalar_read_ranges translate cfg cs priv [] tlb [(va, Z.to_nat first)] (walk_low ++ reads_low)
    (LoadOk bytes_low mid_tlb) ->
  bus_txns_step bus walk_low ram ram ->
  bus_txns_step bus reads_low ram ram ->
  sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va) first (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (ST.Physaddr pa_low, low)) (mid, mem) low_trace ->
  translate cfg cs mid_tlb priv AccLoad va_high walk_high (TransFault exc) ->
  bus_txns_step bus walk_high ram ram ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va_high) (ST.Load ST.Data) (ST.AccessInfo_eff_privilege ai))
    (mid, mem) (Values.Err (ctx, tt)) (final, mem) high_walk_trace ->
  sail_exception_outcome ctx = HTrap false (exception_code exc) va_high ->
  exists pre high_trap_trace,
    load_scalar_using translate cfg cs priv [] tlb va w ((walk_low ++ reads_low) ++ walk_high)
      (LoadFault exc va_high mid_tlb) /\
    bus_txns_step bus (walk_low ++ reads_low) ram ram /\
    bus_txns_step bus ((walk_low ++ reads_low) ++ walk_high) ram ram /\
    sail_exception_outcome ctx = HTrap false (exception_code exc) va_high /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (final, mem)
      (pre ++ paging_trace ++ low_trace ++ high_walk_trace ++ high_trap_trace).
Proof.
  intros width second va_high bytes_low mem handle bus outcome Hpolicy Hmisaligned Hlength
    Hsplit Hactive Hpaging Hlow Hwalk_low Hreads_low Hsail_low Hhigh Hwalk_high Hsail_high Hlabel.
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hpair & Hplan).
  fold width in Hpair. rewrite Hsplit in Hpair. injection Hpair as <- <-.
  assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hhigh_range : scalar_read_ranges translate cfg cs priv [] mid_tlb
    [(va_high, Z.to_nat second)] walk_high (LoadFault exc va_high mid_tlb)).
  { now apply ScalarReadRangesTranslationFault. }
  assert (Hsource : load_scalar_using translate cfg cs priv [] tlb va w
      ((walk_low ++ reads_low) ++ walk_high) (LoadFault exc va_high mid_tlb)).
  { apply (proj2 (load_scalar_using_misaligned_ranges translate cfg cs priv [] tlb va w
      ((walk_low ++ reads_low) ++ walk_high) (LoadFault exc va_high mid_tlb)
      Hpolicy Hmisaligned)).
    rewrite Hactive, Hplan.
    exact (ScalarAccessVirtualRamReadSplit.scalar_read_ranges_cons_success
      translate cfg cs priv [] tlb mid_tlb va (Z.to_nat first) (walk_low ++ reads_low)
      bytes_low [(va_high, Z.to_nat second)] walk_high (LoadFault exc va_high mid_tlb)
      Hlow Hhigh_range). }
  assert (Hlow_bus : bus_txns_step bus (walk_low ++ reads_low) ram ram).
  { eapply bus_txns_step_append; eassumption. }
  assert (Hhigh_trap : exists tr, sail_run handle (Sail.trap ctx)
    (final, mem) outcome (final, mem) tr).
  { unfold Sail.trap, outcome, sail_priv_reg, sail_pc.
    eexists. econstructor; [reflexivity |]. econstructor; [reflexivity | constructor]. }
  destruct Hhigh_trap as [high_trap_trace Htrap].
  assert (Hread_high : sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va_high) second (ST.Load ST.Data) ai false false false)
    (mid, mem) (Values.Err outcome) (final, mem) (high_walk_trace ++ high_trap_trace)).
  { unfold Sail.translate_and_read_value.
    eapply sail_run_bind; [exact Hsail_high |].
    cbn beta iota zeta. rewrite <- (app_nil_r high_trap_trace).
    eapply sail_run_bind with (tr1 := high_trap_trace) (tr2 := []);
      [exact Htrap | constructor]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hpre as [pre Hpre].
  exists pre, high_trap_trace. split; [exact Hsource |].
  split; [exact Hlow_bus |].
  split; [eapply bus_txns_step_append; eassumption |].
  split; [exact Hlabel |].
  exact (sail_vmem_read_addr_two_fragments_high_fault handle
    ltac:(intros T e [regs memory]; reflexivity) (ST.Virtaddr va) w ai first
    (ST.Physaddr pa_low) low (s, mem) (mid, mem) (final, mem) current outcome
    pre paging_trace low_trace (high_walk_trace ++ high_trap_trace)
    Hlength Hpre ltac:(apply MemComposition.memory_trigger_before_disabled)
    eq_refl Hsplit Hpaging Hsail_low Hread_high).
Qed.
