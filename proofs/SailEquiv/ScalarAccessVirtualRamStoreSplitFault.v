(** * A high-half store translation fault preserves the committed low fragment *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement MemComposition
  ScalarAccessSourceGeometry ScalarAccessVirtualWrite ScalarAccessWriteRangeSource
  ScalarAccessMisalignedRam RamChunks.

Import ListNotations.
Open Scope Z_scope.

(** Both high walks start after committing the low bytes. This includes
    the case where those bytes overlap a PTE used by the high walk. No
    high data write is issued and there is no buffer left to drain. *)
Theorem scalar_virtual_ram_store_high_translation_fault_agrees
    bcfg cfg translate cs priv tlb mid_tlb s mid final rom ram
    (va : vaddr) (pa_low : paddr) (w : AccessWidth) first ai attrs
    (data : mword (8 * width_bytes_Z w)) exc ctx
    walk_low walk_high paging_trace low_trace high_walk_trace :
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let bytes := bv_to_little_endian width 8 (bv_unsigned data) in
  let low_bytes := firstn (Z.to_nat first) bytes in
  let low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
  let mem := mkSailPhysicalMemory rom ram in
  let mid_mem := mkSailPhysicalMemory rom mid_ram in
  let handle := sail_scalar_physical_effects bcfg in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let bus := ram_bus_step base size in
  let txns := walk_low ++ scalar_drain_txns low_buffer ++ walk_high in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg final, ctx, sail_pc final) in
  cfg_sail_scalar_access cfg = true ->
  is_aligned va w = false ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs (effective_priv cs priv AccStore) = true ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) paging_trace ->
  translate cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
  pma_check_range cfg pa_low first AccStore false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied
    (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore
      pa_low (Z.to_nat first) attrs) = None ->
  base <= bv_unsigned pa_low ->
  bv_unsigned pa_low + first <= base + size ->
  bv_unsigned pa_low + first < bv_modulus 64 ->
  bus_txns_step bus walk_low ram ram ->
  sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) first (scalar_virtual_store_piece width data 0 first)
      (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Ok true) (mid, mid_mem) low_trace ->
  translate cfg cs mid_tlb priv AccStore va_high walk_high (TransFault exc) ->
  bus_txns_step bus walk_high mid_ram mid_ram ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va_high) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (mid, mid_mem) (Values.Err (ctx, tt)) (final, mid_mem) high_walk_trace ->
  sail_exception_outcome ctx = HTrap false (exception_code exc) va_high ->
  exists pre high_trap_trace,
    store_scalar_using translate cfg cs priv [] tlb va w bytes txns
      (StoreFault exc va_high [] mid_tlb) /\
    bus_txns_step bus (scalar_drain_txns low_buffer) ram mid_ram /\
    bus_txns_step bus txns ram mid_ram /\
    sail_exception_outcome ctx = HTrap false (exception_code exc) va_high /\
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (final, mid_mem)
      (pre ++ paging_trace ++ low_trace ++ high_walk_trace ++ high_trap_trace).
Proof.
  intros width second va_high bytes low_bytes low_buffer mid_ram mem mid_mem handle base size bus
    txns outcome Hpolicy Hmisaligned Hlength Hsplit Hactive Hpaging Htranslate Hpma Hram
    Hallowed Hlo Hhi Hwrap Hwalk_low Hsail_low Hhigh Hwalk_high Hsail_high Hlabel.
  assert (Hnat : Z.of_nat (Z.to_nat first) = first) by (apply Z2Nat.id; lia).
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hab & Hplan).
  fold width in Hab. rewrite Hsplit in Hab. injection Hab as <- <-.
  assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hsource_high : scalar_write_ranges translate cfg cs priv [] mid_tlb
    [(va_high, Z.to_nat second)] (skipn (Z.to_nat first) bytes) walk_high
    (StoreFault exc va_high [] mid_tlb)).
  { now apply ScalarWriteRangesTranslationFault. }
  pose proof (scalar_ram_write_range_prepend translate cfg cs priv tlb va pa_low (Z.to_nat first)
    mid_tlb attrs bytes [(va_high, Z.to_nat second)] walk_low walk_high (StoreFault exc va_high [] mid_tlb)
    Htranslate ltac:(now rewrite Hnat) Hram Hallowed) as Hprepend.
  cbv zeta in Hprepend. fold low_bytes low_buffer in Hprepend.
  cbn [scalar_commit_fragment fst snd] in Hprepend.
  specialize (Hprepend Hsource_high).
  assert (Hsource : store_scalar_using translate cfg cs priv [] tlb va w bytes txns
    (StoreFault exc va_high [] mid_tlb)).
  { apply (proj2 (store_scalar_using_misaligned_ranges translate cfg cs priv [] tlb va w bytes
      txns (StoreFault exc va_high [] mid_tlb) Hpolicy Hmisaligned)).
    now rewrite Hactive, Hplan. }
  pose proof (scalar_ram_write_fragment_drains base size ram pa_low (Z.to_nat first) bytes
    Hlo ltac:(now rewrite Hnat) ltac:(now rewrite Hnat)) as Hdrain.
  cbv zeta in Hdrain. fold low_bytes low_buffer mid_ram bus in Hdrain.
  assert (Hbus : bus_txns_step bus txns ram mid_ram).
  { unfold txns. apply bus_txns_step_append with (s1 := ram); [exact Hwalk_low |].
    now apply bus_txns_step_append with (s1 := mid_ram). }
  assert (Hhigh_trap : exists tr, sail_run handle (Sail.trap ctx)
    (final, mid_mem) outcome (final, mid_mem) tr).
  { unfold Sail.trap, outcome, sail_priv_reg, sail_pc.
    eexists. econstructor; [reflexivity |]. econstructor; [reflexivity | constructor]. }
  destruct Hhigh_trap as [high_trap_trace Htrap].
  assert (Hwrite_high : sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va_high) second
      (scalar_virtual_store_piece width data first second) (ST.Store ST.Data) ai false false false)
    (mid, mid_mem) (Values.Err outcome) (final, mid_mem) (high_walk_trace ++ high_trap_trace)).
  { unfold Sail.translate_and_write_value.
    eapply sail_run_bind; [exact Hsail_high |].
    cbn beta iota zeta. rewrite <- (app_nil_r high_trap_trace).
    eapply sail_run_bind with (tr1 := high_trap_trace) (tr2 := []);
      [exact Htrap | constructor]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity | constructor]. }
  destruct Hpre as [pre Hpre].
  exists pre, high_trap_trace. repeat match goal with |- _ /\ _ => split end; try assumption.
  exact (sail_vmem_write_addr_two_fragments handle ltac:(intros T e [regs memory]; reflexivity)
    (ST.Virtaddr va) w ai first data (s, mem) (mid, mid_mem) (final, mid_mem) current
    (Values.Err outcome) pre paging_trace low_trace (high_walk_trace ++ high_trap_trace)
    Hlength Hpre ltac:(apply MemComposition.memory_trigger_before_disabled)
    eq_refl Hsplit Hpaging Hsail_low Hwrite_high).
Qed.
