(** * Served bus routes for split STORE page faults *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessWriteRangePageFaultTrace
  ScalarAccessWriteRangeSource ScalarAccessSourceFetchReadPrefix RamChunks StoreBuffer.

Import ListNotations.
Open Scope Z_scope.

(** A fixed RAM transaction list has a unique post-state. This lets a known
    successful low-fragment drain split the suffix of a served source route. *)
Lemma ram_bus_step_post_unique base size txn ram resp ram1 ram2 :
  ram_bus_step base size txn ram resp ram1 ->
  ram_bus_step base size txn ram resp ram2 ->
  ram1 = ram2.
Proof.
  intros H1 H2. destruct txn as [a w kind|a w data|a w op data].
  - inversion H1; inversion H2; subst; reflexivity.
  - inversion H1; inversion H2; subst; try reflexivity; cbn in *; intuition congruence.
  - inversion H1; inversion H2; subst; try reflexivity; cbn in *.
    all: try match goal with
      | Hwidth1 : ((?w = W4 /\ ?aw1 = AW4) \/ (?w = W8 /\ ?aw1 = AW8)),
        Hwidth2 : ((?w = W4 /\ ?aw2 = AW4) \/ (?w = W8 /\ ?aw2 = AW8)) |- _ =>
          destruct Hwidth1 as [[? ?] | [? ?]];
          destruct Hwidth2 as [[? ?] | [? ?]];
          subst; try discriminate; reflexivity
      end.
    all: intuition congruence.
Qed.

Lemma ram_bus_txns_step_split base size prefix suffix ram mid final :
  bus_txns_step (ram_bus_step base size) prefix ram mid ->
  bus_txns_step (ram_bus_step base size) (prefix ++ suffix) ram final ->
  bus_txns_step (ram_bus_step base size) suffix mid final.
Proof.
  revert ram mid final. induction prefix as [|txn prefix IH];
    intros ram mid final Hprefix Hwhole.
  - inversion Hprefix; subst. exact Hwhole.
  - inversion Hprefix as [|req resp rest initial middle finish Hstep Htail]; subst.
    cbn in Hwhole.
    inversion Hwhole as [|req' resp' rest' initial' middle' final' Hstep' Htail']; subst.
    assert (Hmiddle : middle = middle') by
      (eapply ram_bus_step_post_unique; eassumption).
    subst middle'. eapply IH; eassumption.
Qed.

(** The low-fault route is exactly its failed page walk. If the high page
    faults after a RAM low fragment, the trace serves the low walk on the
    original RAM, the canonical byte drains next, and the high walk on the
    updated RAM. The macro boundary's empty initial buffer is explicit. *)
Theorem scalar_two_write_ranges_page_fault_served base size cfg cs priv sbuf tlb
    va lo va_high hi bytes trace fault_va result_sbuf final_tlb ram final_ram :
  sbuf = [] ->
  scalar_write_ranges translate_addr_direct cfg cs priv sbuf tlb
    [(va, lo); (va_high, hi)] bytes trace
    (StoreFault ExcStorePageFault fault_va result_sbuf final_tlb) ->
  bus_txns_step (ram_bus_step base size) trace ram final_ram ->
  (exists walk_low,
    trace = walk_low /\
    translate_addr_direct cfg cs tlb priv AccStore va walk_low
      (TransFault ExcStorePageFault) /\
    fault_va = va /\ result_sbuf = sbuf /\ final_tlb = tlb /\
    bus_txns_step (ram_bus_step base size) walk_low ram ram /\ final_ram = ram) \/
  (exists pa_low attrs mid_tlb walk_low writes_low sbuf_low walk_high low_buffer mid_ram,
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
    pma_check_range cfg pa_low (Z.of_nat lo) AccStore false false = Some attrs /\
    scalar_first_denied
      (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa_low lo attrs) = None /\
    scalar_write_range attrs
      (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa_low lo attrs)
      sbuf pa_low lo bytes writes_low (None, sbuf_low) /\
    translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high
      (TransFault ExcStorePageFault) /\
    trace = walk_low ++ writes_low ++ scalar_drain_txns sbuf_low ++ walk_high /\
    fault_va = va_high /\ result_sbuf = [] /\ final_tlb = mid_tlb /\
    (pma_mem_type attrs = MainMemory ->
      base <= bv_unsigned pa_low ->
      bv_unsigned pa_low + Z.of_nat lo <= base + size ->
      bv_unsigned pa_low + Z.of_nat lo < bv_modulus 64 ->
      writes_low = [] /\
      sbuf_low = sbuf_enqueue_bytes sbuf pa_low (firstn lo bytes) /\
      low_buffer = sbuf_enqueue_bytes_aux pa_low (firstn lo bytes) /\
      trace = walk_low ++ scalar_drain_txns low_buffer ++ walk_high /\
      bus_txns_step (ram_bus_step base size) walk_low ram ram /\
      bus_txns_step (ram_bus_step base size) (scalar_drain_txns low_buffer) ram mid_ram /\
      bus_txns_step (ram_bus_step base size) walk_high mid_ram mid_ram /\
      final_ram = mid_ram)).
Proof.
  intros Hempty Hsource Hroute.
  destruct (scalar_two_write_ranges_page_fault_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsource)
    as [[walk_low [Htrace [Hwalk [Hfault [Hsbuf Htlb]]]]]
       |[pa_low [attrs [mid_tlb [walk_low [writes_low [sbuf_low [walk_high
         [Hwalk [Hpma [Hallow [Hwrite [Hhigh [Htrace [Hfault [Hsbuf [Htlb Hmain]]]]]]]]]]]]]]]]].
  - left. rewrite Htrace in Hroute.
    pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccStore va walk_low
      (TransFault ExcStorePageFault) Hwalk) as Hloads.
    destruct (scalar_ram_read_prefix base size walk_low [] ram final_ram Hloads
      ltac:(rewrite app_nil_r; exact Hroute))
      as [Hwalk_route Hnil].
    inversion Hnil; subst final_ram.
    exists walk_low. repeat split; assumption.
  - right. exists pa_low, attrs, mid_tlb, walk_low, writes_low, sbuf_low, walk_high,
      (sbuf_enqueue_bytes_aux pa_low (firstn lo bytes)),
      (mem_write_bytes ram pa_low (firstn lo bytes)).
    split; [exact Hwalk|]. split; [exact Hpma|]. split; [exact Hallow|].
    split; [exact Hwrite|]. split; [exact Hhigh|]. split; [exact Htrace|].
    split; [exact Hfault|]. split; [exact Hsbuf|]. split; [exact Htlb|].
    intros Hmainmem Hlow Hupper Hwrap.
    destruct (Hmain Hmainmem) as [Hwrites [Hbuffer Hramtrace]].
    set (low_buffer := sbuf_enqueue_bytes_aux pa_low (firstn lo bytes)).
    set (mid_ram := mem_write_bytes ram pa_low (firstn lo bytes)).
    pose proof (scalar_ram_write_fragment_drains base size ram pa_low lo bytes
      Hlow Hupper Hwrap) as Hdrain.
    cbv zeta in Hdrain. fold low_buffer mid_ram in Hdrain.
    rewrite Hempty in Hramtrace. unfold sbuf_enqueue_bytes in Hramtrace. cbn in Hramtrace.
    fold low_buffer in Hramtrace.
    rewrite Hramtrace in Hroute.
    pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccStore va walk_low
      (TransOk pa_low mid_tlb) Hwalk) as Hlow_loads.
    destruct (scalar_ram_read_prefix base size walk_low
      (scalar_drain_txns low_buffer ++ walk_high) ram final_ram Hlow_loads Hroute)
      as [Hwalk_route Hrest_route].
    pose proof (ram_bus_txns_step_split base size (scalar_drain_txns low_buffer)
      walk_high ram mid_ram final_ram Hdrain Hrest_route) as Hhigh_route.
    pose proof (scalar_source_translation_only_loads cfg cs mid_tlb priv AccStore va_high walk_high
      (TransFault ExcStorePageFault) Hhigh) as Hhigh_loads.
    destruct (scalar_ram_read_prefix base size walk_high [] mid_ram final_ram
      Hhigh_loads ltac:(rewrite app_nil_r; exact Hhigh_route)) as [Hhigh_bus Hempty_route].
    inversion Hempty_route; subst final_ram.
    split; [exact Hwrites|]. split; [exact Hbuffer|]. split; [reflexivity|].
    split.
    + exact Hramtrace.
    + split; [exact Hwalk_route|]. split; [exact Hdrain|].
      split; [exact Hhigh_bus|reflexivity].
Qed.
