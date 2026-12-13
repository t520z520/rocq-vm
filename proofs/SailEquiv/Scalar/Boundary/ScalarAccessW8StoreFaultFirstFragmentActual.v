(** * Actual routed-source inversion for a page-split W8 STORE fault *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessWriteRangeAccessFaultTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition route := bus_route_step board (MasterHart 0).

(** Sequential bus traces split at a known transaction-list boundary. *)
Lemma scalar_bus_txns_step_app_inv {S} (step : BusSlaveRel S)
    xs ys s s' :
  bus_txns_step step (xs ++ ys) s s' ->
  exists mid, bus_txns_step step xs s mid /\ bus_txns_step step ys mid s'.
Proof.
  revert s s'. induction xs as [|x xs IH]; intros s s' Hstep.
  - simpl in Hstep. exists s. split; [constructor|exact Hstep].
  - simpl in Hstep.
    inversion Hstep as [|req resp tail s0 s1 s2 Hhead Htail]; subst.
    destruct (IH _ _ Htail) as (mid & Hleft & Hright).
    exists mid. split; [econstructor; eassumption|exact Hright].
Qed.

(** The source semantics commits the low four-byte STORE fragment before it
    begins the upper fragment.  This wrapper keeps the *actual* routed bus
    execution and exposes each corresponding route segment.  The returned
    [Hlow_write] is the source fragment witness from which callers can select
    RAM, CLINT, SIG, or rejected-device behavior. *)
Theorem scalar_exact_board_w8_store_fault_first_fragment_actual
    cfg cs priv sbuf tlb va va_high bytes trace fault_va result_sbuf final_tlb
    sys sys' :
  scalar_write_ranges translate_addr_direct cfg cs priv sbuf tlb
    [(va, 4%nat); (va_high, 4%nat)] bytes trace
    (StoreFault ExcStoreAccessFault fault_va result_sbuf final_tlb) ->
  bus_txns_step route trace sys sys' ->
  scalar_store_range_access_fault cfg cs priv sbuf tlb va 4%nat bytes
      trace fault_va result_sbuf final_tlb \/
  exists pa_low attrs mid_tlb walk_low writes_low sbuf_low high_trace
      sys_walk sys_write sys_drain,
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
    pma_check_range cfg pa_low 4 AccStore false false = Some attrs /\
    scalar_first_denied
      (scalar_physical_checks cs (effective_priv cs priv AccStore)
        AccStore pa_low 4 attrs) = None /\
    scalar_write_range attrs
      (scalar_physical_checks cs (effective_priv cs priv AccStore)
        AccStore pa_low 4 attrs)
      sbuf pa_low 4 bytes writes_low (None, sbuf_low) /\
    trace = walk_low ++ writes_low ++ scalar_drain_txns sbuf_low ++ high_trace /\
    scalar_store_range_access_fault cfg cs priv [] mid_tlb va_high 4%nat
      (skipn 4 bytes) high_trace fault_va result_sbuf final_tlb /\
    (pma_mem_type attrs = MainMemory ->
      writes_low = [] /\
      sbuf_low = sbuf_enqueue_bytes sbuf pa_low (firstn 4 bytes)) /\
    bus_txns_step route walk_low sys sys_walk /\
    bus_txns_step route writes_low sys_walk sys_write /\
    bus_txns_step route (scalar_drain_txns sbuf_low) sys_write sys_drain /\
    bus_txns_step route high_trace sys_drain sys'.
Proof.
  intros Hsource Hroute.
  destruct (scalar_two_write_ranges_access_fault_trace
    cfg cs priv sbuf tlb va 4%nat va_high 4%nat bytes trace fault_va
    result_sbuf final_tlb Hsource)
    as [Hlow |
       (pa_low & attrs & mid_tlb & walk_low & writes_low & sbuf_low & high_trace &
        Htranslation & Hpma & Hallow & Hwrite & Htrace & Hhigh & Hmain)].
  - left. exact Hlow.
  - right.
    rewrite Htrace in Hroute.
    destruct (scalar_bus_txns_step_app_inv route walk_low
      (writes_low ++ scalar_drain_txns sbuf_low ++ high_trace) sys sys' Hroute)
      as (sys_walk & Hwalk & Hrest1).
    destruct (scalar_bus_txns_step_app_inv route writes_low
      (scalar_drain_txns sbuf_low ++ high_trace) sys_walk sys' Hrest1)
      as (sys_write & Hwrites & Hrest2).
    destruct (scalar_bus_txns_step_app_inv route (scalar_drain_txns sbuf_low)
      high_trace sys_write sys' Hrest2) as (sys_drain & Hdrain & Hhighroute).
    exists pa_low, attrs, mid_tlb, walk_low, writes_low, sbuf_low, high_trace,
      sys_walk, sys_write, sys_drain.
    split; [exact Htranslation |].
    split; [exact Hpma |].
    split; [exact Hallow |].
    split; [exact Hwrite |].
    split; [exact Htrace |].
    split; [exact Hhigh |].
    split.
    * intros Hmem.
      destruct (Hmain Hmem) as [Hempty [Hsbuf _]].
      exact (conj Hempty Hsbuf).
    *
    split; [exact Hwalk |].
    split; [exact Hwrites |].
    split; [exact Hdrain | exact Hhighroute].
Qed.
