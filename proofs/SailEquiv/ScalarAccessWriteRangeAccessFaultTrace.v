(** * Exact source traces of singleton and split STORE access faults *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Sv39 Hart.

Import ListNotations.
Open Scope Z_scope.

(** The first unsuccessful fragment either stops during translation or
    policy selection, or performs an I/O write sequence up to a bus fault. *)
Inductive scalar_store_range_access_fault cfg cs priv sbuf tlb va len bytes :
    list BusTxn -> vaddr -> list StoreBufEntry -> TlbState -> Prop :=
| ScalarStoreRangeTranslationAccessFault walk :
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault ExcStoreAccessFault) ->
    scalar_store_range_access_fault cfg cs priv sbuf tlb va len bytes walk va sbuf tlb
| ScalarStoreRangePmaAccessFault walk pa final_tlb :
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) ->
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = None ->
    scalar_store_range_access_fault cfg cs priv sbuf tlb va len bytes walk va sbuf final_tlb
| ScalarStoreRangePmpAccessFault walk pa final_tlb attrs fault :
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) ->
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
    scalar_first_denied
      (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len attrs) = Some fault ->
    scalar_store_range_access_fault cfg cs priv sbuf tlb va len bytes walk
      (scalar_fault_address va pa fault) sbuf final_tlb
| ScalarStoreRangeIoBusAccessFault walk pa final_tlb attrs fault writes :
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) ->
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
    pma_mem_type attrs = IOMemory ->
    scalar_first_denied
      (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len attrs) = None ->
    scalar_write_io_chunks
      (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len attrs)
      (firstn len bytes) writes (Some fault) ->
    scalar_store_range_access_fault cfg cs priv sbuf tlb va len bytes
      (walk ++ scalar_drain_txns sbuf ++ writes) (scalar_fault_address va pa fault) [] final_tlb.

Local Lemma scalar_store_range_io_bus_access_fault cfg cs priv sbuf tlb va len bytes
    walk pa final_tlb attrs writes fault result_sbuf :
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) ->
  pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
  scalar_first_denied
    (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len attrs) = None ->
  scalar_write_range attrs
    (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len attrs)
    sbuf pa len bytes writes (Some fault, result_sbuf) ->
  scalar_store_range_access_fault cfg cs priv sbuf tlb va len bytes (walk ++ writes)
    (scalar_fault_address va pa fault) result_sbuf final_tlb.
Proof.
  intros Htranslation Hpma Hallow Hwrite.
  unfold scalar_write_range in Hwrite.
  destruct (pma_mem_type attrs) eqn:Hattrs.
  - destruct Hwrite as [_ Hresult]. discriminate Hresult.
  - destruct Hwrite as (err & data & Hdata & -> & Hresult).
    injection Hresult as Heq Hbuffer. subst err result_sbuf.
    eapply ScalarStoreRangeIoBusAccessFault; eassumption.
Qed.

Theorem scalar_single_write_range_access_fault_trace cfg cs priv sbuf tlb va len bytes
    trace fault_va result_sbuf final_tlb :
  scalar_write_ranges translate_addr_direct cfg cs priv sbuf tlb [(va, len)] bytes trace
    (StoreFault ExcStoreAccessFault fault_va result_sbuf final_tlb) ->
  scalar_store_range_access_fault cfg cs priv sbuf tlb va len bytes
    trace fault_va result_sbuf final_tlb.
Proof.
  intro Hsource.
  inversion Hsource as
    [sbuf0 tlb0 bytes0
    | sbuf0 tlb0 va0 len0 rest bytes0 walk exc Hwalk
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb Hwalk Hpma
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs fault Hwalk Hpma checks Hdenied
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs writes fault sbuf1 Hwalk Hpma checks Hallow Hwrite
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs writes sbuf1 tail result
      Hwalk Hpma checks Hallow Hwrite committed Htail];
    subst.
  - now apply ScalarStoreRangeTranslationAccessFault.
  - eapply ScalarStoreRangePmaAccessFault; eassumption.
  - eapply ScalarStoreRangePmpAccessFault; eassumption.
  - eapply scalar_store_range_io_bus_access_fault; eassumption.
  - inversion Htail.
Qed.

(** The successful first fragment commits before the second walk. For RAM
    the exact enqueued bytes are its little-endian prefix. The high fragment
    always starts with an empty buffer and the low translation's TLB. *)
Theorem scalar_two_write_ranges_access_fault_trace cfg cs priv sbuf tlb va lo va_high hi
    bytes trace fault_va result_sbuf final_tlb :
  scalar_write_ranges translate_addr_direct cfg cs priv sbuf tlb [(va, lo); (va_high, hi)]
    bytes trace (StoreFault ExcStoreAccessFault fault_va result_sbuf final_tlb) ->
  scalar_store_range_access_fault cfg cs priv sbuf tlb va lo bytes trace fault_va result_sbuf final_tlb \/
  exists pa_low attrs mid_tlb walk_low writes_low sbuf_low high_trace,
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
    pma_check_range cfg pa_low (Z.of_nat lo) AccStore false false = Some attrs /\
    scalar_first_denied
      (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa_low lo attrs) = None /\
    scalar_write_range attrs
      (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa_low lo attrs)
      sbuf pa_low lo bytes writes_low (None, sbuf_low) /\
    trace = walk_low ++ writes_low ++ scalar_drain_txns sbuf_low ++ high_trace /\
    scalar_store_range_access_fault cfg cs priv [] mid_tlb va_high hi (skipn lo bytes)
      high_trace fault_va result_sbuf final_tlb /\
    (pma_mem_type attrs = MainMemory ->
      writes_low = [] /\ sbuf_low = sbuf_enqueue_bytes sbuf pa_low (firstn lo bytes) /\
      trace = walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes sbuf pa_low (firstn lo bytes)) ++ high_trace).
Proof.
  intro Hsource.
  inversion Hsource as
    [sbuf0 tlb0 bytes0
    | sbuf0 tlb0 va0 len0 rest bytes0 walk exc Hwalk
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb Hwalk Hpma
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs fault Hwalk Hpma checks Hdenied
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs writes fault sbuf1 Hwalk Hpma checks Hallow Hwrite
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs writes sbuf1 tail result
      Hwalk Hpma checks Hallow Hwrite committed Htail];
    subst.
  - left. now apply ScalarStoreRangeTranslationAccessFault.
  - left. eapply ScalarStoreRangePmaAccessFault; eassumption.
  - left. eapply ScalarStoreRangePmpAccessFault; eassumption.
  - left. eapply scalar_store_range_io_bus_access_fault; eassumption.
  - right. exists pa, attrs, mid_tlb, walk, writes, sbuf1, tail.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] mid_tlb [(va_high, hi)]
      (skipn lo bytes) tail (StoreFault ExcStoreAccessFault fault_va result_sbuf final_tlb)) in Htail.
    refine (conj Hwalk (conj Hpma (conj Hallow (conj Hwrite (conj eq_refl
      (conj (scalar_single_write_range_access_fault_trace _ _ _ _ _ _ _ _ _ _ _ _ Htail) _)))))).
    intro Hmain. unfold scalar_write_range in Hwrite. rewrite Hmain in Hwrite.
    destruct Hwrite as (-> & Hbuffer). injection Hbuffer as Hbuffer. subst sbuf1.
    exact (conj eq_refl (conj eq_refl eq_refl)).
Qed.
