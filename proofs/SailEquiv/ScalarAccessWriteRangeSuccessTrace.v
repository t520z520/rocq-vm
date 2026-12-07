(** * Decompose the source transaction order of a successful split STORE *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Sv39 Hart.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_two_write_ranges_success_trace cfg cs priv tlb va_low len_low va_high len_high
    bytes trace buffer final_tlb :
  let eff := effective_priv cs priv AccStore in
  scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    [(va_low, len_low); (va_high, len_high)] bytes trace (StoreOk buffer final_tlb) ->
  exists pa_low attrs mid_tlb walk_low writes_low sbuf_low high_trace,
    translate_addr_direct cfg cs tlb priv AccStore va_low walk_low (TransOk pa_low mid_tlb) /\
    pma_check_range cfg pa_low (Z.of_nat len_low) AccStore false false = Some attrs /\
    scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa_low len_low attrs) = None /\
    scalar_write_range attrs (scalar_physical_checks cs eff AccStore pa_low len_low attrs)
      [] pa_low len_low bytes writes_low (None, sbuf_low) /\
    scalar_write_ranges translate_addr_direct cfg cs priv [] mid_tlb [(va_high, len_high)]
      (skipn len_low bytes) high_trace (StoreOk buffer final_tlb) /\
    trace = walk_low ++ writes_low ++ scalar_drain_txns sbuf_low ++ high_trace /\
    (pma_mem_type attrs = MainMemory ->
      writes_low = [] /\ sbuf_low = sbuf_enqueue_bytes [] pa_low (firstn len_low bytes)).
Proof.
  intros eff Hsource. inversion Hsource as
    [sbuf0 tlb0 bytes0
    | sbuf0 tlb0 va0 len0 rest bytes0 walk exc Hwalk
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb Hwalk Hpma
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs fault Hwalk Hpma checks Hdenied
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs writes fault sbuf1
      Hwalk Hpma checks Hallowed Hwrite
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs writes sbuf_low tail result
      Hwalk Hpma checks Hallowed Hwrite committed Htail];
    subst; try discriminate.
  exists pa, attrs, mid_tlb, walk, writes, sbuf_low, tail.
  refine (conj Hwalk (conj Hpma (conj Hallowed (conj Hwrite (conj Htail (conj eq_refl _)))))).
  intro Hmain. unfold scalar_write_range in Hwrite. rewrite Hmain in Hwrite.
  destruct Hwrite as [Hwrites Hbuffer]. injection Hbuffer as Hbuffer.
  exact (conj Hwrites Hbuffer).
Qed.
