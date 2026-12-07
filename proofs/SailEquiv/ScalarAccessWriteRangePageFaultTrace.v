(** * Source STORE page faults preserve the split commit order *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps.
From RocqVMProofs.SailEquiv Require Import SeqMacro SeqMacroOutcome StoreBuffer.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_single_write_range_page_fault cfg cs priv sbuf tlb va len bytes
    trace fault_va result_sbuf final_tlb :
  scalar_write_ranges translate_addr_direct cfg cs priv sbuf tlb [(va, len)] bytes trace
    (StoreFault ExcStorePageFault fault_va result_sbuf final_tlb) ->
  translate_addr_direct cfg cs tlb priv AccStore va trace (TransFault ExcStorePageFault) /\
  fault_va = va /\ result_sbuf = sbuf /\ final_tlb = tlb.
Proof.
  intro Hsource. inversion Hsource; subst; try discriminate.
  - match goal with
    | Hwalk : translate_addr_direct _ _ _ _ _ _ _ (TransFault _) |- _ =>
        exact (conj Hwalk (conj eq_refl (conj eq_refl eq_refl)))
    end.
  - match goal with
    | Htail : scalar_write_ranges _ _ _ _ _ _ [] _ _ (StoreFault _ _ _ _) |- _ =>
        inversion Htail; discriminate
    end.
Qed.

Theorem scalar_two_write_ranges_page_fault_trace cfg cs priv sbuf tlb va lo va_high hi
    bytes trace fault_va result_sbuf final_tlb :
  scalar_write_ranges translate_addr_direct cfg cs priv sbuf tlb
    [(va, lo); (va_high, hi)] bytes trace (StoreFault ExcStorePageFault fault_va result_sbuf final_tlb) ->
  (exists walk_low,
    trace = walk_low /\
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransFault ExcStorePageFault) /\
    fault_va = va /\ result_sbuf = sbuf /\ final_tlb = tlb) \/
  (exists pa_low attrs mid_tlb walk_low writes_low sbuf_low walk_high,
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
      writes_low = [] /\ sbuf_low = sbuf_enqueue_bytes sbuf pa_low (firstn lo bytes) /\
      trace = walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes sbuf pa_low (firstn lo bytes)) ++ walk_high)).
Proof.
  intro Hsource.
  inversion Hsource as
    [sbuf0 tlb0 bytes0
    | sbuf0 tlb0 va0 len0 rest bytes0 walk exc Hwalk
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb Hwalk Hpma
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs fault Hwalk Hpma checks Hdenied
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs writes fault sbuf1
      Hwalk Hpma checks Hallowed Hwrite
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs writes sbuf_low tail result
      Hwalk Hpma checks Hallowed Hwrite committed Htail];
    subst; try discriminate.
  - left. eexists. exact (conj eq_refl (conj Hwalk (conj eq_refl (conj eq_refl eq_refl)))).
  - change (scalar_write_ranges translate_addr_direct cfg cs priv [] mid_tlb
      [(va_high, hi)] (skipn lo bytes) tail (StoreFault ExcStorePageFault fault_va result_sbuf final_tlb))
      in Htail.
    destruct (scalar_single_write_range_page_fault _ _ _ _ _ _ _ _ _ _ _ _ Htail)
      as (Hhigh & Hfault & Hsbuf & Htlb).
    right. exists pa, attrs, mid_tlb, walk, writes, sbuf_low, tail.
    refine (conj Hwalk (conj Hpma (conj Hallowed (conj Hwrite
      (conj Hhigh (conj eq_refl (conj Hfault (conj Hsbuf (conj Htlb _))))))))).
    intro Hmain. unfold scalar_write_range in Hwrite. rewrite Hmain in Hwrite.
    destruct Hwrite as (-> & Hbuffer). injection Hbuffer as Hbuffer. subst sbuf_low.
    exact (conj eq_refl (conj eq_refl eq_refl)).
Qed.

(** The precise trap preserves the buffer and TLB returned by the faulting
    STORE. In particular it cannot restore entries committed by the low page. *)
Lemma scalar_store_fault_trap_keeps_result h ic sbuf tlb exc fault_va :
  let htrap := apply_trap (set_sbuf (set_icache (set_tlb h tlb) ic) sbuf)
    false (exception_code exc) fault_va in
  hart_sbuf htrap = sbuf /\ hart_tlb htrap = tlb.
Proof.
  unfold apply_trap.
  cbn [set_sbuf set_icache set_tlb hart_csr hart_priv hart_pc].
  destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) false (exception_code exc) fault_va)
    as [[mode pc] cs]. split; reflexivity.
Qed.

(** At an initially empty-buffer macro boundary both split page-fault paths
    leave no bytes for the macro's trailing drain. The served low commit,
    when there is one, is already part of the STORE's data transactions. *)
Theorem scalar_source_split_store_page_fault_macro `{FloatOps} {B : Type}
    cfg irqs mtime (bus : BusSlaveRel B) h initial final
    raw fetch_len fetch_bus tlb ic w rs1 rs2 imm lo va_high hi data_bus fault_va result_sbuf final_tlb :
  let va := bv_add (read_xreg h rs1) imm in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let htrap := apply_trap (set_sbuf (set_icache (set_tlb h final_tlb) ic) result_sbuf)
    false (exception_code ExcStorePageFault) fault_va in
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h fetch_bus (FetchOk fetch_len raw (Some (I_Store w rs1 rs2 imm)) tlb ic) ->
  cfg_sail_scalar_access cfg = true ->
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccStore)) va w = [(va, lo); (va_high, hi)] ->
  scalar_write_ranges translate_addr_direct cfg (hart_csr h) (hart_priv h) (hart_sbuf h) tlb
    [(va, lo); (va_high, hi)] bytes data_bus (StoreFault ExcStorePageFault fault_va result_sbuf final_tlb) ->
  bus_txns_step bus (fetch_bus ++ data_bus) initial final ->
  (result_sbuf = [] /\ hart_sbuf htrap = [] /\ hart_tlb htrap = final_tlb) /\
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h initial
    (mkHartMacroObservation (HTrap false (exception_code ExcStorePageFault) fault_va)
      (fetch_bus ++ data_bus)) (set_sbuf htrap []) final.
Proof.
  intros va bytes htrap Hempty Hwait Hnone Hfetch Hscalar Halign Hranges Hwrite Hbus.
  assert (Hresult_empty : result_sbuf = []).
  { destruct (scalar_two_write_ranges_page_fault_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hwrite)
      as [(_ & _ & _ & _ & Hsbuf & _) |
          (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsbuf & _ & _)].
    - now rewrite Hsbuf.
    - exact Hsbuf. }
  destruct (scalar_store_fault_trap_keeps_result h ic result_sbuf final_tlb ExcStorePageFault fault_va)
    as (Htrap_sbuf & Htrap_tlb).
  change (hart_sbuf htrap = result_sbuf) in Htrap_sbuf.
  change (hart_tlb htrap = final_tlb) in Htrap_tlb.
  assert (Htrap_empty : hart_sbuf htrap = []) by now rewrite Htrap_sbuf.
  split; [exact (conj Hresult_empty (conj Htrap_empty Htrap_tlb)) |].
  assert (Hstore : store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h)
    (hart_sbuf h) tlb va w bytes data_bus (StoreFault ExcStorePageFault fault_va result_sbuf final_tlb)).
  { unfold store_scalar_using. rewrite Hscalar, Halign. cbn beta iota zeta.
    now rewrite Hranges. }
  replace (fetch_bus ++ data_bus) with ((fetch_bus ++ data_bus) ++ map drain_txn (hart_sbuf htrap))
    at 1 by (rewrite Htrap_empty; simpl; now rewrite app_nil_r).
  eapply LabeledMacro with (event := HBus (fetch_bus ++ data_bus)) (h1 := htrap) (b1 := final).
  - exact Hempty.
  - constructor. unfold htrap. eapply StepUsing_StoreFault; eassumption.
  - exact Hbus.
  - rewrite Htrap_empty. constructor.
Qed.
