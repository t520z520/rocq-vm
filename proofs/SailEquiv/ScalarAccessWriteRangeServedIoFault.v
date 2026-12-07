(** * The first served STORE I/O fault on the RAM-only bus *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceGeometry ScalarAccessSourceFetchReadPrefix
  ScalarAccessWriteRangeAccessFaultTrace ScalarAccessWriteRangeServedAccessFault.
From RocqVMProofs.SailEquiv Require ScalarAccessServedStoreFragmentPma.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_ram_served_io_store_first_fault base size pa width permitted rest bytes trace fault ram final :
  range_contains base size pa width <> true ->
  scalar_write_io_chunks ((pa, width, permitted) :: rest) bytes trace (Some fault) ->
  bus_txns_step (ram_bus_step base size) trace ram final ->
  fault = pa /\
  trace = [(BusStore pa width (le_bytes_to_word64 (firstn (width_bytes width) bytes)), BusFault)] /\
  final = ram.
Proof.
  intros Hrange Hwrite Hbus.
  inversion Hwrite; subst.
  - split; [reflexivity|]. split; [reflexivity|].
    inversion Hbus as [|req resp tail initial middle finish Hhead Hrest]; subst.
    inversion Hhead; subst. now inversion Hrest.
  - exfalso. apply Hrange.
    inversion Hbus as [|req resp tail initial middle finish Hhead Hrest]; subst.
    inversion Hhead; subst; assumption.
Qed.

(** A positive-width I/O range starts below the RAM aperture. Under a
    RAM-only bus response the first write faults. The theorem classifies
    that response for the RAM abstraction. *)
Theorem scalar_exact_board_served_store_io_fault_at_first
    ram_size cs eff pa len attrs bytes trace fault ram final :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let width := scalar_uniform_width pa len in
  (0 < len)%nat ->
  pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
  pma_mem_type attrs = IOMemory ->
  scalar_write_io_chunks (scalar_physical_checks cs eff AccStore pa len attrs)
    (firstn len bytes) trace (Some fault) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) trace ram final ->
  fault = pa /\
  trace = [(BusStore pa width (le_bytes_to_word64 (firstn (width_bytes width) (firstn len bytes))), BusFault)] /\
  final = ram.
Proof.
  intros board cfg width Hlen Hpma Hio Hwrite Hserved.
  assert (Hrange : range_contains (vb_ram_base board) (vb_ram_size board) pa width <> true).
  { intro Hram. unfold range_contains in Hram.
    apply bool_decide_eq_true_1 in Hram as [Hbase _].
    pose proof (ScalarAccessServedStoreFragmentPma.scalar_sail_store_pma_in_ram_is_main_memory
      ram_size 0 pa (Z.of_nat len) attrs ltac:(lia) Hbase Hpma) as Hmain.
    congruence. }
  set (n := width_bytes width).
  set (count := (len / n)%nat).
  assert (Hcover : (count * n = len)%nat) by exact (scalar_uniform_width_covers pa len).
  assert (Hcount : (0 < count)%nat) by nia.
  unfold scalar_physical_checks in Hwrite. fold width n count in Hwrite.
  destruct count as [|count]; [lia|].
  cbn [seq map Nat.mul Z.of_nat] in Hwrite.
  rewrite bv_add_Z_0 in Hwrite.
  exact (scalar_ram_served_io_store_first_fault (vb_ram_base board) (vb_ram_size board)
    pa width _ _ (firstn len bytes) trace fault ram final Hrange Hwrite Hserved).
Qed.

(** This is the source I/O branch with an empty entry store buffer. Its
    translation's walk precedes the single failed write, and the fault VA is
    the fragment start. Actual board device routing is a separate premise
    for replaying this path. *)
Theorem scalar_exact_board_served_store_io_range_fault
    ram_size cs priv tlb va pa data_tlb len attrs bytes walk writes fault result_sbuf ram final :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccStore in
  let width := scalar_uniform_width pa len in
  let request := BusStore pa width (le_bytes_to_word64 (firstn (width_bytes width) (firstn len bytes))) in
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa data_tlb) ->
  (0 < len)%nat ->
  pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
  pma_mem_type attrs = IOMemory ->
  scalar_write_range attrs (scalar_physical_checks cs eff AccStore pa len attrs)
    [] pa len bytes writes (Some fault, result_sbuf) ->
  bus_txns_step bus (walk ++ writes) ram final ->
  scalar_fault_address va pa fault = va /\
  result_sbuf = [] /\
  writes = [(request, BusFault)] /\
  bus_txns_step bus walk ram ram /\
  final = ram.
Proof.
  intros board cfg bus eff width request Htranslate Hlen Hpma Hio Hsource Hserved.
  unfold scalar_write_range in Hsource. rewrite Hio in Hsource.
  destruct Hsource as (fault' & data & Hwrite & Htrace & Hresult).
  injection Hresult as Heq Hbuffer. subst fault' writes.
  cbn [scalar_drain_txns map app] in Hserved.
  pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccStore va walk
    (TransOk pa data_tlb) Htranslate) as Hreads.
  destruct (scalar_ram_read_prefix (vb_ram_base board) (vb_ram_size board)
    walk data ram final Hreads Hserved) as (Hwalk & Hdata).
  destruct (scalar_exact_board_served_store_io_fault_at_first ram_size cs eff pa len attrs bytes
    data fault ram final Hlen Hpma Hio Hwrite Hdata) as (Hfault & Hfirst & Hfinal).
  split.
  - rewrite Hfault. unfold scalar_fault_address. rewrite Z.sub_diag. apply bv_add_Z_0.
  - split; [congruence|]. exact (conj Hfirst (conj Hwalk Hfinal)).
Qed.

(** The exact source fault descriptor therefore never updates RAM within
    its failing range when served by the RAM-only bus. The low fragment
    of a split STORE may already have updated the input RAM for this range. *)
Theorem scalar_exact_board_served_store_access_fault_range_effect
    ram_size cs priv tlb va len bytes trace fault_va result_sbuf data_tlb ram final :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  (0 < len)%nat ->
  scalar_store_range_access_fault cfg cs priv [] tlb va len bytes trace fault_va result_sbuf data_tlb ->
  bus_txns_step bus trace ram final ->
  final = ram /\ result_sbuf = [] /\
  (Forall ram_load_transaction trace \/
    exists walk pa attrs,
      let width := scalar_uniform_width pa len in
      let request := BusStore pa width (le_bytes_to_word64 (firstn (width_bytes width) (firstn len bytes))) in
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa data_tlb) /\
      pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs /\
      pma_mem_type attrs = IOMemory /\
      fault_va = va /\
      trace = walk ++ [(request, BusFault)] /\
      bus_txns_step bus walk ram ram).
Proof.
  intros board cfg bus Hlen Hsource Hserved.
  pose proof (scalar_store_range_access_fault_empty_buffer _ _ _ _ _ _ _ _ _ _ _ Hsource) as Hbuffer.
  destruct (scalar_store_range_access_fault_reads_or_io _ _ _ _ _ _ _ _ _ _ _ _ Hsource)
    as [Hreads|(walk & pa & attrs & fault & writes & Htranslate & Hpma & Hio & Hwrite & Htrace & Hva & _)].
  - destruct (scalar_ram_read_prefix (vb_ram_base board) (vb_ram_size board)
      trace [] ram final Hreads ltac:(rewrite app_nil_r; exact Hserved)) as [_ Hnil].
    inversion Hnil; subst final. exact (conj eq_refl (conj Hbuffer (or_introl Hreads))).
  - cbn [scalar_drain_txns map app] in Htrace.
    assert (Hwalk_and_data : bus_txns_step bus (walk ++ writes) ram final) by now rewrite <- Htrace.
    pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccStore va walk
      (TransOk pa data_tlb) Htranslate) as Hreads.
    destruct (scalar_ram_read_prefix (vb_ram_base board) (vb_ram_size board)
      walk writes ram final Hreads Hwalk_and_data) as (Hwalk & Hdata).
    destruct (scalar_exact_board_served_store_io_fault_at_first ram_size cs (effective_priv cs priv AccStore)
      pa len attrs bytes writes fault ram final Hlen Hpma Hio Hwrite Hdata) as (Hfault & Hfirst & Hfinal).
    refine (conj Hfinal (conj Hbuffer (or_intror _))).
    exists walk, pa, attrs. refine (conj Htranslate (conj Hpma (conj Hio (conj _ (conj _ Hwalk))))).
    + rewrite Hva, Hfault. unfold scalar_fault_address. rewrite Z.sub_diag. apply bv_add_Z_0.
    + now rewrite Htrace, Hfirst.
Qed.
