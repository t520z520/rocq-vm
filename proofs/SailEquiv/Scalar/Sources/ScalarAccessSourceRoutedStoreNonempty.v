(** Derive nonempty successful RAM STORE buffers from the actual source
    result and its exact RAM-routed bus trace.  This removes the `buffer<>[]`
    admission premise of the served singleton/split range wrappers. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus RunnerSailReducedCoverage
  ScalarAccessBoardRamPma ScalarAccessSourceFetchReadPrefix
  ScalarAccessServedStoreFragmentPma
  ScalarAccessWriteRangeSource ScalarAccessWriteRangeServedPageFault
  ScalarAccessWriteRangeSuccessTrace.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_source_firstn_positive_nonempty len (bytes : list byte) :
  (0 < len)%nat -> (len <= length bytes)%nat -> firstn len bytes <> [].
Proof.
  destruct len as [|len]; [lia|].
  destruct bytes as [|b bytes]; [simpl; lia|].
  simpl. discriminate.
Qed.

Local Lemma scalar_source_enqueue_aux_nonempty pa bytes :
  bytes <> [] -> sbuf_enqueue_bytes_aux pa bytes <> [].
Proof. destruct bytes; cbn; congruence. Qed.

(** A served fragment's own BusStore (if the PMA were I/O) would have to be a
    successful RAM transaction at an in-aperture address.  The exact-board
    fragment theorem therefore forces MainMemory, after which the enqueue is
    nonempty. *)
Local Lemma scalar_source_ram_fragment_output_nonempty
    ram_size cs eff pa len attrs bytes writes buffer suffix ram final :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  (0 < len)%nat ->
  (len <= length bytes)%nat ->
  pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
  scalar_write_range attrs (scalar_physical_checks cs eff AccStore pa len attrs)
    [] pa len bytes writes (None, buffer) ->
  bus_txns_step bus (writes ++ suffix) ram final ->
  buffer <> [].
Proof.
  intros board cfg bus Hlen Hbytes Hpma Hwrite Hserved.
  pose proof (scalar_exact_board_served_store_fragment_is_main_memory
    ram_size cs eff pa len attrs bytes writes buffer suffix ram final Hlen Hpma Hwrite Hserved)
    as Hmain.
  unfold scalar_write_range in Hwrite. rewrite Hmain in Hwrite.
  destruct Hwrite as [Hwrites Hresult].
  inversion Hresult; subst buffer.
  unfold sbuf_enqueue_bytes. cbn.
  apply scalar_source_enqueue_aux_nonempty.
  now apply scalar_source_firstn_positive_nonempty.
Qed.

(** A successful singleton source store starts with an empty buffer.  Its
    only successful outcome on the exact RAM route is MainMemory, which
    enqueues the positive-length byte prefix. *)
Theorem scalar_source_routed_single_range_buffer_nonempty
    ram_size cs priv tlb va len bytes txns buffer final_tlb ram final_ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  0 < ram_size <= 0x80000000 ->
  (0 < len)%nat ->
  (len <= length bytes)%nat ->
  scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)] bytes txns
    (StoreOk buffer final_tlb) ->
  bus_txns_step bus txns ram final_ram ->
  buffer <> [].
Proof.
  intros board cfg bus Hsize Hlen Hbytes Hsource Hbus.
  inversion Hsource as
    [sbuf0 tlb0 bytes0
    | sbuf0 tlb0 va0 len0 rest bytes0 txns0 exc Hwalk
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb Hwalk
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs fault Hwalk Hpma checks Hdenied
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs writes fault sbuf1
      Hwalk Hpma checks Hallowed Hwrite
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs writes sbuf1 tail result
      Hwalk Hpma checks Hallowed Hwrite committed Htail];
    subst; try discriminate.
  unfold committed, scalar_commit_fragment in Htail. cbn [snd] in Htail.
  inversion Htail; subst.
  unfold committed, scalar_commit_fragment in Hbus |- *.
  cbn [fst app] in Hbus |- *. rewrite app_nil_r in Hbus.
  pose proof (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Hwalk) as Hread.
  assert (Hwhole : bus_txns_step bus (walk ++ (writes ++ [])) ram final_ram)
    by now rewrite app_nil_r.
  destruct (scalar_ram_read_prefix (vb_ram_base board) (vb_ram_size board)
    walk (writes ++ []) ram final_ram Hread Hwhole) as [_ Hwrites].
  eapply scalar_source_ram_fragment_output_nonempty; eassumption.
Qed.

(** The two-fragment version decomposes at the first page fragment.  The
    first MainMemory commit gives the exact RAM after its drain; the remaining
    singleton fragment is then handled by the preceding lemma. *)
Theorem scalar_source_routed_split_ranges_buffer_nonempty
    ram_size cs priv tlb va_low len_low va_high len_high bytes data_bus
    buffer final_tlb ram final_ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  0 < ram_size <= 0x80000000 ->
  (0 < len_low)%nat -> (0 < len_high)%nat ->
  (len_low + len_high <= length bytes)%nat ->
  scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    [(va_low, len_low); (va_high, len_high)] bytes data_bus
    (StoreOk buffer final_tlb) ->
  bus_txns_step bus data_bus ram final_ram ->
  buffer <> [].
Proof.
  intros board cfg bus Hsize Hlow Hhigh Hbytes Hsource Hbus.
  destruct (scalar_two_write_ranges_success_trace cfg cs priv tlb va_low len_low va_high len_high
    bytes data_bus buffer final_tlb Hsource)
    as (pa_low & attrs & mid_tlb & walk_low & writes_low & sbuf_low & high_trace &
      Htranslate_low & Hpma_low & Hallow_low & Hwrite_low & Hhigh_store & Htrace & Hmain_data).
  rewrite Htrace in Hbus.
  pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccStore va_low walk_low
    (TransOk pa_low mid_tlb) Htranslate_low) as Hreads_low.
  destruct (scalar_ram_read_prefix (vb_ram_base board) (vb_ram_size board) walk_low
    (writes_low ++ scalar_drain_txns sbuf_low ++ high_trace) ram final_ram Hreads_low Hbus)
    as (Hwalk_low & Hafter_walk).
  pose proof (scalar_exact_board_served_store_fragment_is_main_memory
    ram_size cs (effective_priv cs priv AccStore) pa_low len_low attrs bytes
    writes_low sbuf_low (scalar_drain_txns sbuf_low ++ high_trace) ram final_ram
    Hlow Hpma_low Hwrite_low Hafter_walk) as Hmain_low.
  destruct (Hmain_data Hmain_low) as [Hwrites_low Hsbuf_low].
  change (sbuf_low = sbuf_enqueue_bytes_aux pa_low (firstn len_low bytes)) in Hsbuf_low.
  subst writes_low sbuf_low. cbn [app] in Hafter_walk.
  assert (Hnowrap : bv_unsigned pa_low + Z.of_nat len_low < bv_modulus 64).
  { destruct (runner_sail_main_memory_pma_bounds ram_size 0 pa_low
      (Z.of_nat len_low) AccStore false false attrs Hpma_low Hmain_low)
      as (_ & Hhi).
    change (bv_unsigned pa_low + Z.of_nat len_low < 18446744073709551616). lia. }
  destruct (runner_sail_main_memory_pma_bounds ram_size 0 pa_low
      (Z.of_nat len_low) AccStore false false attrs Hpma_low Hmain_low)
    as (Hlo & Hhi).
  pose proof (scalar_ram_write_fragment_drains (vb_ram_base board) (vb_ram_size board)
    ram pa_low len_low bytes Hlo Hhi Hnowrap) as Hdrain.
  cbn [sbuf_enqueue_bytes] in Hafter_walk, Hdrain.
  change (bus_txns_step bus (scalar_drain_txns
    (sbuf_enqueue_bytes_aux pa_low (firstn len_low bytes))) ram
    (mem_write_bytes ram pa_low (firstn len_low bytes))) in Hdrain.
  pose proof (ram_bus_txns_step_split (vb_ram_base board) (vb_ram_size board)
    _ high_trace ram (mem_write_bytes ram pa_low (firstn len_low bytes)) final_ram
    Hdrain Hafter_walk) as Hhigh_bus.
  assert (Hhigh_bytes : (len_high <= length (skipn len_low bytes))%nat) by
    (rewrite length_skipn; lia).
  eapply scalar_source_routed_single_range_buffer_nonempty; eauto.
Qed.
