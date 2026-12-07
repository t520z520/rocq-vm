(** * Recover a RAM STORE route from a nonempty served source store buffer *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus RunnerSailReducedCoverage
  StoreBuffer ScalarAccessMisalignedRam ScalarAccessBoardRamPma ScalarAccessSourceFetchReadPrefix.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_served_singleton_write_range_from_bus ram_size cs priv tlb va len bytes txns buffer final_tlb ram final_ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccStore in
  0 < ram_size <= 0x80000000 ->
  (0 < len)%nat ->
  scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)] bytes txns
    (StoreOk buffer final_tlb) ->
  bus_txns_step bus txns ram final_ram ->
  buffer <> [] ->
  exists pa,
    translate_addr_direct cfg cs tlb priv AccStore va txns (TransOk pa final_tlb) /\
    bus_txns_step bus txns ram ram /\
    buffer = sbuf_enqueue_bytes_aux pa (firstn len bytes) /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true.
Proof.
  intros board cfg bus eff Hsize Hlen Hsource Hbus Hnonempty.
  inversion Hsource as
    [sbuf0 tlb0 bytes0
    | sbuf0 tlb0 va0 len0 rest bytes0 walk exc Hwalk
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb Hwalk Hpma
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs fault Hwalk Hpma checks Hdenied
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs writes fault sbuf1 Hwalk Hpma checks Hallow Hwrite
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa mid_tlb attrs writes sbuf1 tail result
      Hwalk Hpma checks Hallow Hwrite committed Htail];
    subst; try discriminate.
  unfold committed, scalar_commit_fragment in Htail. cbn [snd] in Htail.
  inversion Htail; subst.
  unfold scalar_write_range in Hwrite.
  destruct (pma_mem_type attrs) eqn:Hram.
  - destruct Hwrite as [-> Hbuffer]. injection Hbuffer as Hbuffer.
    unfold committed, scalar_commit_fragment in Hbus |- *. cbn [fst app] in Hbus |- *.
    rewrite app_nil_r in Hbus |- *.
    destruct (runner_sail_main_memory_pma_bounds ram_size 0 pa (Z.of_nat len) AccStore false false
      attrs Hpma Hram) as (Hlo & Hhi).
    assert (Hvalid : paddr_valid pa = true).
    { unfold paddr_valid. apply bool_decide_true.
      change (bv_unsigned pa < 72057594037927936). lia. }
    destruct (scalar_sail_board_ram_pma_allows ram_size 0 pa (Z.of_nat len)
      Hsize ltac:(lia) Hlo Hhi Hvalid) as (_ & Hram_pma & _).
    change (pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some pma_ram_attrs) in Hram_pma.
    rewrite Hram_pma in Hpma. injection Hpma as Hattrs. subst attrs.
    assert (Hwalk_bus : bus_txns_step bus walk ram ram).
    { pose proof (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Hwalk) as Hread.
      assert (Hwhole : bus_txns_step bus (walk ++ []) ram final_ram) by now rewrite app_nil_r.
      exact (proj1 (scalar_ram_read_prefix (vb_ram_base board) (vb_ram_size board)
        walk [] ram final_ram Hread Hwhole)). }
    exists pa. refine (conj Hwalk (conj Hwalk_bus (conj Hbuffer (conj Hallow _)))).
    unfold sail_physical_byte_range. apply bool_decide_true. now split.
  - destruct Hwrite as (fault & reads & _ & _ & Hbuffer).
    injection Hbuffer as Hbuffer. contradiction.
Qed.

Theorem scalar_served_singleton_write_range ram_size cs priv tlb va len bytes txns buffer final_tlb ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccStore in
  0 < ram_size <= 0x80000000 ->
  (0 < len)%nat ->
  scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)] bytes txns
    (StoreOk buffer final_tlb) ->
  bus_txns_step bus txns ram ram ->
  buffer <> [] ->
  exists pa,
    translate_addr_direct cfg cs tlb priv AccStore va txns (TransOk pa final_tlb) /\
    bus_txns_step bus txns ram ram /\
    buffer = sbuf_enqueue_bytes_aux pa (firstn len bytes) /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true.
Proof.
  exact (scalar_served_singleton_write_range_from_bus ram_size cs priv tlb va len bytes txns
    buffer final_tlb ram ram).
Qed.

Theorem scalar_sail_board_served_singleton_store_policy ram_size cs priv tlb va w source txns
    buffer final_tlb ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccStore in
  let len := width_bytes w in
  let bytes := word_to_le_bytes w source in
  0 < ram_size <= 0x80000000 ->
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, len)] ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes txns
    (StoreOk buffer final_tlb) ->
  bus_txns_step bus txns ram ram ->
  buffer <> [] ->
  exists pa,
    translate_addr_direct cfg cs tlb priv AccStore va txns (TransOk pa final_tlb) /\
    bus_txns_step bus txns ram ram /\
    buffer = sbuf_enqueue_bytes_aux pa bytes /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true.
Proof.
  intros board cfg bus eff len bytes Hsize Hmisalign Hranges Hstore Hbus Hbuffer.
  pose proof (proj1 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
    tlb va w bytes txns (StoreOk buffer final_tlb) eq_refl Hmisalign) Hstore) as Hwrite.
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w) bytes txns (StoreOk buffer final_tlb)) in Hwrite.
  rewrite Hranges in Hwrite.
  pose proof (scalar_served_singleton_write_range ram_size cs priv tlb va len bytes txns buffer
    final_tlb ram Hsize ltac:(destruct w; cbv [len width_bytes]; lia) Hwrite Hbus Hbuffer) as Hroute.
  assert (Hlength : len = length bytes) by (unfold len, bytes; now rewrite length_word_to_le_bytes).
  replace (firstn len bytes) with bytes in Hroute by (rewrite Hlength; symmetry; apply firstn_all).
  exact Hroute.
Qed.
