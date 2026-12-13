(** * Cache coherence follows from the bytes committed by the low STORE fragment *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardRamPma ScalarAccessSourceFetchReadPrefix ScalarAccessSourceGeometry
  ScalarAccessWriteRangeSource ScalarAccessWriteRangeServedPageFault
  ScalarAccessRamStoreICacheValues ICacheBoundary
  ScalarAccessBoardExactPmaReachableSplitStoreAdmissibleTrap.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition base := vb_ram_base board.
Local Definition size := vb_ram_size board.
Local Definition bus := ram_bus_step base size.

Local Lemma scalar_split_store_contained_ram_pma pa len :
  (0 < len)%nat ->
  sail_physical_byte_range base size pa len = true ->
  pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some pma_ram_attrs /\
  base <= bv_unsigned pa /\ bv_unsigned pa + Z.of_nat len <= base + size /\
  bv_unsigned pa + Z.of_nat len < bv_modulus 64.
Proof.
  intros Hlen Hrange.
  unfold sail_physical_byte_range in Hrange. apply bool_decide_eq_true_1 in Hrange.
  change (0x80000000 <= bv_unsigned pa /\
    bv_unsigned pa + Z.of_nat len <= 0x80000000 + 0x80000000) in Hrange.
  destruct Hrange as [Hbase Htop].
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936). lia. }
  destruct (scalar_sail_board_ram_pma_allows 0x80000000 0 pa (Z.of_nat len)
    ltac:(lia) ltac:(lia) Hbase Htop Hvalid) as (_ & Hsource & _).
  split; [exact Hsource|]. split; [exact Hbase|]. split; [exact Htop|].
  change (bv_unsigned pa + Z.of_nat len < 18446744073709551616). lia.
Qed.

Local Lemma scalar_split_store_served_walk_is_read_only cs priv tlb va txns result ram final :
  translate_addr_direct cfg cs tlb priv AccStore va txns result ->
  bus_txns_step bus txns ram final ->
  Forall ram_load_transaction txns /\ final = ram.
Proof.
  intros Hwalk Hrun.
  pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccStore va txns result Hwalk) as Hread.
  destruct (scalar_ram_read_prefix base size txns [] ram final Hread
    ltac:(rewrite app_nil_r; exact Hrun)) as [_ Hempty].
  inversion Hempty; subst. exact (conj Hread eq_refl).
Qed.

Local Lemma scalar_split_store_faulting_fragment_is_read_only cs priv tlb va len bytes
    txns exc fault_va result_sbuf final_tlb ram final :
  (0 < len)%nat ->
  (forall pa walk tlb' attrs,
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
    sail_physical_byte_range base size pa len = true) ->
  scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)] bytes txns
    (StoreFault exc fault_va result_sbuf final_tlb) ->
  bus_txns_step bus txns ram final ->
  Forall ram_load_transaction txns /\ final = ram.
Proof.
  intros Hlen Hroute Hsource Hbus.
  inversion Hsource as
    [sbuf0 tlb0 bytes0
    | sbuf0 tlb0 va0 len0 rest bytes0 walk fault Hwalk
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa tlb' Hwalk Hpma
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa tlb' attrs fault Hwalk Hpma chunks Hdenied
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa tlb' attrs writes fault sbuf1 Hwalk Hpma chunks Hallow Hwrite
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa tlb' attrs writes sbuf1 tail result
      Hwalk Hpma chunks Hallow Hwrite committed Htail]; subst.
  - eapply scalar_split_store_served_walk_is_read_only; eassumption.
  - eapply scalar_split_store_served_walk_is_read_only; eassumption.
  - eapply scalar_split_store_served_walk_is_read_only; eassumption.
  - destruct (scalar_ram_read_prefix base size walk writes ram final
      (scalar_source_translation_only_loads cfg cs tlb priv AccStore va walk _ Hwalk)
      Hbus) as [Hserved _].
    pose proof (Hroute pa walk _ attrs Hwalk Hserved Hpma) as Hrange.
    destruct (scalar_split_store_contained_ram_pma pa len Hlen Hrange) as [Hram _].
    change (pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs) in Hpma.
    rewrite Hram in Hpma. injection Hpma as <-.
    unfold scalar_write_range in Hwrite. simpl in Hwrite. destruct Hwrite as [_ Herr]. discriminate Herr.
  - inversion Htail.
Qed.

Theorem scalar_exact_board_split_store_faulting_ranges_commit_only_low
    sys h tlb va first width bytes txns exc fault_va result_sbuf final_tlb final_ram :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let ram := sys_ram sys in
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat (width - first) in
  let va_high := @add_vec_int 64 va first in
  let low_bytes := firstn len_low bytes in
  0 < first < width ->
  scalar_exact_board_split_store_accepted_routes_are_ram sys h tlb va first width bytes ->
  scalar_write_ranges translate_addr_direct cfg cs priv [] tlb [(va, len_low); (va_high, len_high)]
    bytes txns (StoreFault exc fault_va result_sbuf final_tlb) ->
  bus_txns_step bus txns ram final_ram ->
  (final_ram = ram /\ Forall ram_load_transaction txns) \/
  (exists pa_low mid_tlb walk_low high_trace,
    let drain := scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) in
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
    bus_txns_step bus walk_low ram ram /\
    pma_check_range cfg pa_low first AccStore false false = Some pma_ram_attrs /\
    scalar_first_denied
      (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa_low len_low pma_ram_attrs) = None /\
    txns = walk_low ++ drain ++ high_trace /\
    bus_txns_step bus drain ram final_ram /\
    final_ram = mem_write_bytes ram pa_low low_bytes /\
    Forall ram_load_transaction high_trace).
Proof.
  intros cs priv ram len_low len_high va_high low_bytes Hbounds [Hram_low Hram_high] Hsource Hbus.
  assert (Hwidth_low : Z.of_nat len_low = first) by (unfold len_low; apply Z2Nat.id; lia).
  assert (Hwidth_high : Z.of_nat len_high = width - first) by (unfold len_high; apply Z2Nat.id; lia).
  assert (Hlen_low : (0 < len_low)%nat) by (apply Nat2Z.inj_lt; rewrite Hwidth_low; lia).
  assert (Hlen_high : (0 < len_high)%nat) by (apply Nat2Z.inj_lt; rewrite Hwidth_high; lia).
  inversion Hsource as
    [sbuf0 tlb0 bytes0
    | sbuf0 tlb0 va0 len0 rest bytes0 walk fault Hwalk
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa tlb' Hwalk Hpma
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa tlb' attrs fault Hwalk Hpma chunks Hdenied
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa tlb' attrs writes fault sbuf1 Hwalk Hpma chunks Hallow Hwrite
    | sbuf0 tlb0 va0 len0 rest bytes0 walk pa tlb' attrs writes sbuf1 tail result
      Hwalk Hpma chunks Hallow Hwrite committed Htail].
  all: try subst sbuf0; try subst tlb0; try subst va0; try subst len0;
    try subst rest; try subst bytes0; try subst txns; try subst result;
    try subst exc; try subst fault_va; try subst result_sbuf; try subst final_tlb.
  - left. apply and_comm. eapply scalar_split_store_served_walk_is_read_only; eassumption.
  - left. apply and_comm. eapply scalar_split_store_served_walk_is_read_only; eassumption.
  - left. apply and_comm. eapply scalar_split_store_served_walk_is_read_only; eassumption.
  - destruct (scalar_ram_read_prefix base size walk writes ram final_ram
      (scalar_source_translation_only_loads cfg cs tlb priv AccStore va walk _ Hwalk)
      Hbus) as [Hserved _].
    assert (Hpma' : pma_check_range cfg pa first AccStore false false = Some attrs).
    { rewrite <- Hwidth_low. exact Hpma. }
    pose proof (Hram_low pa walk _ attrs Hwalk Hserved Hpma') as Hrange.
    destruct (scalar_split_store_contained_ram_pma pa len_low Hlen_low Hrange) as [Hram _].
    change (pma_check_range cfg pa (Z.of_nat len_low) AccStore false false = Some attrs) in Hpma.
    rewrite Hram in Hpma. injection Hpma as <-.
    unfold scalar_write_range in Hwrite. simpl in Hwrite. destruct Hwrite as [_ Herr]. discriminate Herr.
  - right.
    cbn [scalar_commit_fragment fst snd] in Hbus, Htail.
    destruct (scalar_ram_read_prefix base size walk
      (writes ++ scalar_drain_txns sbuf1 ++ tail) ram final_ram
      (scalar_source_translation_only_loads cfg cs tlb priv AccStore va walk _ Hwalk)
      Hbus) as [Hserved Hrest].
    assert (Hpma' : pma_check_range cfg pa first AccStore false false = Some attrs).
    { rewrite <- Hwidth_low. exact Hpma. }
    pose proof (Hram_low pa walk _ attrs Hwalk Hserved Hpma') as Hrange.
    destruct (scalar_split_store_contained_ram_pma pa len_low Hlen_low Hrange)
      as (Hram & Hlo & Hhi & Hnowrap).
    change (pma_check_range cfg pa (Z.of_nat len_low) AccStore false false = Some attrs) in Hpma.
    rewrite Hram in Hpma. injection Hpma as <-.
    unfold scalar_write_range in Hwrite. simpl in Hwrite.
    destruct Hwrite as (-> & Hbuffer). injection Hbuffer as Hbuffer. subst sbuf1.
    cbn [app] in Hrest.
    unfold sbuf_enqueue_bytes in Hrest. cbn [app] in Hrest.
    pose proof (scalar_ram_write_fragment_drains base size ram pa len_low bytes Hlo Hhi Hnowrap) as Hdrain.
    set (mid_ram := mem_write_bytes ram pa low_bytes).
    set (low_drain := scalar_drain_txns (sbuf_enqueue_bytes_aux pa low_bytes)).
    pose proof (ram_bus_txns_step_split base size low_drain tail ram mid_ram final_ram Hdrain Hrest)
      as Hhigh_bus.
    assert (Hhigh_ram : forall pa_high walk_high high_tlb high_attrs,
      translate_addr_direct cfg cs tlb' priv AccStore va_high walk_high (TransOk pa_high high_tlb) ->
      bus_txns_step bus walk_high mid_ram mid_ram ->
      pma_check_range cfg pa_high (Z.of_nat len_high) AccStore false false = Some high_attrs ->
      sail_physical_byte_range base size pa_high len_high = true).
    { intros pa_high walk_high high_tlb high_attrs Hhigh Hserved_high Hpma_high.
      apply (Hram_high pa tlb' walk pa_high high_tlb walk_high high_attrs Hwalk Hserved Hdrain
        Hhigh Hserved_high). rewrite <- Hwidth_high. exact Hpma_high. }
    destruct (scalar_split_store_faulting_fragment_is_read_only cs priv tlb' va_high len_high
      (skipn len_low bytes) tail exc fault_va result_sbuf final_tlb mid_ram final_ram
      Hlen_high Hhigh_ram Htail Hhigh_bus) as [Hhigh_reads ->].
    exists pa, tlb', walk, tail. split; [exact Hwalk|]. split; [exact Hserved|].
    split; [rewrite <- Hwidth_low; exact Hram|]. split; [exact Hallow|].
    split; [reflexivity|]. split; [exact Hdrain|].
    exact (conj eq_refl Hhigh_reads).
Qed.

Theorem scalar_exact_board_split_store_fault_preserves_icache_from_low_bytes
    sys h tlb va first width bytes txns exc fault_va result_sbuf final_tlb final_ram ic :
  let ram := sys_ram sys in
  let len_low := Z.to_nat first in
  let low_bytes := firstn len_low bytes in
  let cs := hart_csr h in
  let priv := hart_priv h in
  0 < first < width ->
  scalar_exact_board_split_store_accepted_routes_are_ram sys h tlb va first width bytes ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa first AccStore false false = Some pma_ram_attrs ->
    scalar_first_denied
      (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len_low pma_ram_attrs) = None ->
    scalar_icache_write_compatible ic pa low_bytes) ->
  scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    [(va, len_low); (@add_vec_int 64 va first, Z.to_nat (width - first))]
    bytes txns (StoreFault exc fault_va result_sbuf final_tlb) ->
  bus_txns_step bus txns ram final_ram ->
  icache_byte_matches_ram ram ic ->
  icache_byte_matches_ram final_ram ic.
Proof.
  intros ram len_low low_bytes cs priv Hbounds Hroute Hcompatible Hsource Hbus Hcache.
  destruct (scalar_exact_board_split_store_faulting_ranges_commit_only_low
    sys h tlb va first width bytes txns exc fault_va result_sbuf final_tlb final_ram
    Hbounds Hroute Hsource Hbus)
    as [(-> & _) |
        (pa & tlb' & walk & high_trace & Hwalk & Hserved & Hpma & Hallow & _ & _ & -> & _)].
  - exact Hcache.
  - apply scalar_icache_coherent_write_compatible; [|exact Hcache].
    exact (Hcompatible pa walk tlb' Hwalk Hserved Hpma Hallow).
Qed.
