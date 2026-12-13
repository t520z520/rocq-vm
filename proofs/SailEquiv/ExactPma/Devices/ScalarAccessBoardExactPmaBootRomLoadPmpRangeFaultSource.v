(** * Source boot ROM reads before the first denied PMP chunk *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus RamChunks BoardMmioTrace
  ScalarAccessReadRangeFaultPartition ScalarAccessReadRangeFaultSource
  ScalarAccessBoardExactPmaBootRomReadRangeSource ScalarAccessBoardExactPmaBootRomReadProjection.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition read_access (check : paddr * AccessWidth * bool) : paddr * AccessWidth :=
  (fst (fst check), snd (fst check)).

Theorem scalar_exact_board_boot_rom_read_pmp_fault_source translate cs priv tlb tlb'
    sys va pa len rest walk fault :
  let eff := effective_priv cs priv AccLoad in
  translate cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some pma_rom_attrs ->
  (1 <= len <= 8)%nat ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_rom_attrs) = Some fault ->
  sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa len = true ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  exists reads prefix_len,
    scalar_read_ranges translate cfg cs priv [] tlb ((va, len) :: rest)
      (walk ++ reads) (LoadFault ExcLoadAccessFault (scalar_fault_address va pa fault) tlb') /\
    scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa len pma_rom_attrs)
      reads (inr fault) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) reads sys sys /\
    board_mmio_trace board reads = [] /\
    flat_map data_read_bytes reads = addressed_bytes pa (mem_read_bytes (sys_rom sys) pa prefix_len) /\
    (prefix_len <= len)%nat.
Proof.
  intros eff Htrans Hpma Hlen Hdenied Hbounds Hwrap.
  unfold sail_physical_byte_range in Hbounds.
  apply bool_decide_eq_true_1 in Hbounds as [Hlo Hhi].
  assert (Hdenied_ram : scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = Some fault)
    by exact Hdenied.
  destruct (scalar_read_first_denied_prefix_has_partition cs eff pa len pma_ram_attrs fault
    Hlen eq_refl Hdenied_ram) as (prefix & width & suffix & prefix_len & Hshape & Hall & Hpart & Hlenprefix).
  set (rom := sys_rom sys).
  set (reads := map (ram_read_txn rom RData) (map read_access prefix)).
  assert (Hchunks : scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa len pma_rom_attrs)
    reads (inr fault)).
  { change (scalar_read_chunks [] (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) reads (inr fault)).
    rewrite Hshape. unfold reads. rewrite map_map.
    exact (scalar_read_chunks_denied_after_prefix rom [] prefix fault width suffix Hall). }
  destruct (scalar_read_prefix_ram_effect (vb_rom_base board) (vb_rom_size board)
    rom pa prefix_len (map read_access prefix) Hpart Hlo
    ltac:(clear - Hhi Hlenprefix; lia) ltac:(clear - Hwrap Hlenprefix; lia))
    as [Hbus Hbytes].
  assert (Hreads : Forall ScalarAccessBoardExactPmaBootRomReadRangeSource.successful_data_read reads).
  { unfold reads. apply Forall_forall. intros txn Hin.
    apply in_map_iff in Hin as ([addr w] & <- & _).
    unfold ram_read_txn. exists addr, w, (le_bytes_to_word64 (mem_read_bytes rom addr (width_bytes w))). split; reflexivity. }
  exists reads, prefix_len. split.
  - eapply ScalarReadRangesAccessFault; [exact Htrans | exact Hpma | now right | exact Hchunks].
  - split; [exact Hchunks|]. split.
    + exact (ScalarAccessBoardExactPmaBootRomReadRangeSource.scalar_exact_board_rom_reads_route
        reads sys Hreads Hbus).
    + split; [|exact (conj Hbytes Hlenprefix)].
      apply (scalar_exact_board_rom_slave_reads_project_empty 0x80000000 reads rom rom).
      * eapply Forall_impl; [|exact Hreads].
        intros [req resp] (addr & w & value & -> & ->). now exists addr, w, value.
      * exact Hbus.
Qed.
