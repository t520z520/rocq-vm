(** * Successful physical read ranges in the boot ROM *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import RamChunks ScalarAccessReadRangeSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Local Definition successful_data_read '(request, response) :=
  exists addr width word, request = BusLoad addr width RData /\ response = BusOk word.

Local Lemma scalar_read_chunks_success_is_reads checks reads bytes :
  scalar_read_chunks [] checks reads (inl bytes) ->
  Forall successful_data_read reads.
Proof.
  intros Hread.
  remember (inl bytes) as result eqn:Hresult in Hread.
  revert bytes Hresult.
  induction Hread; intros out Hout; try discriminate.
  - constructor.
  - destruct result as [tail | fault]; [|discriminate].
    constructor.
    + exists pa, w, value. now split.
    + exact (IHHread tail eq_refl).
Qed.

Local Lemma scalar_exact_board_rom_reads_route reads sys :
  Forall successful_data_read reads ->
  bus_txns_step (ram_bus_step (vb_rom_base board) (vb_rom_size board))
    reads (sys_rom sys) (sys_rom sys) ->
  bus_txns_step (bus_route_step board (MasterHart 0)) reads sys sys.
Proof.
  intro Hreads.
  induction Hreads as [|[request response] rest Hread Hshape IH]; intro Hbus.
  - constructor.
  - destruct Hread as (pa & w & value & -> & ->).
    inversion Hbus as [|req resp tail initial mid final Hhead Htail]; subst.
    pose proof (ram_load_pure _ _ _ _ _ _ _ _ Hhead) as Hsame. subst mid.
    inversion Hhead as [a width kind rom Hrange | | |]; subst.
    eapply BusTxns_Cons with (s1 := sys); [|exact (IH Htail)].
    destruct sys. apply Route_ROM; [exact Hrange|].
    now apply Rom_Load.
Qed.

Theorem scalar_exact_board_rom_read_range_prepend translate cs priv tlb
    sys va pa len tlb' walk rest tail result :
  translate cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some pma_rom_attrs ->
  scalar_first_denied
    (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa len pma_rom_attrs) = None ->
  0x1000 <= bv_unsigned pa ->
  bv_unsigned pa + Z.of_nat len <= 0x2000 ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  scalar_read_ranges translate cfg cs priv [] tlb' rest tail result ->
  exists reads,
    scalar_read_ranges translate cfg cs priv [] tlb ((va, len) :: rest)
      (walk ++ reads ++ tail)
      (match result with
       | LoadOk later tlb'' => LoadOk (mem_read_bytes (sys_rom sys) pa len ++ later) tlb''
       | LoadFault exc fault tlb'' => LoadFault exc fault tlb''
       end) /\
    flat_map data_read_bytes reads = addressed_bytes pa (mem_read_bytes (sys_rom sys) pa len) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) reads sys sys.
Proof.
  intros Htranslate Hpma Hallowed Hlo Hhi Hwrap Hrest.
  destruct (scalar_ram_read_chunks_success (vb_rom_base board) (vb_rom_size board)
    cs (effective_priv cs priv AccLoad) (sys_rom sys) pa len pma_rom_attrs
    Hallowed Hlo Hhi Hwrap) as (reads & Hread & Hbytes & Hbus).
  exists reads. split.
  - eapply ScalarReadRangesNext with (attrs := pma_rom_attrs) (result := result).
    + exact Htranslate.
    + exact Hpma.
    + now right.
    + exact Hread.
    + exact Hrest.
  - split; [exact Hbytes|].
    apply scalar_exact_board_rom_reads_route; [|exact Hbus].
    exact (scalar_read_chunks_success_is_reads _ _ _ Hread).
Qed.
