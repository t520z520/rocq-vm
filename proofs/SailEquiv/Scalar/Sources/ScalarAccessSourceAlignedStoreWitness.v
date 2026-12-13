(** Source-only extraction of a single successful, aligned scalar STORE.
    The RAM-aperture premise on the emitted source transactions rules out the
    MMIO-success constructor: under the exact board PMA map, an address in RAM
    has MainMemory attributes and therefore cannot be an IoOk store. *)
From Stdlib Require Import List ZArith Lia Bool Program.Equality.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MemComposition ScalarAccessBoardRamPma
  ScalarAccessSourceBoardMacro RunnerSailReducedCoverage.

Import ListNotations.
Open Scope Z_scope.

Local Definition source_store_board := sail_rva20s64_board_config 0x80000000.
Local Definition source_store_cfg := board_to_platform_cfg source_store_board 0.

(** The exact source PMA map selects ordinary RAM attributes on every byte
    range inside the board RAM aperture. *)
Lemma scalar_source_aligned_store_ram_pma pa w :
  0x80000000 <= bv_unsigned pa ->
  bv_unsigned pa + width_bytes_Z w <= 0x100000000 ->
  pma_check_access source_store_cfg pa w AccStore false false = Some pma_ram_attrs.
Proof.
  intros Hlo Hhi.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hwidth : 0 < width_bytes_Z w) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    pose proof (bv_unsigned_in_range 64 pa). change (bv_unsigned pa < 72057594037927936). lia. }
  unfold source_store_cfg, source_store_board, pma_check_access, pma_check_range.
  rewrite Hvalid.
  rewrite scalar_sail_board_ram_pma_lookup by (try assumption; lia).
  reflexivity.
Qed.

(** A successful aligned source STORE served only by in-aperture RAM requests
    must be the MainMemory/enqueue case. This returns the translated address,
    exact walk and buffer witness, and hence the absolute RAM lower bound for
    every later drain request generated from the returned buffer. *)
Theorem scalar_source_store_scalar_aligned_ram_witness
    cs priv sbuf tlb va w bytes txns buffer tlb' :
  is_aligned va w = true ->
  Forall (fun t => req_in_range 0x80000000 0x80000000 (fst t) = true) txns ->
  store_scalar_using translate_addr_direct source_store_cfg cs priv sbuf tlb
    va w bytes txns (StoreOk buffer tlb') ->
  exists pa walk attrs,
    translate_addr_direct source_store_cfg cs tlb priv AccStore va walk
      (TransOk pa tlb') /\
    pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa w AccStore = true /\
    pma_check_access source_store_cfg pa w AccStore false false = Some attrs /\
    pma_mem_type attrs = MainMemory /\
    buffer = sbuf_enqueue_bytes sbuf pa (firstn (width_bytes w) bytes) /\
    txns = walk /\
    0x80000000 <= bv_unsigned pa /\
    bv_unsigned pa + width_bytes_Z w <= 0x100000000.
Proof.
  intros Haligned Hrequests Hstore.
  assert (Hrem : Z.rem (bv_unsigned va) (width_bytes_Z w) = 0).
  { rewrite Z.rem_mod_nonneg.
    - unfold is_aligned in Haligned. exact (bool_decide_eq_true_1 _ Haligned).
    - pose proof (bv_unsigned_in_range 64 va). change (bv_modulus 64) with (2 ^ 64) in H.
      lia.
    - destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  unfold store_scalar_using in Hstore.
  rewrite Haligned, andb_false_r, (split_access_chunks_aligned va w Hrem) in Hstore.
  (* Invert the singleton list node, its empty tail, and the sole successful
     chunk. Indexed destruction removes the fault constructors automatically. *)
  dependent destruction Hstore.
  dependent destruction Hstore.
  dependent destruction H.
  (* RAM enqueue: the exact board's MainMemory PMA interval is RAM. *)
  - match goal with
    | Hmain : pma_mem_type ?attrs = MainMemory,
      Hpma : pma_check_access source_store_cfg ?pa w AccStore false false = Some attrs,
      Htrans : translate_addr_direct source_store_cfg cs tlb priv AccStore va ?walk
        (TransOk pa tlb') |- _ =>
        exists pa, walk, attrs;
        assert (Hbounds : 0x80000000 <= bv_unsigned pa /\
          bv_unsigned pa + width_bytes_Z w <= 0x100000000);
        [apply RunnerSailReducedCoverage.runner_sail_main_memory_pma_bounds with
            (ram_size := 0x80000000) (hid := 0%nat) (acc := AccStore) (lrsc := false) (ptw := false) (attrs := attrs);
         [unfold pma_check_access in Hpma; exact Hpma|exact Hmain]
        |];
        repeat split; try assumption; try exact Htrans; try exact Hmain;
        try (now rewrite app_nil_r); try exact (proj1 Hbounds); try (change
          (bv_unsigned pa + width_bytes_Z w <= 0x100000000); exact (proj2 Hbounds))
    end.
  (* I/O success cannot be RAM-routed under the exact board PMA map. *)
  - exfalso.
    rewrite app_nil_r in Hrequests.
    apply Forall_app in Hrequests as [_ Hlast].
    inversion Hlast as [|last rest Hlast_req Hlast_rest]; subst.
    rename Hlast_req into Hrange.
    cbn [req_in_range] in Hrange.
    unfold range_contains in Hrange. apply bool_decide_eq_true_1 in Hrange.
    destruct Hrange as [Hlo Hhi].
    change (bv_unsigned pa + width_bytes_Z w <= 0x100000000) in Hhi.
    pose proof (scalar_source_aligned_store_ram_pma pa w Hlo Hhi) as Hram_pma.
    rewrite Hram_pma in H1. inversion H1; subst attrs.
    discriminate H2.
Qed.
