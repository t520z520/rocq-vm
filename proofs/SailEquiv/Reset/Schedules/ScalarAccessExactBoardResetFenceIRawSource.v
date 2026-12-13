(** Source-side cold-reset FENCE.I macro.
    Proves the real raw-RAM Bare fetch and the `StepUsing_FenceI` retirement,
    without importing the paired Bare fetch/Sail macro or exact Fence replay. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVM.Base Require Import Platform.
From RocqVMProofs.SailEquiv Require Import BareFetch RamChunks SeqMacroOutcome
  ScalarAccessBoardInitialBare ScalarAccessBoardSourceFetchTotal
  ScalarAccessPagedFetchDirect ScalarAccessBoardFenceIRawNonCompressed
  ScalarAccessBoardFenceIRawSource.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_raw_fencei_source_round `{FloatOps} ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let cfg := board_to_platform_cfg board 0 in
  let raw := ram_word32 ram (hart_pc h) in
  decode32 raw = Some I_FenceI ->
  exists fetch_txns,
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HRetired fetch_txns)
      (set_sbuf
        (retire_to (set_icache (set_tlb h (hart_tlb h)) ∅)
          (bv_add_Z (hart_pc h) 4)) []) ram.
Proof.
  intros board sys h cfg raw Hdecode.
  assert (Hsize : 4 <= 0x80000000 <= 0x80000000) by lia.
  assert (Hwait : hart_wait h = false) by exact (proj1 scalar_board_reset_hart_quiescent).
  assert (Hempty : hart_sbuf h = []) by exact (proj1 (proj2 scalar_board_reset_hart_quiescent)).
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None).
  { exact (scalar_board_reset_pending_interrupt_none 0x80000000 ram disk sectors). }
  assert (Hrange : range_contains (vb_ram_base board) (vb_ram_size board)
      (hart_pc h) W4 = true).
  { exact (scalar_board_reset_pc_in_ram 0x80000000 Hsize). }
  assert (Hvalid : paddr_valid (hart_pc h) = true) by reflexivity.
  destruct (scalar_fetch_word_range_halves (vb_ram_base board) (vb_ram_size board)
    (hart_pc h) Hvalid Hrange) as [Hrange_lo Hrange_hi].
  assert (Hpmp_lo : pmp_check (csr_pmp (hart_csr h)) (hart_priv h)
      (hart_pc h) W2 AccFetch = true).
  { reflexivity. }
  assert (Hpmp_hi : pmp_check (csr_pmp (hart_csr h)) (hart_priv h)
      (bv_add_Z (hart_pc h) 2) W2 AccFetch = true).
  { reflexivity. }
  assert (Hpma_lo : pma_check_access cfg (hart_pc h) W2 AccFetch false false <> None).
  { apply (proj2 (scalar_sail_board_fetch_pma_allows_iff_range 0x80000000 0
      (hart_pc h) W2 ltac:(lia))); assumption. }
  assert (Hpma_hi : pma_check_access cfg (bv_add_Z (hart_pc h) 2) W2
      AccFetch false false <> None).
  { apply (proj2 (scalar_sail_board_fetch_pma_allows_iff_range 0x80000000 0
      (bv_add_Z (hart_pc h) 2) W2 ltac:(lia))); assumption. }
  assert (Halign : bv_bit (hart_pc h) 0 = false).
  { reflexivity. }
  assert (Hbase : is_compressed (ram_half (sys_ram sys) (hart_pc h)) = false).
  { apply ram_word32_not_compressed.
    exact (scalar_fencei_raw_low_bits (ram_word32 (sys_ram sys) (hart_pc h)) Hdecode). }
  set (pc := hart_pc h).
  set (high := bv_add_Z pc 2).
  set (lo := ram_half ram pc).
  set (hi := ram_half ram high).
  set (ic1 := icache_insert_half (hart_icache h) pc lo).
  set (ic2 := icache_insert_half ic1 high hi).
  set (fetch_txns := fetch32_txns ram pc).
  assert (Hlo_fetch : fetch_half_using translate_addr_direct cfg (hart_csr h) (hart_tlb h)
      (hart_icache h) (hart_priv h) pc [ram_read_txn ram RFetch (pc, W2)]
      (HalfOk lo (hart_tlb h) ic1)).
  { unfold ram_read_txn, ic1, lo. eapply FetchHalf_BusOk with (txns := []) (pa := pc).
    - apply TransDirect_Bare. reflexivity.
    - exact Hpmp_lo.
    - exact Hpma_lo. }
  assert (Hhi_fetch : fetch_half_using translate_addr_direct cfg (hart_csr h) (hart_tlb h)
      ic1 (hart_priv h) high [ram_read_txn ram RFetch (high, W2)]
      (HalfOk hi (hart_tlb h) ic2)).
  { unfold ram_read_txn, ic2, hi. eapply FetchHalf_BusOk with (txns := []) (pa := high).
    - apply TransDirect_Bare. reflexivity.
    - exact Hpmp_hi.
    - exact Hpma_hi. }
  assert (Hfetch : fetch_instr_direct cfg h fetch_txns
      (FetchOk 4 raw (Some I_FenceI) (hart_tlb h) ic2)).
  { unfold fetch_txns, fetch32_txns. rewrite <- Hdecode.
    change raw with (bv_concat 32 hi lo).
    eapply Fetch_32Ok with
      (txns1 := [ram_read_txn ram RFetch (pc, W2)])
      (txns2 := [ram_read_txn ram RFetch (high, W2)]);
      [exact Halign | exact Hlo_fetch | exact Hbase | exact Hhi_fetch]. }
  assert (Hbus : bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      fetch_txns (sys_ram sys) (sys_ram sys)).
  { unfold fetch_txns, fetch32_txns. cbn [ram_read_txn].
    econstructor; [now apply Ram_Load |].
    econstructor; [now apply Ram_Load | constructor]. }
  exists fetch_txns.
  eapply scalar_fencei_labeled_source_retirement_from_fetch; eauto.
Qed.
