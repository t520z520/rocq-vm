(** * Add privileged returns, TLB flush and misaligned LR/SC to base dispatch *)
From Stdlib Require Import ZArith Relations.Relation_Operators Classical_Prop.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge LrScEquiv WfiBoundary
  WfiEquiv_ActiveBody ScalarAccessBoardInitialBare ScalarAccessBoardClockSchedule
  ScalarAccessBoardReservationProfile ScalarAccessBoardFetchReplay
  ScalarAccessBoardDispatchCoverage ScalarAccessBoardDispatchInteger
  ScalarAccessBoardDispatchFence ScalarAccessBoardDispatchBaseResidual
  ScalarAccessBoardReturn ScalarAccessBoardDispatchReturn ScalarAccessBoardSfenceAll
  ScalarAccessBoardDispatchSfence ScalarAccessBoardDispatchLrScMisaligned.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.

Inductive scalar_base_return_flush_lrsc_encoding h s raw : Prop :=
| ScalarBasePermittedReturn sret :
    raw = scalar_return_raw sret ->
    scalar_return_permitted h sret ->
    scalar_base_return_flush_lrsc_encoding h s raw
| ScalarBasePermittedSfenceAll :
    raw = scalar_sfence_all_word ->
    scalar_sfence_allowed h ->
    scalar_base_return_flush_lrsc_encoding h s raw
| ScalarBaseMisalignedLrSc :
    bv_extract 0 7 raw = Z_to_bv 7 0x2F ->
    scalar_base_misaligned_lrsc_encoding h s raw ->
    scalar_base_return_flush_lrsc_encoding h s raw.

Theorem scalar_base_fetch_coverage_after_return_flush_lrsc `{FloatOps}
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z) :
  (forall step_no sys h s txns raw tlb ic,
    clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
      (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
    R_scalar_board_reservation_boundary sys h s ->
    hart_wait h = false ->
    select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) = None ->
    ~ scalar_base_integer_encoding raw ->
    ~ scalar_base_fence_encoding raw ->
    ~ (raw = wfi_base_word /\ (hart_priv h = PrivM \/ hart_priv h = PrivS)) ->
    ~ scalar_base_aligned_ram_encoding sys h s tlb raw ->
    ~ scalar_base_return_flush_lrsc_encoding h s raw ->
    scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
      (ST.F_Base raw) tlb ->
    exists sys' h' s',
      scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
      R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s') ->
  scalar_board_base_fetch_coverage initial_ram disk sectors.
Proof.
  intro Hremaining.
  apply scalar_base_fetch_coverage_after_integer_fence_wfi_ram.
  intros step_no sys h s txns raw tlb ic Hreach Hprofile Hwait Hnone Hinteger Hfence Hwfi Hram Hfetch.
  destruct (classic (scalar_base_return_flush_lrsc_encoding h s raw)) as [Hcovered|Hother].
  - destruct Hcovered as [sret Hraw Hallowed | Hraw Hallowed | Hop Hencoding].
    + exact (scalar_sail_board_dispatch_reachable_return initial_ram disk sectors
        sys h s step_no txns raw tlb ic sret Hreach Hprofile Hwait Hnone Hraw Hallowed Hfetch).
    + exact (scalar_sail_board_dispatch_sfence_all sys h s step_no txns raw tlb ic
        Hprofile Hwait Hnone Hraw Hallowed Hfetch).
    + exact (scalar_sail_board_dispatch_reachable_misaligned_lrsc initial_ram disk sectors
        sys h s step_no txns raw tlb ic Hreach Hprofile Hwait Hnone Hop Hencoding Hfetch).
  - exact (Hremaining step_no sys h s txns raw tlb ic Hreach Hprofile Hwait Hnone
      Hinteger Hfence Hwfi Hram Hother Hfetch).
Qed.
