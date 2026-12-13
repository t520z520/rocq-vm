(** * Reduce compressed dispatch after covering ALU writeback and C.NOP *)
From Stdlib Require Import List ZArith Classical_Prop Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge LrScEquiv WfiBoundary
  ScalarAccessBoardInitialBare ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile
  ScalarAccessBoardFetchReplay ScalarAccessBoardDispatchCoverage ScalarAccessBoardDispatchRvcAluCoverage
  ScalarAccessBoardCNop ScalarAccessBoardDispatchCNop.

Open Scope Z_scope.

Definition scalar_compressed_covered_encoding half : Prop :=
  scalar_rvc_alu_field_coverage half \/ half = scalar_board_c_nop_half.

Theorem scalar_compressed_fetch_coverage_after_alu_and_nop `{FloatOps}
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let reset := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  (forall step_no sys h s txns half tlb ic,
    clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
      reset sys ->
    R_scalar_board_reservation_boundary sys h s ->
    hart_wait h = false ->
    select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) = None ->
    ~ scalar_compressed_covered_encoding half ->
    scalar_board_fetch_replay sys h txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
      (ST.F_RVC half) tlb ->
    exists sys' h' s',
      scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
      R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s') ->
  scalar_board_compressed_fetch_coverage initial_ram disk sectors.
Proof.
  intros board reset Hremaining step_no sys h s txns half tlb ic Hreach Hprofile Hwait Hnone Hfetch.
  destruct (classic (scalar_compressed_covered_encoding half)) as [[Hencoding|Hnop]|Hother].
  - exact (scalar_board_compressed_alu_fetch_coverage_from_certificate_dispatch
      step_no sys h s txns half tlb ic Hprofile Hwait Hnone Hencoding Hfetch).
  - exact (scalar_sail_board_dispatch_c_nop sys h s step_no txns half tlb ic
      Hprofile Hwait Hnone Hnop Hfetch).
  - exact (Hremaining step_no sys h s txns half tlb ic Hreach Hprofile Hwait Hnone Hother Hfetch).
Qed.
