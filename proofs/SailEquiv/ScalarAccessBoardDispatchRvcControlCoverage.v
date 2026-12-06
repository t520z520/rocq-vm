(** * Compressed instruction coverage with branches, jumps and C.EBREAK *)
From Stdlib Require Import ZArith Classical_Prop Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge LrScEquiv WfiBoundary
  ScalarAccessBoardInitialBare ScalarAccessBoardClockSchedule
  ScalarAccessBoardReservationProfile ScalarAccessBoardFetchReplay
  ScalarAccessBoardDispatchCoverage ScalarAccessBoardDispatchRvcResidual
  ScalarAccessBoardDispatchRvcControl ScalarAccessBoardDispatchRvcIndirectJump
  ScalarAccessBoardDispatchRvcEbreak EcallEbreakEquiv_RvcActiveMacro.

Open Scope Z_scope.

Definition scalar_compressed_direct_control_encoding (half : word16) : Prop :=
  bv_extract 0 2 half = Z_to_bv 2 1 /\
  (bv_extract 13 3 half = Z_to_bv 3 5 \/
   bv_extract 13 3 half = Z_to_bv 3 6 \/
   bv_extract 13 3 half = Z_to_bv 3 7).

Definition scalar_compressed_indirect_control_encoding (half : word16) : Prop :=
  bv_extract 0 7 half = Z_to_bv 7 2 /\
  bv_unsigned (bv_extract 7 5 half) <> 0 /\
  (bv_extract 12 4 half = Z_to_bv 4 8 \/ bv_extract 12 4 half = Z_to_bv 4 9).

Definition scalar_compressed_control_encoding half : Prop :=
  scalar_compressed_direct_control_encoding half \/ scalar_compressed_indirect_control_encoding half.

Definition scalar_compressed_covered_with_control half : Prop :=
  scalar_compressed_covered_encoding half \/
  scalar_compressed_control_encoding half \/ half = c_ebreak_half.

Theorem scalar_compressed_fetch_coverage_after_alu_nop_and_control `{FloatOps}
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
    ~ scalar_compressed_covered_with_control half ->
    scalar_board_fetch_replay sys h txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
      (ST.F_RVC half) tlb ->
    exists sys' h' s',
      scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
      R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s') ->
  scalar_board_compressed_fetch_coverage initial_ram disk sectors.
Proof.
  intros board reset Hremaining.
  apply scalar_compressed_fetch_coverage_after_alu_and_nop.
  intros step_no sys h s txns half tlb ic Hreach Hprofile Hwait Hnone Halu_nop Hfetch.
  destruct (classic (scalar_compressed_control_encoding half))
    as [[[Hq [Hj | [Hbeq | Hbne]]]|[Hlow [Hrs [Hjr | Hjalr]]]]|Hother].
  - exact (scalar_sail_board_dispatch_c_j sys h s step_no txns half tlb ic
      Hprofile Hwait Hnone Hq Hj Hfetch).
  - exact (scalar_sail_board_dispatch_c_beqz sys h s step_no txns half tlb ic
      Hprofile Hwait Hnone Hq Hbeq Hfetch).
  - exact (scalar_sail_board_dispatch_c_bnez sys h s step_no txns half tlb ic
      Hprofile Hwait Hnone Hq Hbne Hfetch).
  - exact (scalar_sail_board_dispatch_c_jr sys h s step_no txns half tlb ic
      Hprofile Hwait Hnone Hjr Hlow Hrs Hfetch).
  - exact (scalar_sail_board_dispatch_c_jalr sys h s step_no txns half tlb ic
      Hprofile Hwait Hnone Hjalr Hlow Hrs Hfetch).
  - destruct (classic (half = c_ebreak_half)) as [Hbreak | Hnot_break].
    + exact (scalar_sail_board_dispatch_reachable_c_ebreak initial_ram disk sectors
        sys h s step_no txns half tlb ic Hreach Hprofile Hwait Hnone Hbreak Hfetch).
    + apply (Hremaining step_no sys h s txns half tlb ic Hreach Hprofile Hwait Hnone).
      * intros [Hknown | [Hknown | Hknown]]; contradiction.
      * exact Hfetch.
Qed.
