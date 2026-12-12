(** * Actual FENCE.I with arbitrary fields at exact board reset *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIGeneratedDecode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetFenceIPaired.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIEncoding.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIFieldsDecode.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIDecodeCompleteFocused.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus SailScalarPhysicalBus PCBridge.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import BareFetch BoardMmioTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
Import ListNotations.
Open Scope Z_scope.

Local Lemma fencei_extract_low_two n (v : word32) :
  (2 <= n)%N -> bv_extract 0 2 (bv_extract 0 n v) = bv_extract 0 2 v.
Proof.
  intro Hwidth.
  apply bv_eq. rewrite !bv_extract_unsigned.
  unfold bv_wrap, bv_modulus. apply Z.bits_inj. intro k.
  destruct (Z_lt_ge_dec k 0); [now rewrite !Z.testbit_neg_r|].
  destruct (Z_lt_ge_dec k (Z.of_N 2));
    [|rewrite !Z.mod_pow2_bits_high by lia; reflexivity].
  rewrite !Z.mod_pow2_bits_low by lia.
  rewrite !Z.shiftr_spec by lia.
  rewrite Z.mod_pow2_bits_low by lia.
  rewrite Z.shiftr_spec by lia.
  f_equal. lia.
Qed.

Local Lemma fencei_raw_low_bits raw :
  decode32 raw = Some I_FenceI ->
  bv_extract 0 2 raw = Z_to_bv 2 3.
Proof.
  intro Hdecode.
  pose proof (proj1 (scalar_fencei_source_decode_iff_fields_focused raw) Hdecode) as Hfields.
  rewrite Hfields.
  set (imm := bv_extract 20 12 raw).
  set (rs1 := bv_extract 15 5 raw).
  set (rd := bv_extract 7 5 raw).
  destruct (scalar_fencei_fields_projections imm rs1 rd) as [Hop _].
  rewrite <- (fencei_extract_low_two 7 _ ltac:(lia)), Hop.
  apply bv_eq. vm_compute. reflexivity.
Qed.

Theorem scalar_exact_board_reset_fencei_raw_exact_pair `{FloatOps} ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let raw := ram_word32 ram (hart_pc h) in
  decode32 raw = Some I_FenceI ->
  exists sys' h' final trace fetch_txns,
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false final mem trace /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HRetired fetch_txns) h' ram /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) 0 false
      s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board 0 sys h s sys' h' final /\
    R_scalar_exact_board_boundary 0x80000000 sys' h' final /\
    scalar_board_controls_preserved s final /\
    board_mmio_trace board fetch_txns = [] /\
    hart_icache h' = ∅ /\ hart_pc h' = bv_add_Z (hart_pc h) 4 /\
    sail_pc final = bv_add_Z (hart_pc h) 4 /\
    (forall w f fm tr,
      sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
        s mem w f fm tr ->
      w = false /\ f = final /\ fm = mem /\ tr = trace /\
      sail_macro_observes_hart_outcome (sail_scalar_physical_effects board) 0 false
        s mem w tr HRetired).
Proof.
  intros board cfg sys h s mem raw Hdecode.
  set (imm := bv_extract 20 12 raw).
  set (rs := bv_extract 15 5 raw).
  set (rd := bv_extract 7 5 raw).
  pose proof (proj1 (scalar_fencei_source_decode_iff_fields_focused raw) Hdecode) as Hraw.
  change (raw = scalar_fencei_fields_word imm rs rd) in Hraw.
  assert (Hsail_decode : Sail.ext_decode raw =
      ST.returnM (scalar_fencei_fields_instruction imm rs rd)).
  { rewrite Hraw. apply scalar_fencei_generated_fields_decode. }
  refine (scalar_exact_board_reset_fencei_round_from_decode
    ram disk sectors _ Hdecode (fencei_raw_low_bits raw Hdecode) Hsail_decode _).
  intros b state memory.
  exists [SI.IEvent (SI.Barrier ST.Barrier_RISCV_i) tt].
  change (Sail.execute (scalar_fencei_fields_instruction imm rs rd)) with
    (Sail.execute_FENCEI imm (ST.Regidx rs) (ST.Regidx rd)).
  unfold Sail.execute_FENCEI, ST.Defs.sail_barrier.
  econstructor; [reflexivity | constructor].
Qed.
