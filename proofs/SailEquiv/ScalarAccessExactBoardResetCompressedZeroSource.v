(** * Source-only cold-reset witness for the compressed zero trap *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SeqMacro SeqMacroOutcome StoreBuffer
  ScalarAccessBoardInitialBare.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_reset_compressed_zero_half : word16 := Z_to_bv 16 0.
Definition scalar_reset_compressed_zero_word : word32 :=
  BitOps.zext32 scalar_reset_compressed_zero_half.

Lemma scalar_reset_compressed_zero_tval :
  zext64 scalar_reset_compressed_zero_word = Z_to_bv 64 0.
Proof. apply bv_eq. reflexivity. Qed.

Theorem scalar_exact_board_reset_compressed_zero_source_macro
    ram disk sectors txns tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  fetch_instr_direct cfg h txns
    (FetchOk 2 scalar_reset_compressed_zero_word None tlb ic) ->
  bus_txns_step bus txns ram ram ->
  hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
    (mkHartMacroObservation
      (HTrap false (exception_code ExcIllegalInstr) (Z_to_bv 64 0)) txns)
    (apply_trap (set_icache (set_tlb h tlb) ic) false
      (exception_code ExcIllegalInstr) (Z_to_bv 64 0)) ram.
Proof.
  intros board sys h cfg irqs mtime bus Hfetch Hbus.
  assert (Hwait : hart_wait h = false).
  { exact (proj1 (scalar_board_reset_hart_quiescent)). }
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None).
  { exact (scalar_board_reset_pending_interrupt_none 0x80000000 ram disk sectors). }
  set (trapped := apply_trap (set_icache (set_tlb h tlb) ic) false
    (exception_code ExcIllegalInstr) (Z_to_bv 64 0)).
  assert (Hempty : hart_sbuf h = []).
  { exact (proj1 (proj2 scalar_board_reset_hart_quiescent)). }
  assert (Hdrain : bus_txns_step bus (map drain_txn (hart_sbuf trapped)) ram ram)
    by constructor.
  assert (Haction : hart_labeled_boundary_action translate_addr_direct cfg irqs mtime h
    (HTrap false (exception_code ExcIllegalInstr) (Z_to_bv 64 0)) (HBus txns) trapped).
  { unfold trapped. apply LabeledBoundaryBus.
    rewrite <- scalar_reset_compressed_zero_tval.
    eapply StepUsing_IllegalInstr; eassumption. }
  pose proof (LabeledMacro translate_addr_direct cfg irqs mtime bus h ram
    (HTrap false (exception_code ExcIllegalInstr) (Z_to_bv 64 0)) (HBus txns)
    trapped ram ram Hempty Haction Hbus Hdrain) as Hmacro.
  assert (Htrace : hart_event_txns (HBus txns) ++ map drain_txn (hart_sbuf trapped) = txns).
  { change (txns ++ [] = txns). apply app_nil_r. }
  rewrite Htrace in Hmacro. exact Hmacro.
Qed.
