(** * Relate CLINT timer half writes to the next machine-timer input *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro
  ClintEquiv_TimerW4Store ScalarAccessBoardExactPmaClintWordStore.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.

Theorem scalar_exact_board_clint_timer_word_store_next_mtip sys h compare high (data : word32) :
  let written := scalar_source_write_clint_timer_word compare high sys data in
  let next := scalar_source_board_tick (scalar_source_board h written (sys_ram sys)) in
  let timer := clint_mtime (sys_clint sys) in
  let compare_value := clint_get_mtimecmp (sys_clint sys) 0 in
  let now := bv_add_Z (if compare then timer else sail_clint_timer_word_store_value high timer data) 1 in
  let limit := if compare then sail_clint_timer_word_store_value high compare_value data else compare_value in
  irq_mtip (derive_irqs board next 0) = bool_decide (bv_unsigned limit <= bv_unsigned now).
Proof.
  cbv zeta.
  destruct compare; [|reflexivity].
  change (bool_decide (bv_unsigned
    (default (Z_to_bv 64 (-1))
      (<[0%nat := sail_clint_timer_word_store_value high (clint_get_mtimecmp (sys_clint sys) 0) data]>
       (clint_mtimecmp_map (sys_clint sys)) !! 0%nat)) <=
    bv_unsigned (bv_add_Z (clint_mtime (sys_clint sys)) 1)) =
    bool_decide (bv_unsigned (sail_clint_timer_word_store_value high (clint_get_mtimecmp (sys_clint sys) 0) data) <=
      bv_unsigned (bv_add_Z (clint_mtime (sys_clint sys)) 1))).
  now rewrite lookup_insert_eq.
Qed.
