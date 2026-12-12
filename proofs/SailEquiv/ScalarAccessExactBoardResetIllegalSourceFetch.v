(** * Cold-reset source illegal decode paired with the actual Sail fetch. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode FloatOps Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessExactBoardResetAlignedFetch
  SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull BareFetch.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_illegal_source_fetch_step `{FloatOps}
    ram disk sectors raw
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) = raw)
    (Hraw_bits : bv_extract 0 2 raw = Z_to_bv 2 3)
    (Hdecode : decode32 raw = None) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let txns := fetch32_txns ram (hart_pc h) in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  exists filled tf,
    fetch_instr_direct (board_to_platform_cfg board 0) h txns
      (FetchOk 4 raw None (hart_tlb h) filled) /\
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (sampled, mem) (ST.F_Base raw) (sampled, mem) tf /\
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event))
      (board_to_platform_cfg board 0) irqs mtime h
      (HTrap false (exception_code ExcIllegalInstr) (zext64 raw),
       HBus txns)
      (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled)
        false (exception_code ExcIllegalInstr) (zext64 raw)).
Proof.
  intros board sys h s mem sampled txns irqs mtime.
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None).
  { exact (scalar_board_reset_pending_interrupt_none 0x80000000 ram disk sectors). }
  assert (Hword_bits : bv_extract 0 2
      (ram_word32 ram (hart_pc scalar_board_reset_hart)) = Z_to_bv 2 3).
  { rewrite Hword. exact Hraw_bits. }
  destruct (scalar_exact_board_reset_fencei_lean_fetch ram disk sectors Hword_bits)
    as (filled & tf & Hsource & _Hbus & _Hcoherent & Hsail & _Hrelated & _Hcache).
  cbv zeta in Hsource, Hsail.
  rewrite Hword, Hdecode in Hsource.
  rewrite Hword in Hsail.
  exists filled, tf.
  split; [exact Hsource|].
  split; [exact Hsail|].
  eapply StepUsing_IllegalInstr.
  - exact (proj1 scalar_board_reset_hart_quiescent).
  - exact Hnone.
  - exact Hsource.
Qed.

Corollary scalar_exact_board_reset_reserved_6b_source_fetch_step `{FloatOps}
    ram disk sectors
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) = Z_to_bv 32 0x6b) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let raw := Z_to_bv 32 0x6b in
  let txns := fetch32_txns ram (hart_pc h) in
  exists filled tf,
    fetch_instr_direct (board_to_platform_cfg board 0) h txns
      (FetchOk 4 raw None (hart_tlb h) filled) /\
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (sampled, mem) (ST.F_Base raw) (sampled, mem) tf /\
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h
      (HTrap false (exception_code ExcIllegalInstr) (zext64 raw), HBus txns)
      (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled)
        false (exception_code ExcIllegalInstr) (zext64 raw)).
Proof.
  apply (scalar_exact_board_reset_illegal_source_fetch_step ram disk sectors _ Hword).
  - apply bv_eq. reflexivity.
  - reflexivity.
Qed.
