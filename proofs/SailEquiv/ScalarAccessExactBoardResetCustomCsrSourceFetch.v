(** Exact cold-reset source fetch and source CSR-denial step for the custom
    M-mode CSR word.  This isolates actual source fetch from the Sail macro
    replay/certification stack. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode FloatOps Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare
  ScalarAccessExactBoardResetAlignedFetch SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessBoardExactPma ClockBridge
  IrqEquivUpdateFull BareFetch.
Import ListNotations.
Open Scope Z_scope.

Definition scalar_reset_custom_csr_raw : word32 := Z_to_bv 32 0x7ff02073.
Definition scalar_reset_custom_csr_addr : csr_addr := Z_to_bv 12 0x7ff.
Definition scalar_reset_custom_csr_insn : Instr :=
  I_CSRReg CsrRS (Z_to_bv 5 0) (Z_to_bv 5 0) scalar_reset_custom_csr_addr.

Theorem scalar_exact_board_reset_custom_csr_source_fetch_step `{FloatOps}
    ram disk sectors
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) = scalar_reset_custom_csr_raw) :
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
      (FetchOk 4 scalar_reset_custom_csr_raw (Some scalar_reset_custom_csr_insn)
        (hart_tlb h) filled) /\
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (sampled, mem) (ST.F_Base scalar_reset_custom_csr_raw) (sampled, mem) tf /\
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event))
      (board_to_platform_cfg board 0) irqs mtime h
      (HTrap false (exception_code ExcIllegalInstr) (zext64 scalar_reset_custom_csr_raw),
       HBus txns)
      (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled)
        false (exception_code ExcIllegalInstr) (zext64 scalar_reset_custom_csr_raw)).
Proof.
  intros board sys h s mem sampled txns irqs mtime.
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None).
  { exact (scalar_board_reset_pending_interrupt_none 0x80000000 ram disk sectors). }
  assert (Hdecode : decode32 scalar_reset_custom_csr_raw = Some scalar_reset_custom_csr_insn).
  { unfold scalar_reset_custom_csr_raw, scalar_reset_custom_csr_insn,
      scalar_reset_custom_csr_addr. vm_compute. do 2 f_equal; apply bv_eq; reflexivity. }
  assert (Hword_bits : bv_extract 0 2
    (ram_word32 ram (hart_pc scalar_board_reset_hart)) = Z_to_bv 2 3).
  { rewrite Hword. apply bv_eq. reflexivity. }
  destruct (scalar_exact_board_reset_fencei_lean_fetch ram disk sectors Hword_bits)
    as (filled & tf & Hsource & _Hbus & _Hcoherent & Hsail & _Hrel & _Hcache).
  cbv zeta in Hsource, Hsail.
  rewrite Hword, Hdecode in Hsource.
  rewrite Hword in Hsail.
  exists filled, tf.
  split; [exact Hsource|].
  split; [exact Hsail|].
  eapply StepUsing_CSRFault with
        (op := CsrRS) (ins := scalar_reset_custom_csr_insn)
        (rd := Z_to_bv 5 0) (csr := scalar_reset_custom_csr_addr)
        (src_v := read_xreg scalar_board_reset_hart (Z_to_bv 5 0))
        (do_write := false).
  - exact (proj1 scalar_board_reset_hart_quiescent).
  - exact Hnone.
  - exact Hsource.
  - left. exists (Z_to_bv 5 0). repeat split; reflexivity.
  - left. split; [reflexivity|]. destruct (hart_priv scalar_board_reset_hart); reflexivity.
Qed.
