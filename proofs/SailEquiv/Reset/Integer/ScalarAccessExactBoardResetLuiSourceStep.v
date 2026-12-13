(** Focused cold-reset LUI decode, fetch, and source step.
    This intentionally stops at the RocqVM instruction step; it does not
    duplicate the reset Sail macro proof from the AUIPC development. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare
  ScalarAccessExactBoardResetAlignedFetch SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessBoardExactPma ClockBridge IrqEquivUpdateFull
  BareFetch Bitfield DecodeEquiv_Upper ExecEquiv_Upper.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_lui_source_fetch_step `{FloatOps}
    ram disk sectors (imm : bv 20) (rd : reg_id)
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) =
      encode_upper ST.LUI imm rd) :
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
  exists fetched tf,
    fetch_instr_direct (board_to_platform_cfg board 0) h txns
      (FetchOk 4 (encode_upper ST.LUI imm rd)
        (Some (I_LUI rd (upper_imm imm))) (hart_tlb h) fetched) /\
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (sampled, mem) (ST.F_Base (encode_upper ST.LUI imm rd))
      (sampled, mem) tf /\
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event))
      (board_to_platform_cfg board 0) irqs mtime h
      (HRetired, HBus txns)
      (retire_to (write_xreg (set_icache (set_tlb h (hart_tlb h)) fetched)
        rd (upper_imm imm))
        (bv_add_Z (hart_pc h) 4)).
Proof.
  intros board sys h s mem sampled txns irqs mtime.
  assert (Hword_bits : bv_extract 0 2
      (ram_word32 ram (hart_pc scalar_board_reset_hart)) = Z_to_bv 2 3).
  { rewrite Hword. unfold encode_upper.
    rewrite (Bitfield.extract_concat_low 20%N 12%N) by lia.
    rewrite (Bitfield.extract_concat_low 5%N 7%N) by lia.
    apply bv_eq. vm_compute. reflexivity. }
  destruct (scalar_exact_board_reset_fencei_lean_fetch ram disk sectors Hword_bits)
    as (fetched & tf & Hsource & _Hbus & _Hcoherent & Hsail & _Hrelation & _Hcache).
  cbv zeta in Hsource, Hsail.
  assert (Hdecode : decode32 (encode_upper ST.LUI imm rd) =
      Some (I_LUI rd (upper_imm imm))).
  { exact (vm_decode_upper ST.LUI imm rd). }
  rewrite Hword, Hdecode in Hsource.
  rewrite Hword in Hsail.
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None).
  { exact (scalar_board_reset_pending_interrupt_none 0x80000000 ram disk sectors). }
  exists fetched, tf.
  split; [exact Hsource|].
  split; [exact Hsail|].
  eapply (@StepUsing_UpperImm _ translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) (board_to_platform_cfg board 0)
    irqs mtime h txns 4 (encode_upper ST.LUI imm rd) (hart_tlb h) fetched rd
    (upper_imm imm) false).
  - exact (proj1 scalar_board_reset_hart_quiescent).
  - exact Hnone.
  - exact Hsource.
Qed.
