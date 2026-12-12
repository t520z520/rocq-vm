(** Source-side C.ADDI retirement step at exact-board reset. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 IntArith.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardInitialBare ScalarAccessExactBoardResetCompressedFetch
  RamChunks BareFetch RvcDecode RvcAddiComposition.

Import ListNotations.
Open Scope Z_scope.


Theorem scalar_exact_board_reset_c_addi_source_step `{FloatOps}
    ram disk sectors half imm rd
    (Hhalf : ram_half ram (hart_pc scalar_board_reset_hart) = half)
    (Hfields : rvc_ci_fields half imm rd) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
    fetch_instr_direct (board_to_platform_cfg board 0) h
      [ram_read_txn ram RFetch (hart_pc h, W2)]
      (FetchOk 2 (BitOps.zext32 half)
        (Some (I_OpImm AluADD rd rd (sext64 imm)))
        (hart_tlb h) (icache_insert_half (hart_icache h) (hart_pc h)
          half)) /\
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h
      (HRetired, HBus [ram_read_txn ram RFetch (hart_pc h, W2)])
      (retire_to
        (write_xreg (set_icache (set_tlb h (hart_tlb h))
          (icache_insert_half (hart_icache h) (hart_pc h) half))
          rd
          (eval_alu64 AluADD (read_xreg h rd) (sext64 imm)))
        (bv_add_Z (hart_pc h) 2)).
Proof.
  intros board sys h.
  pose proof (rvc_fields_compressed half imm rd Hfields) as Hcompressed.
  destruct (scalar_exact_board_reset_compressed_fetch ram disk sectors
    half Hhalf Hcompressed) as (Hfetch & _Hbus & _Hrun).
  rewrite (vm_decode_c_ci _ _ _ Hfields) in Hfetch.
  split; [exact Hfetch|].
  assert (Hwait : hart_wait h = false).
  { exact (proj1 scalar_board_reset_hart_quiescent). }
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None).
  { exact (scalar_board_reset_pending_interrupt_none
      0x80000000 ram disk sectors). }
  eapply StepUsing_IntALU; [exact Hwait|exact Hnone|exact Hfetch|].
  left. exists AluADD, rd, (sext64 imm).
  split; [reflexivity|reflexivity].
Qed.
