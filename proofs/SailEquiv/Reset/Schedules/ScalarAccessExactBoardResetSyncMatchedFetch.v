(** Focused matched-fetch adapter for cold reset ECALL/EBREAK. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  ScalarAccessBoardInitialBare ScalarAccessBoardFetchReplay ScalarAccessBoardExactPma
  SailPhysicalBus ClockBridge IrqEquivUpdateFull BareFetch
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessExactBoardResetAlignedFetch
  EcallEbreakEquiv_ActiveMacro.
Import ListNotations.
Open Scope Z_scope.

Local Definition reset_sync_rocqvm (k : MachineSyncInstruction) : Instr :=
  match k with MachineEcall => I_ECall | MachineEbreak => I_EBreak end.

Theorem scalar_exact_board_reset_sync_fetch_match `{FloatOps}
    ram disk sectors (k : MachineSyncInstruction)
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) = sync_instruction_word k) :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let tlb := hart_tlb h in
  let txns := fetch32_txns ram (hart_pc h) in
  exists filled tf,
    scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
      (FetchOk 4 (sync_instruction_word k) (Some (reset_sync_rocqvm k)) tlb filled)
      (ST.F_Base (sync_instruction_word k)) tlb sampled tf.
Proof.
  intros sys h s sampled tlb txns.
  assert (Hnoncompressed : bv_extract 0 2
      (ram_word32 ram (hart_pc scalar_board_reset_hart)) = Z_to_bv 2 3).
  { rewrite Hword. destruct k; apply bv_eq; vm_compute; reflexivity. }
  destruct (scalar_exact_board_reset_fencei_lean_fetch ram disk sectors Hnoncompressed)
    as (filled & tf & Hsource & Hbus & _Hicache & Hfetch & Hhart & Hcache).
  assert (Hdecode : decode32 (sync_instruction_word k) = Some (reset_sync_rocqvm k)).
  { destruct k; vm_compute; reflexivity. }
  cbv zeta in Hsource, Hfetch.
  rewrite Hword, Hdecode in Hsource.
  rewrite Hword in Hfetch.
  exists filled, tf.
  unfold scalar_exact_board_fetch_match.
  split; [exact Hsource|].
  split; [exact Hbus|].
  split; [rewrite <- Hdecode; apply ScalarBoardFetchBase|].
  split; [exact Hfetch|].
  split; [exact Hhart|].
  split; [exact Hcache|].
  intros r Hneq. reflexivity.
Qed.
