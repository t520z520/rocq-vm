(** Cold-reset source fetch and synchronous ECALL/EBREAK source step.
    This is the source-side input for a later paired slot16 round. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode FloatOps Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare
  ScalarAccessExactBoardResetAlignedFetch SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessBoardExactPma ClockBridge
  IrqEquivUpdateFull BareFetch EcallEbreakEquiv_ActiveMacro.

Open Scope Z_scope.

Local Definition reset_sync_rocqvm (k : MachineSyncInstruction) : Instr :=
  match k with
  | MachineEcall => I_ECall
  | MachineEbreak => I_EBreak
  end.

Local Lemma reset_sync_decodes_rocqvm k :
  decode32 (sync_instruction_word k) = Some (reset_sync_rocqvm k).
Proof. destruct k; vm_compute; reflexivity. Qed.

Local Lemma reset_sync_zero_tval : MachineWord.zeros 64 = Z_to_bv 64 0.
Proof. apply bv_eq. reflexivity. Qed.

Theorem scalar_exact_board_reset_sync_source_fetch_step `{FloatOps}
    ram disk sectors (k : MachineSyncInstruction)
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) = sync_instruction_word k) :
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
      (FetchOk 4 (sync_instruction_word k) (Some (reset_sync_rocqvm k))
        (hart_tlb h) filled) /\
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (sampled, mem) (ST.F_Base (sync_instruction_word k)) (sampled, mem) tf /\
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event))
      (board_to_platform_cfg board 0) irqs mtime h
      (HTrap false (sync_instruction_cause k)
        (sync_instruction_tval k (hart_pc h)), HBus txns)
      (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled) false
        (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h))).
Proof.
  intros board sys h s mem sampled txns irqs mtime.
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None).
  { exact (scalar_board_reset_pending_interrupt_none 0x80000000 ram disk sectors). }
  assert (Hdecode : decode32 (sync_instruction_word k) = Some (reset_sync_rocqvm k))
    by apply reset_sync_decodes_rocqvm.
  assert (Hword_bits : bv_extract 0 2
      (ram_word32 ram (hart_pc scalar_board_reset_hart)) = Z_to_bv 2 3).
  { rewrite Hword. destruct k; apply bv_eq; vm_compute; reflexivity. }
  destruct (scalar_exact_board_reset_fencei_lean_fetch ram disk sectors Hword_bits)
    as (filled & tf & Hsource & _Hbus & _Hcoherent & Hsail & _Hrel & _Hcache).
  cbv zeta in Hsource, Hsail.
  rewrite Hword, Hdecode in Hsource.
  rewrite Hword in Hsail.
  exists filled, tf. split; [exact Hsource|]. split; [exact Hsail|].
  destruct k.
  -
    cbn [sync_instruction_tval sync_instruction_cause].
    rewrite reset_sync_zero_tval.
    change (hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) (board_to_platform_cfg board 0)
      irqs mtime h (HTrap false 11 (Z_to_bv 64 0), HBus txns)
      (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled) false 11 (Z_to_bv 64 0))).
    eapply (StepUsing_ECall translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) (board_to_platform_cfg board 0)
      irqs mtime h txns 4 (sync_instruction_word MachineEcall) (hart_tlb h) filled).
    + exact (proj1 scalar_board_reset_hart_quiescent).
    + exact Hnone.
    + exact Hsource.
  - change (hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) (board_to_platform_cfg board 0)
      irqs mtime h (HTrap false 3 (hart_pc h), HBus txns)
      (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled) false 3 (hart_pc h))).
    eapply (StepUsing_EBreak translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) (board_to_platform_cfg board 0)
      irqs mtime h txns 4 (sync_instruction_word MachineEbreak) (hart_tlb h) filled).
    + exact (proj1 scalar_board_reset_hart_quiescent).
    + exact Hnone.
    + exact Hsource.
Qed.
