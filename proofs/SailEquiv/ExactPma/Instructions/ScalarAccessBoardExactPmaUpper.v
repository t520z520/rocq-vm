(** * Exact-PMA replay of raw LUI and AUIPC instructions *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv IrqEquivTimerProfile
  IrqEquivUpdateFull MacroSchedule ICacheBoundary PCBridge XRegBridge ExecEquiv_Upper
  DecodeEquiv_Upper UpperBranchComposition ScalarAccessActiveRvc
  ScalarAccessBoardDispatchUpper ScalarAccessBoardExactPmaBaseWriteReplay
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_upper_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw op fetched trace,
    bv_extract 0 7 raw = uop_opcode op /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_upper_round i sys h s :
  related sys h s ->
  scalar_exact_board_upper_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hdispatch & raw & op & fetched & tf & Hop & Hactual).
  assert (Hwait : hart_wait h = false)
    by exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  set (imm := bv_extract 12 20 raw).
  set (rd := bv_extract 7 5 raw).
  pose proof (scalar_upper_raw_encoding raw op Hop) as Hraw.
  change (encode_upper op imm rd = raw) in Hraw.
  pose proof (vm_decode_upper op imm rd) as Hdecode.
  rewrite Hraw in Hdecode.
  set (sail_insn := ST.UTYPE (imm, ST.Regidx rd, op)).
  assert (Hsail : forall ps,
    ST.register_lookup sail_r_misa ps = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      ps sail_insn ps trace).
  { intros ps _. rewrite <- Hraw, sail_decode_upper. exists []. constructor. }
  eapply (scalar_exact_board_base_write_round initial_ram disk sectors i sys h s raw fetched tf
    (vm_upper op rd (upper_imm imm)) sail_insn rd (upper_result h imm op)
    (conj Hreach (conj Hcoherent Hboundary)) Hwait Hnone Hactual Hdecode Hsail).
  - intros body tlb ic Hr. exact (execute_upper_exact reject_effects
      (set_icache (set_tlb h tlb) ic) body imm rd op (R_hart_pc _ _ Hr) (R_hart_xregs _ _ Hr)).
  - intros txns tlb ic Hf. destruct op.
    + exact (@StepUsing_UpperImm _ translate_addr_direct (HartOutcome * HartEvent)%type
        (fun outcome event => (outcome, event)) (board_to_platform_cfg board 0)
        (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h txns 4 raw tlb ic rd
        (upper_imm imm) false Hwait Hnone Hf).
    + exact (@StepUsing_UpperImm _ translate_addr_direct (HartOutcome * HartEvent)%type
        (fun outcome event => (outcome, event)) (board_to_platform_cfg board 0)
        (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h txns 4 raw tlb ic rd
        (upper_imm imm) true Hwait Hnone Hf).
Qed.

End Replay.
