(** * Exact-PMA replay of raw Zba register operations *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps IntArith.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv IrqEquivTimerProfile
  IrqEquivUpdateFull MacroSchedule XRegBridge
  BExtEquiv_Zba ScalarAccessZbaDecode ScalarAccessZbaDecodeUw ScalarAccessBoardZba
  ScalarAccessBoardDispatchZba ScalarAccessBoardExactPmaBaseWriteReplay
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

Definition scalar_exact_board_zba_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw op rd rs1 rs2 fetched trace,
    (bv_extract 0 7 raw = Z_to_bv 7 0x33 \/ bv_extract 0 7 raw = Z_to_bv 7 0x3b) /\
    decode32 raw = Some (I_Bitmanip op rd rs1 rs2) /\
    scalar_zba_register_op op /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_zba_round i sys h s :
  related sys h s ->
  scalar_exact_board_zba_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hdispatch & raw & op & rd & rs1 & rs2 & fetched & tf & Hop & Hdecode & Hkind & Hactual).
  assert (Hwait : hart_wait h = false)
    by exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_zba_raw_decode raw op rd rs1 rs2 Hop Hdecode Hkind)
    as (uw & shift & Hvalid & Hraw).
  set (sail_insn := if uw
    then ST.ZBA_RTYPEUW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, shift)
    else ST.ZBA_RTYPE (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, shift)).
  set (value := eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2)).
  destruct (zba_register_decoders_agree uw shift op rs1 rs2 rd Hvalid) as [_ Hsail].
  assert (Hsail_decode : forall ps,
    ST.register_lookup sail_r_misa ps = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      ps sail_insn ps trace).
  { intros ps _. rewrite Hraw, Hsail. exists []. constructor. }
  assert (Hexec_kind : R_scalar_zba_register rs1 rs2 rd op sail_insn).
  { destruct uw; [exact (@ScalarZbaRegisterUW rs1 rs2 rd shift op Hvalid)
                 |exact (@ScalarZbaRegister rs1 rs2 rd shift op Hvalid)]. }
  eapply (scalar_exact_board_base_write_round initial_ram disk sectors i sys h s raw fetched tf
    (I_Bitmanip op rd rs1 rs2) sail_insn rd value
    (conj Hreach (conj Hcoherent Hboundary)) Hwait Hnone Hactual Hdecode Hsail_decode).
  - intros body tlb ic Hr.
    exact (sail_scalar_execute_zba_register reject_effects h body
      rs1 rs2 rd op sail_insn Hexec_kind (R_hart_xregs _ _ Hr)).
  - intros txns tlb ic Hf.
    eapply StepUsing_IntALU; [exact Hwait | exact Hnone | exact Hf |].
    right. right. right. right. right. right. left.
    exists op, rs1, rs2. split; reflexivity.
Qed.

End Replay.
