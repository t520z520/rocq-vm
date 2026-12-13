(** * Labelled admission for an actual exact-board WFI wake round *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule SailMacroOutcome SeqMacroOutcome ScheduledOutcomeUniqueness DirectRelaxedBoard
  ClockBridge IrqEquivTimerProfile ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaLabelledMemoryCsrReplay ScalarAccessBoardExactPmaLabelledMmioTraceReplay
  ScalarAccessBoardExactPmaBeforeInstructionReplay ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessWfiWakeSlot16Trace
  ScalarAccessExactBoardPmpCsrWithUnimplementedReplay.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_exact_board_wfi_wake_round_phases i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  exists info s_irq ti tw,
    let sampled := sample_retirement_state s_irq in
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true /\
    ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_WAITING (ST.WAIT_WFI, info) /\
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None /\
    sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti /\
    sail_run handle (Sail.shouldWakeForInterrupt tt) (sampled, mem) true (sampled, mem) tw.

Section WaitAndPmpReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Ltac select_labelled_input expected :=
  lazymatch goal with
  | |- ?branch \/ _ =>
    first [lazymatch branch with context[expected] => left end
          | right; select_labelled_input expected]
  end.

Theorem scalar_exact_board_wfi_wake_phases_supply_certificate i s mem :
  scalar_exact_board_wfi_wake_round_phases i s mem ->
  scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors i s mem /\
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  intros (Hexit & Htick & info & s_irq & ti & tw & HS & Hwaiting & Htrigger & Hupdate & Hwake).
  split.
  - unfold scalar_exact_board_labelled_memory_csr_mmio_input.
    select_labelled_input scalar_exact_board_labelled_memory_csr_input.
    unfold scalar_exact_board_labelled_memory_csr_input. left. left.
    split; [exact Hexit|]. split.
    { unfold macro_ticks_once. now rewrite Htick. }
    intros sys h waiting final final_mem trace execution step_info Hmemory Hboundary Hrun [Hinitial _].
    change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hinitial.
    rewrite Hwaiting in Hinitial. discriminate.
  - exact (sail_scalar_certify_wfi_wake_round_slot16_from_phases 0x80000000 i s mem s_irq
      info ti tw Hexit Htick HS Hwaiting Htrigger Hupdate Hwake).
Qed.

End WaitAndPmpReplay.
