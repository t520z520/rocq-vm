(** Generated-observation adapter for the three exact-board special control
    cases: asynchronous IRQ, WFI entry, and WFI idle.  This is deliberately a
    thin sum over the existing typed matchers; each constructor carries only
    its case-specific generated admission evidence. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart CSR FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import IrqEquivPriorityDispatch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardPendingInterruptGeneratedMatcher.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardWfiEntryGeneratedMatcher.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaWfiIdleReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardWfiIdleTypedMatcher.

Open Scope Z_scope.

Local Definition special_board := sail_rva20s64_board_config 0x80000000.
Local Definition special_handle := sail_scalar_physical_effects special_board.
Local Definition special_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section GeneratedSpecialControl.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

(** Admission packages for each generated configuration.  The IRQ vector,
    EPC, and status synchronization checks remain explicit in that branch;
    WFI-entry admits only its active/no-interrupt generated fetch; idle carries
    the PMM condition required by the general idle matcher. *)
Inductive scalar_exact_board_generated_special_admissible
    (i : macro_input) (sys : SysState) (h : HartState)
    (s : ST.regstate) : Prop :=
| GeneratedSpecialPendingInterrupt :
    scalar_exact_board_pending_interrupt_generated_admissible
      i s (special_memory sys) ->
    (forall irq,
      let target := sail_target_of_source_irq (hart_csr h) (hart_priv h) irq in
      (target = ST.Machine ->
        (bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
         bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) /\
        bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
        bv_bit (csr_mstatus (hart_csr h)) 38 = false) /\
      (target = ST.Supervisor ->
        bv_extract 0 2 (csr_stvec (hart_csr h)) = Z_to_bv 2 0 \/
        bv_extract 0 2 (csr_stvec (hart_csr h)) = Z_to_bv 2 1)) ->
    legalize_epc (hart_pc h) = hart_pc h ->
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
    scalar_exact_board_generated_special_admissible i sys h s
| GeneratedSpecialWfiEntry :
    scalar_exact_board_wfi_entry_generated_admissible
      i s (special_memory sys) ->
    scalar_exact_board_generated_special_admissible i sys h s
| GeneratedSpecialWfiIdle :
    scalar_pmm_disabled s PrivM ->
    scalar_exact_board_wfi_idle_admissible i s (special_memory sys) ->
    scalar_exact_board_generated_special_admissible i sys h s.

(** A single actual generated macro run is reflected into the common typed
    exact-board RAM round.  Each branch delegates to its focused matcher, so
    no generic macro replay imports are needed here. *)
Theorem scalar_exact_board_generated_special_typed_matcher
    i sys h s waiting s1 mem1 trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_generated_special_admissible i sys h s ->
  sail_macro_step special_handle (input_step_no i) (input_exit_wait i)
    (input_tick i) s (special_memory sys) waiting s1 mem1 trace ->
  exists sys1 h1 observation,
    mem1 = special_memory sys1 /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s
      waiting sys1 h1 s1 trace observation.
Proof.
  intros Hinv Hcase Hactual.
  destruct Hcase as
    [Hadmit Hvectors Hepc Hsd | Hadmit | Hpmm Hadmit].
  - destruct (scalar_exact_board_pending_interrupt_generated_typed_matcher
      initial_ram disk sectors i sys h s waiting s1 mem1 trace
      Hinv Hadmit Hvectors Hepc Hsd Hactual)
      as (irq & intr & target & sys1 & h1 & observation & _ & _ & _ & Hmem & Hround).
    exists sys1, h1, observation. exact (conj Hmem Hround).
  - exact (scalar_exact_board_wfi_entry_typed_matcher_generated
      initial_ram disk sectors i sys h s waiting s1 mem1 trace
      Hinv Hadmit Hactual).
  - pose proof (scalar_exact_board_wfi_idle_typed_matcher
      initial_ram disk sectors) as Hmatcher.
    exact (Hmatcher i sys h s waiting s1 mem1 trace Hinv Hpmm Hadmit Hactual).
Qed.

Definition scalar_exact_board_generated_special_schedule_admission
    (i : macro_input) (s : ST.regstate) (mem : SailPhysicalMemory) : Prop :=
  forall sys h,
    mem = special_memory sys ->
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    scalar_pmm_disabled s PrivM ->
    scalar_exact_board_generated_special_admissible i sys h s.

Theorem scalar_exact_board_generated_special_schedule_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_generated_special_schedule_admission.
Proof.
  intros i sys h s waiting s1 mem1 trace Hinv Hpmm Hadmit Hrun.
  exact (scalar_exact_board_generated_special_typed_matcher i sys h s
    waiting s1 mem1 trace Hinv (Hadmit sys h eq_refl Hinv Hpmm) Hrun).
Qed.

End GeneratedSpecialControl.
