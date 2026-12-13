(** * Admit CSRRW mscratch from its typed raw instruction *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule HartStateEquiv MachineRegisterEquiv
  CsrComposition CsrEquiv_PlainRw ScalarAccessMscratchWriteback ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBaseAluSchedule
  ScalarAccessBoardExactPmaObservedMscratchWrite.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Section ObservedMscratchWrite.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_observed_mscratch_write_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      let raw := ST.instr_info_instbits info in
      raw = encode_csr_reg plain_mscratch_addr (bv_extract 15 5 raw) (bv_extract 7 5 raw) ST.CSRRW.

Theorem scalar_exact_board_observed_mscratch_write_outcome_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_mscratch_write_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _
    (Hexit & Htick & Hmachine & Hadmit) Hrun.
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (R_hart_privilege _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hpriv.
  assert (Hmachine_source : hart_priv h = PrivM).
  { unfold R_privilege in Hpriv. rewrite Hmachine in Hpriv.
    destruct (hart_priv h); discriminate || reflexivity. }
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & Htyped & Hcompressed & Hbits).
  set (rs1 := bv_extract 15 5 (ST.instr_info_instbits info)) in *.
  set (rd := bv_extract 7 5 (ST.instr_info_instbits info)) in *.
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  destruct (scalar_exact_board_reachable_observed_mscratch_write_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    info rs1 rd Hinvariant Hfixed Hretired Htyped Hcompressed Hbits Hmachine_source)
    as (fetch_txns & tlb & ic & cs' & _ & Hlabel & _ & _ & Hclock & Hnext & _ & Hmemory & Hcontrols).
  set (h' := set_sbuf (retire_to
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) cs') rd (scalar_csrrw_mscratch_old h rd))
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', (mkHartMacroObservation HRetired fetch_txns).
  split; [exact Hmemory|].
  constructor; [exact Hlabel| |exact Hclock|exact Hnext|exact Hcontrols].
  now rewrite Hexit.
Qed.

End ObservedMscratchWrite.
