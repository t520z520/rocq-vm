(** * Indexed PMP address CSRRS/CSRRC served fetch at exact board retirement *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv MacroSchedule
  BoundaryOutcomeAgreement SeqMacroOutcome CsrEquiv_DecodeMscratch CsrComposition IrqEquivUpdateFull
  ScalarAccessCsrDecodeComplete ScalarAccessCsrDecodeSymbolicComplete
  ScalarAccessCauseModify ScalarAccessCauseModifySource ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaRetiredNoInterrupt
  PmpEquivTor ScalarAccessPmpaddrIndexedWriteBody ScalarAccessPmpaddrIndexedModifyBody.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_machine_pmpaddr_indexed_modify_input index i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info operand rd immediate clear,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      (index = 15%nat -> bv_unsigned operand <> 0 ->
        Sail.pmpTORLocked (sail_pmpcfg s 16) = false) /\
      ST.instr_info_compressed info = false /\
      decode32 (ST.instr_info_instbits info) =
        Some (scalar_pmpaddr_indexed_modify_source_insn index operand rd immediate clear).

Theorem scalar_exact_board_observed_machine_pmpaddr_indexed_modify_fetch `{FloatOps}
    initial_ram disk sectors index i sys h s waiting final final_mem trace :
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_machine_pmpaddr_indexed_modify_input index i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists operand rd immediate clear fetch_txns tlb ic fetched t_fetch,
    let raw := scalar_pmpaddr_indexed_modify_word index operand rd immediate clear in
    let insn := scalar_pmpaddr_indexed_modify_source_insn index operand rd immediate clear in
    (index = 15%nat -> bv_unsigned operand <> 0 ->
      Sail.pmpTORLocked (sail_pmpcfg s 16) = false) /\
    hart_priv h = PrivM /\
    hart_wait h = false /\
    select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) = None /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired /\
    scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) fetch_txns
      (FetchOk 4 raw (Some insn) tlb ic) (ST.F_Base raw) tlb fetched t_fetch /\
    Forall scalar_ram_load_store_success fetch_txns /\
    sail_run (with_registers reject_effects) (Sail.ext_decode raw) fetched
      (scalar_pmpaddr_indexed_modify_sail_insn index operand rd immediate clear) fetched [].
Proof.
  intros sampled Hinvariant (Hexit & Htick & Hmachine & Hadmit) Hactual.
  destruct (Hadmit waiting final final_mem trace Hactual)
    as (info & operand & rd & immediate & clear & Htyped & Htail & Hcompressed & Hsource_decode).
  rewrite Hexit, Htick in Hactual. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  assert (Hretired : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome.
    change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
    rewrite Hactive.
    exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))).
    exact (conj Htyped eq_refl). }
  pose proof Hinvariant as (_ & _ & Hboundary).
  assert (Hmachine_source : hart_priv h = PrivM).
  { pose proof (R_hart_privilege _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hpriv.
    unfold R_privilege in Hpriv. rewrite Hmachine in Hpriv.
    destruct (hart_priv h); discriminate || reflexivity. }
  set (raw := scalar_pmpaddr_indexed_modify_word index operand rd immediate clear).
  assert (Hbits : ST.instr_info_instbits info = raw)
    by (apply (proj1 (scalar_pmpaddr_indexed_modify_decode_iff _ index _ _ _ _)); exact Hsource_decode).
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info raw
    Hinvariant Hactual Hretired ltac:(now rewrite Hactive) Hcompressed Hbits)
    as (Hwait & txns & tlb & ic & fetched & t_fetch & Hmatch & Hsafe).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i) waiting
    final final_mem trace Hboundary Hwait Hactual Hretired) as Hnone.
  assert (Hdecode : decode32 raw = Some (scalar_pmpaddr_indexed_modify_source_insn index operand rd immediate clear))
    by (apply (proj2 (scalar_pmpaddr_indexed_modify_decode_iff _ index _ _ _ _)); reflexivity).
  rewrite Hdecode in Hmatch.
  exists operand, rd, immediate, clear, txns, tlb, ic, fetched, t_fetch.
  split; [exact Htail|].
  split; [exact Hmachine_source|].
  split; [exact Hwait|].
  split; [exact Hnone|].
  split; [now rewrite Hexit|].
  split; [exact Hmatch|].
  split; [exact Hsafe|].
  rewrite sail_decode_pmpaddr_indexed_modify_exact. constructor.
Qed.
