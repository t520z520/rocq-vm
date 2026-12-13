(** * mcycle and minstret CSRRS/CSRRC encodings and served fetch at exact board retirement *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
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
  ScalarAccessMachineCounterRead ScalarAccessMachineCounterModifyBody ScalarAccessCauseModify.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_machine_counter_modify_word instret operand rd immediate clear :=
  encode_csr_raw (scalar_machine_counter_addr instret) operand rd immediate (scalar_cause_modify_op clear).

Definition scalar_machine_counter_modify_sail_insn instret operand rd immediate clear :=
  sail_csr_decoded (scalar_machine_counter_addr instret) operand rd immediate (scalar_cause_modify_op clear).

Theorem scalar_machine_counter_modify_decode_iff word instret operand rd immediate clear :
  decode32 word = Some (scalar_machine_counter_modify_source_insn instret operand rd immediate clear) <->
  word = scalar_machine_counter_modify_word instret operand rd immediate clear.
Proof.
  set (addr := scalar_machine_counter_addr instret).
  set (op := scalar_cause_modify_op clear).
  assert (Hsource : scalar_machine_counter_modify_source_insn instret operand rd immediate clear =
    if immediate then I_CSRImm (vm_csrop op) rd operand addr else I_CSRReg (vm_csrop op) rd operand addr).
  { destruct immediate, clear; reflexivity. }
  rewrite Hsource.
  destruct immediate.
  - change (decode32 word = Some (I_CSRImm (vm_csrop op) rd operand addr) <->
      word = encode_csr_imm addr operand rd op).
    split; [apply scalar_decoded_csrimm_is_encoded | intros ->; apply vm_decode_csr_imm].
  - change (decode32 word = Some (I_CSRReg (vm_csrop op) rd operand addr) <->
      word = encode_csr_reg addr operand rd op).
    split; [apply scalar_decoded_csrreg_is_encoded | intros ->; apply vm_decode_csr_reg].
Qed.

Theorem sail_decode_machine_counter_modify_exact instret operand rd immediate clear :
  Sail.ext_decode (scalar_machine_counter_modify_word instret operand rd immediate clear) =
    ST.returnM (scalar_machine_counter_modify_sail_insn instret operand rd immediate clear).
Proof. apply scalar_sail_decode_csr_symbolic. Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_machine_counter_modify_input i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info instret operand rd immediate clear,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      decode32 (ST.instr_info_instbits info) =
        Some (scalar_machine_counter_modify_source_insn instret operand rd immediate clear).

Theorem scalar_exact_board_observed_machine_counter_modify_fetch `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_machine_counter_modify_input i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists instret operand rd immediate clear fetch_txns tlb ic fetched t_fetch,
    let raw := scalar_machine_counter_modify_word instret operand rd immediate clear in
    let insn := scalar_machine_counter_modify_source_insn instret operand rd immediate clear in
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
      (scalar_machine_counter_modify_sail_insn instret operand rd immediate clear) fetched [].
Proof.
  intros sampled Hinvariant (Hexit & Htick & Hmachine & Hadmit) Hactual.
  destruct (Hadmit waiting final final_mem trace Hactual)
    as (info & instret & operand & rd & immediate & clear & Htyped & Hcompressed & Hsource_decode).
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
  set (raw := scalar_machine_counter_modify_word instret operand rd immediate clear).
  assert (Hbits : ST.instr_info_instbits info = raw)
    by (apply (proj1 (scalar_machine_counter_modify_decode_iff _ _ _ _ _ _)); exact Hsource_decode).
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info raw
    Hinvariant Hactual Hretired ltac:(now rewrite Hactive) Hcompressed Hbits)
    as (Hwait & txns & tlb & ic & fetched & t_fetch & Hmatch & Hsafe).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i) waiting
    final final_mem trace Hboundary Hwait Hactual Hretired) as Hnone.
  assert (Hdecode : decode32 raw = Some (scalar_machine_counter_modify_source_insn instret operand rd immediate clear))
    by (apply (proj2 (scalar_machine_counter_modify_decode_iff _ _ _ _ _ _)); reflexivity).
  rewrite Hdecode in Hmatch.
  exists instret, operand, rd, immediate, clear, txns, tlb, ic, fetched, t_fetch.
  split; [exact Hmachine_source|].
  split; [exact Hwait|].
  split; [exact Hnone|].
  split; [now rewrite Hexit|].
  split; [exact Hmatch|].
  split; [exact Hsafe|].
  rewrite sail_decode_machine_counter_modify_exact. constructor.
Qed.
