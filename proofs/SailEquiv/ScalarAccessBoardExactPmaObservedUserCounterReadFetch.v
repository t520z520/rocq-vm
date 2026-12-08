(** * Lower-mode cycle, time and instret reads encodings and served fetch at exact board retirement *)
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
  ScalarAccessUserCounterRead ScalarAccessMachineTrapCsrRead.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_user_counter_read_decode_iff word target rd immediate clear :
  decode32 word = Some (scalar_user_counter_read_source_insn target rd immediate clear) <->
  word = scalar_user_counter_read_word target rd immediate clear.
Proof.
  set (addr := scalar_user_counter_addr target).
  set (op := machine_trap_csr_read_op clear).
  assert (Hsource : scalar_user_counter_read_source_insn target rd immediate clear =
    if immediate then I_CSRImm (vm_csrop op) rd rvc_x0 addr else I_CSRReg (vm_csrop op) rd rvc_x0 addr).
  { destruct immediate, clear; reflexivity. }
  rewrite Hsource.
  destruct immediate.
  - change (decode32 word = Some (I_CSRImm (vm_csrop op) rd rvc_x0 addr) <->
      word = encode_csr_imm addr rvc_x0 rd op).
    split; [apply scalar_decoded_csrimm_is_encoded | intros ->; apply vm_decode_csr_imm].
  - change (decode32 word = Some (I_CSRReg (vm_csrop op) rd rvc_x0 addr) <->
      word = encode_csr_reg addr rvc_x0 rd op).
    split; [apply scalar_decoded_csrreg_is_encoded | intros ->; apply vm_decode_csr_reg].
Qed.

Theorem sail_decode_user_counter_read_exact target rd immediate clear :
  Sail.ext_decode (scalar_user_counter_read_word target rd immediate clear) =
    ST.returnM (scalar_user_counter_read_insn target rd immediate clear).
Proof. apply scalar_sail_decode_csr_symbolic. Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_sail_lower_counter_enabled s target : Prop :=
  let bit := scalar_user_counter_index target in
  let mc := ST.register_lookup (ST.R_bitvector_32 ST.mcounteren) s in
  let sc := ST.register_lookup (ST.R_bitvector_32 ST.scounteren) s in
  match ST.register_lookup SailPostlude.sail_priv_reg s with
  | ST.Supervisor => bv_bit mc bit = true
  | ST.User => (bv_bit mc bit && bv_bit sc bit)%bool = true
  | _ => False
  end.

Lemma scalar_sail_lower_counter_enabled_related h s target :
  R_hart h s -> scalar_sail_lower_counter_enabled s target ->
  hart_priv h <> PrivM /\
  counter_accessible (hart_csr h) (hart_priv h) (scalar_user_counter_index target) = true.
Proof.
  intros Hrel Hgate.
  pose proof (R_hart_privilege _ _ Hrel) as Hpriv.
  unfold R_privilege in Hpriv.
  unfold scalar_sail_lower_counter_enabled in Hgate.
  change (ST.register_lookup sail_priv_reg s) with
    (ST.register_lookup SailPostlude.sail_priv_reg s) in Hpriv.
  rewrite Hpriv, (R_hart_mcounteren h s Hrel), (R_hart_scounteren h s Hrel) in Hgate.
  destruct (hart_priv h); try contradiction.
  all: split; [discriminate|exact Hgate].
Qed.

Definition scalar_exact_board_observed_user_counter_read_input i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info target rd immediate clear,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      scalar_sail_lower_counter_enabled s target /\
      ST.instr_info_compressed info = false /\
      decode32 (ST.instr_info_instbits info) =
        Some (scalar_user_counter_read_source_insn target rd immediate clear).

Theorem scalar_exact_board_observed_user_counter_read_fetch `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_user_counter_read_input i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists target rd immediate clear fetch_txns tlb ic fetched t_fetch,
    let raw := scalar_user_counter_read_word target rd immediate clear in
    let insn := scalar_user_counter_read_source_insn target rd immediate clear in
    hart_priv h <> PrivM /\
    counter_accessible (hart_csr h) (hart_priv h) (scalar_user_counter_index target) = true /\
    hart_wait h = false /\
    select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) = None /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired /\
    scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) fetch_txns
      (FetchOk 4 raw (Some insn) tlb ic) (ST.F_Base raw) tlb fetched t_fetch /\
    Forall scalar_ram_load_store_success fetch_txns /\
    sail_run (with_registers reject_effects) (Sail.ext_decode raw) fetched
      (scalar_user_counter_read_insn target rd immediate clear) fetched [].
Proof.
  intros sampled Hinvariant (Hexit & Htick & Hadmit) Hactual.
  destruct (Hadmit waiting final final_mem trace Hactual)
    as (info & target & rd & immediate & clear & Htyped & Hgate & Hcompressed & Hsource_decode).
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
  destruct (scalar_sail_lower_counter_enabled_related h s target
    (scalar_exact_boundary_hart _ _ _ _ Hboundary) Hgate) as (Hlower & Haccess).
  set (raw := scalar_user_counter_read_word target rd immediate clear).
  assert (Hbits : ST.instr_info_instbits info = raw)
    by (apply (proj1 (scalar_user_counter_read_decode_iff _ _ _ _ _)); exact Hsource_decode).
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info raw
    Hinvariant Hactual Hretired ltac:(now rewrite Hactive) Hcompressed Hbits)
    as (Hwait & txns & tlb & ic & fetched & t_fetch & Hmatch & Hsafe).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i) waiting
    final final_mem trace Hboundary Hwait Hactual Hretired) as Hnone.
  assert (Hdecode : decode32 raw = Some (scalar_user_counter_read_source_insn target rd immediate clear))
    by (apply (proj2 (scalar_user_counter_read_decode_iff _ _ _ _ _)); reflexivity).
  rewrite Hdecode in Hmatch.
  exists target, rd, immediate, clear, txns, tlb, ic, fetched, t_fetch.
  split; [exact Hlower|].
  split; [exact Haccess|].
  split; [exact Hwait|].
  split; [exact Hnone|].
  split; [now rewrite Hexit|].
  split; [exact Hmatch|].
  split; [exact Hsafe|].
  rewrite sail_decode_user_counter_read_exact. constructor.
Qed.
