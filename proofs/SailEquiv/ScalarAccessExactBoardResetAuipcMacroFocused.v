(** Actual cold-reset Sail AUIPC retirement and its typed HRetired observation.
    The proof reuses the small generated AUIPC executor slot-16 lemma. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ClockBridge
  ScalarAccessExactBoardResetDispatchSlot16 ScalarAccessExactBoardResetAlignedFetchSlot16
  ScalarAccessExactBoardResetAlignedFetch ScalarAccessPmpSlot16Trace
  Bitfield BareFetch FetchWordAgreement IrqEquivUpdateFull HartStateEquiv PCBridge XRegBridge
  ExecEquiv_Upper DecodeEquiv_Upper SailScalarPhysicalBus SailPhysicalBus BoundaryOutcomeAgreement
  SailBoardInputs TryStepSuccess ActiveOpImm ScalarAccessActiveBaseSlot16Trace
  ScalarAccessRetiredMacro ScalarAccessMacroObservation ScalarAccessUpdateMipSlot16Trace
  ScalarAccessPmpSlot16Trace ScalarAccessInterruptSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition auipc_reset_board := sail_rva20s64_board_config 0x80000000.
Local Definition auipc_reset_handle := sail_scalar_physical_effects auipc_reset_board.

Local Lemma scalar_register_run_embeds_into_physical cfg mem A (m : ST.M A)
    s v s' tr :
  sail_run (with_registers reject_effects) m s v s' tr ->
  sail_run (sail_scalar_physical_effects cfg) m (s, mem) v (s', mem) tr.
Proof.
  apply (sail_run_embed (with_registers reject_effects)
    (sail_scalar_physical_effects cfg) (fun s => (s, mem))).
  intros U oc sr answer sr' H. destruct oc;
    cbn [with_registers reject_effects] in H; try discriminate;
    inversion H; subst; reflexivity.
Qed.

Local Lemma sail_execute_auipc_slot16_run s rd imm :
  let value := bv_add (sail_pc s) (upper_imm imm) in
  exists trace, sail_run (with_registers reject_effects)
    (Sail.execute (ST.UTYPE (imm, ST.Regidx rd, ST.AUIPC)))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) trace /\
    Forall scalar_pmp_slot16_event_safe trace.
Proof.
  intro value.
  assert (Hwrite : exists tw,
    sail_run (with_registers reject_effects) (Sail.wX_bits (ST.Regidx rd) value)
      s tt (sail_xwrite s rd value) tw /\
    Forall scalar_pmp_slot16_event_safe tw).
  { rewrite sail_wX_bits_shape. unfold sail_xwrite.
    destruct (sail_xreg rd); eexists; split.
    - econstructor; [reflexivity|constructor].
    - repeat constructor.
    - constructor.
    - constructor. }
  destruct Hwrite as (tw & Hw & Hsafe_w).
  assert (Hread : exists tr, sail_run (with_registers reject_effects) (Sail.get_arch_pc tt)
      s (sail_pc s) s tr /\ Forall scalar_pmp_slot16_event_safe tr).
  { eexists. split; [econstructor; [reflexivity|constructor]|repeat constructor]. }
  destruct Hread as (tr & Hr & Hsafe_r).
  exists ((tr ++ []) ++ (tw ++ [])).
  split.
  - change (sail_run (with_registers reject_effects)
      (Sail.execute_UTYPE imm (ST.Regidx rd) ST.AUIPC)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) ((tr ++ []) ++ (tw ++ []))).
    unfold Sail.execute_UTYPE.
    eapply sail_run_bind with (v := value) (s1 := s).
    + eapply sail_run_bind; [exact Hr | constructor].
    + eapply sail_run_bind; [exact Hw | constructor].
  - repeat (apply Forall_app; split); assumption || constructor.
Qed.

Theorem scalar_exact_board_reset_auipc_macro_observed
    ram disk sectors (imm : bv 20) (rd : reg_id) :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  ram_word32 ram (hart_pc h) = encode_upper ST.AUIPC imm rd ->
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let body := sail_xwrite
    (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)) rd
    (bv_add (sail_pc (put_sail_nextpc sampled
      (@add_vec_int 64 (sail_pc sampled) 4))) (upper_imm imm)) in
  exists trace,
    sail_macro_step auipc_reset_handle 0 false
      (fun _ => true) s mem false
      (tick_clock_state (successful_try_step_state body)) mem trace /\
    sail_macro_observes_hart_outcome auipc_reset_handle 0
      false s mem false trace HRetired.
Proof.
  intros sys h s mem Hword. cbn zeta.
  change (ram_word32 ram (hart_pc scalar_board_reset_hart) = encode_upper ST.AUIPC imm rd) in Hword.
  assert (Hnoncompressed : bv_extract 0 2 (encode_upper ST.AUIPC imm rd) = Z_to_bv 2 3).
  { unfold encode_upper.
    rewrite (Bitfield.extract_concat_low 20%N 12%N) by lia.
    rewrite (Bitfield.extract_concat_low 5%N 7%N) by lia.
    apply bv_eq. vm_compute. reflexivity. }
  assert (Hboundary : R_scalar_exact_board_boundary 0x80000000 sys h s).
  { pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors
      ltac:(lia)) as H. exact H. }
  destruct (scalar_exact_board_reset_slot16_dispatch_phases ram disk sectors)
    as (ti & td & tr & Hupdate & Hsafe_update & Hactive_irq & Htrigger_irq
      & Hdispatch & Hsafe_dispatch & Hreenter).
  set (sampled := sample_retirement_state (sail_mip_before_callback s)).
  assert (Hsample_active :
      ST.register_lookup SailPostlude.sail_hart_state_reg sampled = ST.HART_ACTIVE tt).
  { unfold sampled. rewrite sample_retirement_lookup_other by reflexivity.
    exact Hactive_irq. }
  assert (Hinitial_active :
      ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt).
  { exact (R_hart_active h s (scalar_exact_boundary_hart _ _ _ _ Hboundary) eq_refl). }
  assert (Htrigger_sampled :
      ST.register_lookup SailPostlude.sail_written_trigger_index_reg sampled = None).
  { unfold sampled. rewrite sample_retirement_lookup_other by reflexivity.
    exact Htrigger_irq. }
  destruct (scalar_exact_board_reset_aligned_fetch_safe_run ram disk sectors
      ltac:(rewrite <- sf_sail_word_agrees; apply sail_isRVC_ram_word_base;
        rewrite Hword; exact Hnoncompressed)) as (tf & Hfetch & Hsafe_fetch).
  cbv zeta in Hfetch. rewrite Hword in Hfetch.
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s 0 false Hboundary)
    as (_ & _ & _ & Hsample & _ & _ & _ & _).
  assert (Hpriv : ST.register_lookup sail_priv_reg sampled = ST.Machine).
  { exact (R_hart_privilege h sampled Hsample). }
  assert (Help : ST.register_lookup (ST.R_bitvector_1 ST.elp) sampled = ('b"0")).
  { exact (R_hart_no_landing_pad h sampled Hsample). }
  assert (Hdecode : sail_run auipc_reset_handle
      (Sail.ext_decode (encode_upper ST.AUIPC imm rd)) (sampled, mem)
      (ST.UTYPE (imm, ST.Regidx rd, ST.AUIPC)) (sampled, mem) []).
  { change (sail_run auipc_reset_handle
      (Sail.ext_decode (encode_upper ST.AUIPC imm rd)) (sampled, mem)
      (ST.UTYPE (imm, ST.Regidx rd, ST.AUIPC)) (sampled, mem) []).
    rewrite sail_decode_upper. constructor. }
  set (entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)).
  set (body := sail_xwrite entry rd (bv_add (sail_pc entry) (upper_imm imm))).
  destruct (sail_execute_auipc_slot16_run entry rd imm)
    as (te & Hexec0 & Hsafe_exec).
  pose proof (scalar_register_run_embeds_into_physical
    auipc_reset_board mem _ _ _ _ _ _ Hexec0) as Hexec.
  assert (Hdispatch' : sail_run auipc_reset_handle
      (Sail.dispatchInterrupt ST.Machine) (sampled, mem) None (sampled, mem) td).
  { exact Hdispatch. }
  assert (Hreenter' : sail_run auipc_reset_handle
      (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
      (sampled, mem) false (sampled, mem) tr) by exact Hreenter.
  pose proof (sail_scalar_breakpoint_reentrance_slot16_safe_trace
    auipc_reset_board ST.Machine sampled mem false (sampled, mem) tr Hreenter')
    as Hsafe_reenter.
  pose proof (sail_run_hart_active_scalar_base_slot16_safe auipc_reset_handle
    ltac:(intros T e [regs memory]; reflexivity)
    ltac:(reflexivity) ltac:(reflexivity)
    sampled mem sampled mem sampled mem body mem 0
    (encode_upper ST.AUIPC imm rd) (ST.UTYPE (imm, ST.Regidx rd, ST.AUIPC))
    false td tr tf [] te (outcome := Sail.RETIRE_SUCCESS)
    ltac:(rewrite Hpriv; exact Hdispatch')
    ltac:(rewrite Hpriv; exact Hreenter') Hfetch Hdecode Help I Hexec
    Hsafe_dispatch Hsafe_reenter Hsafe_fetch (Forall_nil _) Hsafe_exec)
    as (tb & Hactive_run & Hsafe_active).
  assert (Hbody_active :
      ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt).
  { unfold body, entry.
    rewrite sail_xwrite_lookup_other by (intros; reflexivity).
    unfold put_sail_nextpc.
    rewrite register_lookup_set_other by reflexivity. exact Hsample_active. }
  assert (Hbody_trigger :
      ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None).
  { unfold body, entry.
    rewrite sail_xwrite_lookup_other by (intros; reflexivity).
    unfold put_sail_nextpc.
    rewrite register_lookup_set_other by reflexivity. exact Htrigger_sampled. }
  destruct (sail_scalar_macro_retired_from_active auipc_reset_board
    0 false s mem (sail_mip_before_callback s)
    body mem (active_base_instruction_info sampled (encode_upper ST.AUIPC imm rd)
      (ST.UTYPE (imm, ST.Regidx rd, ST.AUIPC)) false)
    ti tb Hupdate Hactive_irq Hactive_run Hbody_active Hbody_trigger)
    as (trace & Hmacro).
  assert (Htyped : sail_architectural_outcome
      (ST.register_lookup SailPostlude.sail_hart_state_reg s)
      (ST.Step_Execute (ST.Retire_Success tt,
        active_base_instruction_info sampled (encode_upper ST.AUIPC imm rd)
          (ST.UTYPE (imm, ST.Regidx rd, ST.AUIPC)) false)) = Some HRetired).
  { unfold sail_architectural_outcome. rewrite Hinitial_active. reflexivity. }
  exists trace. split; [exact Hmacro|].
  eapply sail_scalar_macro_observes_active; [exact Hupdate|exact Hactive_irq|exact Hactive_run|exact Hmacro|exact Htyped].
Qed.
