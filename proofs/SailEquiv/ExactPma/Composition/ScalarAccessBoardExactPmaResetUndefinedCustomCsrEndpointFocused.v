(** * Actual cold-reset custom CSR trap with a slot 16 certificate. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetCustomCsrActiveSlot16.
From RocqVMProofs.SailEquiv Require Import CsrEquiv_DecodeMscratch BareFetch IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetAlignedFetchSlot16.
From RocqVMProofs.SailEquiv Require Import ScalarAccessOrdinaryIllegalActualRound.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailBoardInputs.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailMacroOutcome.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import ActiveOpImm.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import PCBridge.
From RocqVMProofs.SailEquiv Require Import MachineRegisterEquiv IrqEquivTimerProfile TrapEquivEntry.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetDispatchSlot16.
From RocqVMProofs.SailEquiv Require Import ScalarAccessOrdinaryIllegalSlot16Trace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPmpSlot16CertifiedSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessUpdateMipRegisterFrame.
From RocqVMProofs.SailEquiv Require SailPostlude.
Import ListNotations.
From RocqVMProofs.SailEquiv Require Import ScalarAccessOrdinaryIllegalHandlerEndpointFields.
From RocqVMProofs.SailEquiv Require Import ScalarAccessIllegalDispatch ScalarAccessOrdinaryTrapHandler EcallEbreakEquiv IrqEquivTrapBoundary.

Open Scope Z_scope.

Local Definition reset_custom_csr_addr : csr_addr := Z_to_bv 12 0x7ff.

Definition scalar_reset_undefined_custom_csr_word_focused : word32 :=
  Z_to_bv 32 0x7ff02073.

Lemma scalar_reset_undefined_custom_csr_word_focused_bits :
  scalar_reset_undefined_custom_csr_word_focused = Z_to_bv 32 0x7ff02073.
Proof. reflexivity. Qed.

Theorem scalar_exact_board_reset_undefined_custom_csr_focused_endpoint ram disk sectors :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let i := sail_board_macro_input 0x80000000 sys 0 false in
  ram_word32 ram (hart_pc h) = scalar_reset_undefined_custom_csr_word_focused ->
  scalar_pmp_slot16_round_safe 0x80000000 i s mem /\
  exists final trace,
    let effects := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000) in
    sail_macro_step effects 0 false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome effects 0 false s mem false trace
      (HTrap false (exception_code ExcIllegalInstr)
        (zext64 scalar_reset_undefined_custom_csr_word_focused)) /\
    sail_pc final = Z_to_bv 64 0 /\
    ST.register_lookup sail_mepc_reg final = hart_pc h /\
    ST.register_lookup sail_mcause_reg final = Z_to_bv 64 (exception_code ExcIllegalInstr) /\
    ST.register_lookup sail_mtval_reg final = zext64 scalar_reset_undefined_custom_csr_word_focused.
Proof.
  intros sys h s mem i Hword.
  set (raw := scalar_reset_undefined_custom_csr_word_focused).
  assert (Hnoncompressed : Sail.isRVC (@subrange_vec_dec 32 raw 15 0) = ST.returnM false).
  { unfold raw, scalar_reset_undefined_custom_csr_word_focused.
    reflexivity. }
  set (s_irq := sail_mip_before_callback s).
  set (sampled := sample_retirement_state s_irq).

  destruct (scalar_exact_board_reset_slot16_dispatch_phases ram disk sectors)
    as (ti & td & treenter & Hupdate & Hsafe_ti & Hactive_irq & Htrigger & Hdispatch & Hsafe_td & Hreenter).
  change (ram_word32 ram (hart_pc scalar_board_reset_hart) = raw) in Hword.
  destruct (scalar_exact_board_reset_aligned_fetch_safe_run ram disk sectors ltac:(now rewrite Hword))
    as (tf & Hfetch & Hsafe_fetch).
  cbv zeta in Hfetch. rewrite Hword in Hfetch.

  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors ltac:(lia)) as Hb.
    change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hb.
    rewrite (scalar_exact_board_boundary_misa _ _ _ _ Hb). reflexivity. }
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors ltac:(lia)) as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    by exact (R_hart_privilege h s Hhart).
  assert (Hvector : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s)
      (Z_to_bv 64 (exception_code ExcIllegalInstr)) = Some (Z_to_bv 64 0)).
  { change (Sail.tvec_addr (ST.register_lookup (ST.R_bitvector_64 ST.mtvec) s)
      (Z_to_bv 64 (exception_code ExcIllegalInstr)) = Some (Z_to_bv 64 0)).
    rewrite (R_mc_mtvec _ _ (R_hart_machine_csrs _ _ Hhart)). reflexivity. }
  assert (Help : ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0")).
  { exact (R_hart_no_landing_pad h s Hhart). }

  assert (Help_sampled : ST.register_lookup (ST.R_bitvector_1 ST.elp) sampled = ('b"0")).
  { unfold sampled, s_irq.
    pose proof (sail_scalar_sample_after_update_mip_register_frame
      (sail_rva20s64_board_config 0x80000000) s mem (sail_mip_before_callback s) ti
      (ST.R_bitvector_1 ST.elp) HS eq_refl eq_refl Hupdate) as Hframe.
    rewrite Hframe. exact Help. }

  assert (Hbits : ST.instr_info_instbits
      (active_base_instruction_info sampled raw
        (sail_csr_decoded reset_custom_csr_addr
          (Z_to_bv 5 0) (Z_to_bv 5 0) false ST.CSRRS) false) = raw).
  { change (@Sail.zero_extend' 32 32 raw = raw).
    apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
    cbn. apply bv_wrap_small, bv_unsigned_in_range. }

  set (instruction := sail_csr_decoded reset_custom_csr_addr
    (Z_to_bv 5 0) (Z_to_bv 5 0) false ST.CSRRS).
  set (info := active_base_instruction_info sampled raw instruction false).
  set (body := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)).
  assert (Hsample_priv : ST.register_lookup sail_priv_reg sampled = ST.Machine).
  { unfold sampled.
    rewrite (sail_scalar_sample_after_update_mip_register_frame
      (sail_rva20s64_board_config 0x80000000) s mem s_irq ti sail_priv_reg HS
      eq_refl eq_refl Hupdate).
    exact Hpriv. }
  assert (Hbody_priv : ST.register_lookup sail_priv_reg body = ST.Machine).
  { unfold body, put_sail_nextpc.
    rewrite register_lookup_set_other by reflexivity. exact Hsample_priv. }
  assert (Hbody_misa : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
  { unfold body, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other by reflexivity.
    exact (sail_scalar_sample_after_update_mip_preserves_misa
      (sail_rva20s64_board_config 0x80000000) s mem s_irq ti HS Hupdate). }
  assert (Hbody_vec : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg body)
      (Z_to_bv 64 (exception_code ExcIllegalInstr)) = Some (Z_to_bv 64 0)).
  { unfold body, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other by reflexivity.
    rewrite (sail_scalar_sample_after_update_mip_register_frame
      (sail_rva20s64_board_config 0x80000000) s mem s_irq ti sail_mtvec_reg HS eq_refl eq_refl Hupdate).
    exact Hvector. }
  assert (Hbody_active : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt).
  { unfold body, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other, sample_retirement_lookup_other by reflexivity. exact Hactive_irq. }
  assert (Hbody_trigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None).
  { unfold body, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other, sample_retirement_lookup_other by reflexivity. exact Htrigger. }
  assert (Hdenied : forall access, Sail.check_CSR_result reset_custom_csr_addr
      (ST.register_lookup sail_priv_reg body) access = ST.returnM (ST.CSR_Illegal tt)).
  { rewrite Hbody_priv. intros access. destruct access; vm_compute; reflexivity. }
  assert (Hdecode : Sail.ext_decode raw = ST.returnM instruction).
  { vm_compute. reflexivity. }
  destruct (sail_scalar_ground_csr_denied_active_slot16_safe_run
    (sail_rva20s64_board_config 0x80000000) 0 sampled mem sampled mem
    false
    td treenter tf Hdecode ltac:(rewrite Hsample_priv; exact Hdispatch) Hsafe_td
    ltac:(rewrite Hsample_priv; exact Hreenter) Hfetch Hsafe_fetch Help_sampled (Hdenied ST.CSRRead))
    as (tb & Hbody_run & Hsafe_body).
  destruct (sail_scalar_illegal_instruction_ordinary_handler_slot16_safe_run
    (sail_rva20s64_board_config 0x80000000) mem body PrivM info (Z_to_bv 64 0)
    Hbody_priv Hbody_misa Hbody_vec Hbody_active Hbody_trigger)
    as (trapped & th & Hhandler & Hsafe_handler & Hafter & Hno_trigger).
  pose proof Hhandler as Hhandler_raw.
  change (ST.instr_info_instbits info = raw) in Hbits.
  change (sail_run (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
    (Sail.handle_exception (Sail.make_instr_exception_context (ST.E_Illegal_Instr tt)
      (zext64 (ST.instr_info_instbits info)))) (body, mem) tt (trapped, mem) th)
    in Hhandler_raw.
  rewrite Hbits in Hhandler_raw.
  destruct (scalar_sail_illegal_macro_observed_from_handler
    (sail_rva20s64_board_config 0x80000000) 0 s mem s_irq body trapped
    info raw ti tb th Hbits Hupdate Hactive_irq Hbody_run Hhandler_raw Hafter Hno_trigger)
    as (trace & Hrun & Hlabel).
  pose proof (scalar_illegal_instr_exception_context raw) as Hcontext.
  change (Sail.make_instr_exception_context (ST.E_Illegal_Instr tt) (zext64 raw) =
    scalar_address_exception_context (ST.E_Illegal_Instr tt) (zext64 raw)) in Hcontext.
  change (sail_macro_observes_hart_outcome
    (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
    0 false s mem false trace
    (sail_exception_outcome
      (Sail.make_instr_exception_context (ST.E_Illegal_Instr tt) (zext64 raw)))) in Hlabel.
  rewrite Hcontext in Hlabel.
  rewrite (scalar_address_exception_outcome ExcIllegalInstr (ST.E_Illegal_Instr tt)
    (zext64 raw) ScalarIllegalInstr) in Hlabel.
  assert (Hsafe : scalar_pmp_slot16_round_safe 0x80000000 i s mem).
  { exact (sail_scalar_fixed_clock_illegal_round_slot16_safe
      0x80000000 i s mem s_irq body trapped info ti tb th
      eq_refl Hupdate Hactive_irq Hbody_run Hhandler
      Hafter Hno_trigger Hsafe_ti Hsafe_body Hsafe_handler). }
  assert (Hbody_pc : sail_pc body = hart_pc h).
  { unfold body. rewrite sail_pc_put_nextpc.
    unfold sampled, sail_pc.
    rewrite (sail_scalar_sample_after_update_mip_register_frame
      (sail_rva20s64_board_config 0x80000000) s mem s_irq ti sail_pc_reg HS
      eq_refl eq_refl Hupdate).
    first [exact (R_hart_pc h s Hhart) | exact (eq_sym (R_hart_pc h s Hhart))]. }
  destruct (scalar_cold_reset_illegal_handler_endpoint_fields
    (sail_rva20s64_board_config 0x80000000) mem body info (Z_to_bv 64 0) trapped th
    Hbody_priv Hbody_misa Hbody_vec Hhandler)
    as (_ & Hepc & Hcause & Hval & Hpc).
  rewrite Hbody_pc in Hepc. rewrite Hbits in Hval.
  split; [exact Hsafe|].
  exists (tick_clock_state (interrupt_try_step_state trapped)), trace.
  exact (conj Hrun (conj Hlabel (conj Hpc (conj Hepc (conj Hcause Hval))))).

Qed.
