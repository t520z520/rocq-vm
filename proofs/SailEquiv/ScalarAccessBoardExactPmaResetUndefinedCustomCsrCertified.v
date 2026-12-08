(** * A concrete forbidden custom CSR at exact reset *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus
  BareFetch SailRun SailMacro SailScalarPhysicalBus SailBoardInputs ClockBridge PCBridge MacroSchedule ActiveOpImm
  SailRunDeterminism BoundaryOutcomeAgreement IrqEquivTimerProfile IrqEquivUpdateFull TrapEquivEntry
  ScalarAccessOrdinaryIllegalActualRound ScalarAccessPmpcfgFetchRegisterFrame ScalarAccessUpdateMipRegisterFrame
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessUndefinedCsrDenied ScalarAccessExactBoardResetAlignedBasePhases
  ScalarAccessBoardExactPmaObservedUndefinedCustomCsr
  ScalarAccessExactBoardUndefinedCustomCsrObservedPhase
  ScalarAccessExactBoardPrivilegeDeniedPmpRoundCertificate
  ScalarAccessPmpSlot16CertifiedSchedule.

From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Definition scalar_reset_undefined_custom_csr_word : word32 :=
  scalar_undefined_csr_word scalar_unimplemented_custom_m_csr
    (Z_to_bv 5 0) (Z_to_bv 5 0) false ST.CSRRS.

Lemma scalar_reset_undefined_custom_csr_word_bits :
  scalar_reset_undefined_custom_csr_word = Z_to_bv 32 0x7ff02073.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Theorem scalar_exact_board_reset_undefined_custom_csr_certified_actual ram disk sectors :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let i := sail_board_macro_input 0x80000000 sys 0 false in
  ram_word32 ram (hart_pc h) = scalar_reset_undefined_custom_csr_word ->
  scalar_exact_board_observed_illegal_custom_m_csr_input i s mem /\
  scalar_pmp_slot16_round_safe 0x80000000 i s mem /\
  exists final trace,
    let effects := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000) in
    sail_macro_step effects 0 false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome effects 0 false s mem false trace
      (HTrap false (exception_code ExcIllegalInstr) (zext64 scalar_reset_undefined_custom_csr_word)).
Proof.
  intros sys h s mem i Hword.
  assert (Hbase : Sail.isRVC (@subrange_vec_dec 32 scalar_reset_undefined_custom_csr_word 15 0)
    = ST.returnM false).
  { rewrite scalar_reset_undefined_custom_csr_word_bits. reflexivity. }
  destruct (scalar_exact_board_reset_aligned_base_phases ram disk sectors
    scalar_reset_undefined_custom_csr_word Hword Hbase)
    as (ti & td & reentrant & tf & HS & Hupdate & Hpriv & Hinitial & Hactive &
      Htrigger & Hdispatch & Hreenter & Hfetch & Hdomain & Help & Hvector).
  set (s_irq := sail_mip_before_callback s) in *.
  set (sampled := sample_retirement_state s_irq) in *.
  destruct (sail_scalar_certify_exact_board_illegal_csr_bare_round_from_phases
    0x80000000 (hart_csr h) (sys_rom sys) ram i s s_irq sampled mem PrivM
    scalar_unimplemented_custom_m_csr (Z_to_bv 5 0) (Z_to_bv 5 0) false ST.CSRRS
    reentrant ti td nil tf (Z_to_bv 64 0)
    eq_refl (sail_unimplemented_custom_m_csr_denied PrivM) HS Hupdate Hactive Htrigger
    Hpriv Hdispatch Hreenter Hfetch Hdomain Help Hvector) as ([tb Hbody] & Hsafe).
  set (body := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)) in *.
  split.
  { exact (scalar_exact_board_undefined_custom_csr_active_phase_supplies_observation i s mem
      s_irq body mem (Z_to_bv 5 0) (Z_to_bv 5 0) false ST.CSRRS reentrant ti tb
      eq_refl eq_refl Hinitial Hupdate Hactive Hbody). }
  split; [exact Hsafe|].
  set (board := sail_rva20s64_board_config 0x80000000).
  set (raw := scalar_reset_undefined_custom_csr_word).
  set (instruction :=
    scalar_undefined_csr_insn scalar_unimplemented_custom_m_csr (Z_to_bv 5 0) (Z_to_bv 5 0) false ST.CSRRS).
  set (info := active_base_instruction_info sampled raw instruction reentrant).
  assert (Hbits : ST.instr_info_instbits info = raw).
  { change (@Sail.zero_extend' 32 32 raw = raw).
    apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
    cbn. apply bv_wrap_small, bv_unsigned_in_range. }
  assert (Hbody_priv : ST.register_lookup sail_priv_reg body = ST.Machine).
  { unfold body, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other by reflexivity.
    rewrite (sail_scalar_sample_after_update_mip_preserves_privilege board s mem s_irq ti HS Hupdate).
    exact Hpriv. }
  assert (Hbody_misa : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
  { unfold body, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other by reflexivity.
    exact (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti HS Hupdate). }
  assert (Hbody_vec : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg body)
    (Z_to_bv 64 (exception_code ExcIllegalInstr)) = Some (Z_to_bv 64 0)).
  { unfold body, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other by reflexivity.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      sail_mtvec_reg HS eq_refl eq_refl Hupdate).
    exact Hvector. }
  assert (Hbody_active : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt).
  { unfold body, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other, sample_retirement_lookup_other by reflexivity. exact Hactive. }
  assert (Hbody_trigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None).
  { unfold body, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other, sample_retirement_lookup_other by reflexivity. exact Htrigger. }
  exact (sail_scalar_actual_machine_illegal_round_from_active board 0 s s_irq mem body info raw ti tb
    (Z_to_bv 64 0) Hbits Hupdate Hactive Hbody Hbody_priv Hbody_misa Hbody_vec Hbody_active Hbody_trigger).
Qed.

Theorem scalar_exact_board_reset_undefined_custom_csr_certified ram disk sectors :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let i := sail_board_macro_input 0x80000000 sys 0 false in
  ram_word32 ram (hart_pc h) = scalar_reset_undefined_custom_csr_word ->
  scalar_exact_board_observed_illegal_custom_m_csr_input i s mem /\
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  cbv zeta.
  intro Hword.
  destruct (scalar_exact_board_reset_undefined_custom_csr_certified_actual ram disk sectors Hword)
    as (Hadmit & Hsafe & _).
  exact (conj Hadmit Hsafe).
Qed.
