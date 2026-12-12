(** Generic focused cold-reset illegal-base source/Sail pairing.
    Applies to a word with ordinary 32-bit source bits, failed source decode,
    and an explicit Sail illegal decode equation. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Decode Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardReservedBaseActiveSlot16Focused.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailMacroOutcome SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs ClockBridge ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaBoundary BoundaryOutcomeAgreement SeqMacroOutcome ActiveOpImm
  MacroSchedule HartStateEquiv PCBridge MachineRegisterEquiv IrqEquivTimerProfile TrapEquivEntry
  ScalarAccessExactBoardResetDispatchSlot16 ScalarAccessOrdinaryIllegalActualRound
  ScalarAccessOrdinaryIllegalSlot16Trace ScalarAccessUpdateMipRegisterFrame
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessExactBoardResetAlignedFetchSlot16
  ScalarAccessExactBoardResetIllegalSourceFetch FetchWordAgreement BareFetch ScalarAccessPmpSlot16CertifiedRound
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace SailRunDeterminism
  IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_illegal_focused
    ram disk sectors raw
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) = raw)
    (Hraw_bits : bv_extract 0 2 raw = Z_to_bv 2 3)
    (Hsail_decode : Sail.ext_decode raw = ST.returnM (ST.ILLEGAL raw)) :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let i := sail_board_macro_input 0x80000000 sys 0 false in
  scalar_pmp_slot16_round_safe 0x80000000 i s mem /\
  exists final trace,
    let effects := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000) in
    sail_macro_step effects 0 false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome effects 0 false s mem false trace
      (HTrap false (exception_code ExcIllegalInstr) (zext64 raw)).
Proof.
  intros sys h s mem i.
  assert (Hnoncompressed : Sail.isRVC (@subrange_vec_dec 32 raw 15 0)
      = ST.returnM false).
  { rewrite <- Hword, <- sf_sail_word_agrees.
    apply sail_isRVC_ram_word_base. now rewrite Hword. }
  set (s_irq := sail_mip_before_callback s).
  set (sampled := sample_retirement_state s_irq).

  destruct (scalar_exact_board_reset_slot16_dispatch_phases ram disk sectors)
    as (ti & td & treenter & Hupdate & Hsafe_ti & Hactive_irq & Htrigger
       & Hdispatch & Hsafe_td & Hreenter).
  destruct (scalar_exact_board_reset_aligned_fetch_safe_run ram disk sectors
      ltac:(rewrite Hword; exact Hnoncompressed)) as (tf & Hfetch & Hsafe_fetch).
  cbv zeta in Hfetch. rewrite Hword in Hfetch.

  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors ltac:(lia))
    as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { rewrite (scalar_exact_board_boundary_misa _ _ _ _ Hboundary). reflexivity. }
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    by exact (R_hart_privilege h s Hhart).
  assert (Hvector : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg s)
      (Z_to_bv 64 (exception_code ExcIllegalInstr)) = Some (Z_to_bv 64 0)).
  { change (Sail.tvec_addr (ST.register_lookup (ST.R_bitvector_64 ST.mtvec) s)
      (Z_to_bv 64 (exception_code ExcIllegalInstr)) = Some (Z_to_bv 64 0)).
    rewrite (R_mc_mtvec _ _ (R_hart_machine_csrs _ _ Hhart)). reflexivity. }
  assert (Help : ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0"))
    by exact (R_hart_no_landing_pad h s Hhart).
  assert (Help_sampled : ST.register_lookup (ST.R_bitvector_1 ST.elp) sampled = ('b"0")).
  { unfold sampled, s_irq.
    pose proof (sail_scalar_sample_after_update_mip_register_frame
      (sail_rva20s64_board_config 0x80000000) s mem (sail_mip_before_callback s) ti
      (ST.R_bitvector_1 ST.elp) HS eq_refl eq_refl Hupdate) as Hframe.
    rewrite Hframe. exact Help. }

  set (info := active_base_instruction_info sampled raw (ST.ILLEGAL raw) false).
  assert (Hbits : ST.instr_info_instbits info = raw).
  { change (@Sail.zero_extend' 32 32 raw = raw).
    apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
    cbn. apply bv_wrap_small, bv_unsigned_in_range. }
  set (body := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)).
  assert (Hsample_priv : ST.register_lookup sail_priv_reg sampled = ST.Machine).
  { unfold sampled.
    rewrite (sail_scalar_sample_after_update_mip_register_frame
      (sail_rva20s64_board_config 0x80000000) s mem s_irq ti sail_priv_reg HS
      eq_refl eq_refl Hupdate). exact Hpriv. }
  assert (Hbody_priv : ST.register_lookup sail_priv_reg body = ST.Machine).
  { unfold body, put_sail_nextpc. rewrite register_lookup_set_other by reflexivity. exact Hsample_priv. }
  assert (Hbody_misa : @eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true).
  { unfold body, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other by reflexivity.
    exact (sail_scalar_sample_after_update_mip_preserves_misa
      (sail_rva20s64_board_config 0x80000000) s mem s_irq ti HS Hupdate). }
  assert (Hbody_vec : Sail.tvec_addr (ST.register_lookup sail_mtvec_reg body)
      (Z_to_bv 64 (exception_code ExcIllegalInstr)) = Some (Z_to_bv 64 0)).
  { unfold body, put_sail_nextpc, sampled. rewrite register_lookup_set_other by reflexivity.
    rewrite (sail_scalar_sample_after_update_mip_register_frame
      (sail_rva20s64_board_config 0x80000000) s mem s_irq ti sail_mtvec_reg HS
      eq_refl eq_refl Hupdate). exact Hvector. }
  assert (Hbody_active : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt).
  { unfold body, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other, sample_retirement_lookup_other by reflexivity.
    exact Hactive_irq. }
  assert (Hbody_trigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None).
  { unfold body, put_sail_nextpc, sampled.
    rewrite register_lookup_set_other, sample_retirement_lookup_other by reflexivity.
    exact Htrigger. }

  destruct (sail_scalar_pure_base_illegal_active_slot16_safe_run_focused
    (sail_rva20s64_board_config 0x80000000) 0 sampled mem sampled raw false
    td treenter tf Hsail_decode
    ltac:(rewrite Hsample_priv; exact Hdispatch) Hsafe_td
    ltac:(rewrite Hsample_priv; exact Hreenter) Hfetch Hsafe_fetch Help_sampled)
    as (tb & Hbody_run & Hsafe_body).
  destruct (sail_scalar_illegal_instruction_ordinary_handler_slot16_safe_run
    (sail_rva20s64_board_config 0x80000000) mem body PrivM info (Z_to_bv 64 0)
    Hbody_priv Hbody_misa Hbody_vec Hbody_active Hbody_trigger)
    as (trapped & th & Hhandler & Hsafe_handler & Hafter & Hno_trigger).
  destruct (sail_scalar_actual_machine_illegal_round_from_active
    (sail_rva20s64_board_config 0x80000000) 0 s s_irq mem body info raw ti tb
    (Z_to_bv 64 0) Hbits Hupdate Hactive_irq Hbody_run Hbody_priv Hbody_misa Hbody_vec
    Hbody_active Hbody_trigger) as (final & trace & Hrun & Hlabel).
  assert (Hsafe : scalar_pmp_slot16_round_safe 0x80000000 i s mem).
  { exact (sail_scalar_fixed_clock_illegal_round_slot16_safe
      0x80000000 i s mem s_irq body trapped info ti tb th
      eq_refl Hupdate Hactive_irq Hbody_run Hhandler Hafter Hno_trigger
      Hsafe_ti Hsafe_body Hsafe_handler). }
  split; [exact Hsafe|]. eexists; eexists. split; [exact Hrun|exact Hlabel].
Qed.

Theorem scalar_exact_board_reset_illegal_paired_focused `{FloatOps}
    ram disk sectors raw
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) = raw)
    (Hraw_bits : bv_extract 0 2 raw = Z_to_bv 2 3)
    (Hdecode : decode32 raw = None)
    (Hsail_decode : Sail.ext_decode raw = ST.returnM (ST.ILLEGAL raw)) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let i := sail_board_macro_input 0x80000000 sys 0 false in
  let txns := fetch32_txns ram (hart_pc h) in
  let code := exception_code ExcIllegalInstr in
  let tval := zext64 raw in
  scalar_pmp_slot16_round_safe 0x80000000 i s mem /\
  exists filled final trace,
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h
      (HTrap false code tval, HBus txns)
      (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled) false code tval) /\
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      0 false s mem false trace (HTrap false code tval) /\
    Forall scalar_pmp_slot16_event_safe trace /\
    scalar_pmp_slot16_not_tor_locked final.
Proof.
  intros board sys h s mem i txns code tval.
  destruct (scalar_exact_board_reset_illegal_source_fetch_step
      ram disk sectors raw Hword Hraw_bits Hdecode)
    as (filled & tf & Hsource_fetch & _Hsail_fetch & Hsource_step).
  destruct (scalar_exact_board_reset_illegal_focused
      ram disk sectors raw Hword Hraw_bits Hsail_decode)
    as (Hsafe & (final & trace & Hmacro & Houtcome)).
  split; [exact Hsafe|].
  exists filled, final, trace.
  destruct (scalar_pmp_slot16_certified_reset_round_preserves_guard
    0x80000000 i mem false final mem trace Hmacro Hsafe) as (Htrace & Hguard).
  exact (conj Hsource_step (conj Hmacro (conj Houtcome (conj Htrace Hguard)))).
Qed.

(** The actual cold-reset macro outcome is unique for any other run and label. *)
Corollary scalar_exact_board_reset_illegal_paired_focused_outcome_unique
    `{FloatOps} ram disk sectors raw
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) = raw)
    (Hraw_bits : bv_extract 0 2 raw = Z_to_bv 2 3)
    (Hdecode : decode32 raw = None)
    (Hsail_decode : Sail.ext_decode raw = ST.returnM (ST.ILLEGAL raw)) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  forall waiting' final' mem' trace' outcome',
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem waiting' final' mem' trace' ->
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      0 false s mem waiting' trace' outcome' ->
    outcome' = HTrap false (exception_code ExcIllegalInstr)
      (zext64 raw).
Proof.
  intros board sys s mem waiting' final' mem' trace' outcome' Hother Hother_label.
  destruct (scalar_exact_board_reset_illegal_paired_focused
      ram disk sectors raw Hword Hraw_bits Hdecode Hsail_decode)
    as (_ & filled & final & trace & _Hsource & Hrun & Hlabel & _ & _).
  destruct (sail_macro_step_deterministic (sail_scalar_physical_effects board)
    0 false (fun _ => true) s mem waiting' final' mem' trace'
    false final mem trace Hother Hrun) as (-> & -> & -> & ->).
  eapply sail_macro_hart_outcome_unique; eassumption.
Qed.
