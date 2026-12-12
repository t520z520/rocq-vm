(** * Exact-PMA replay of observed integer-to-floating-point conversions *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunBindInversion SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull FenceEquiv MacroSchedule ICacheBoundary SeqMacroOutcome
  BoundaryOutcomeAgreement ScalarAccessFpBinaryState
  ScalarAccessFpCvtToFEncoding ScalarAccessFpCvtToFState
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaFpWrite.
From Stdlib Require Import Lia.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls SailRunDeterminism
  ScalarAccessBoardExactPmaFpFromInt ScalarAccessBoardExactPmaFpFromIntSymbolic
  ScalarAccessBoardExactPmaFpFromIntSingleUnsignedWord ScalarAccessBoardExactPmaFpFromIntLong
  ScalarAccessBoardExactPmaFpFromIntDoubleWord ScalarAccessBoardExactPmaFpFromIntDoubleUnsignedWord
  ScalarAccessBoardExactPmaFpFromIntDoubleLong ScalarAccessFpSignDecode ScalarAccessFpSignEncoding
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBaseAluSchedule
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaFetchCoherence SailMacroOutcome.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_fp_from_int_from_matched_fetch_with_controls `{fops : FloatOps}
    sys h s step_no (fmt : FpWidth) (ifmt : FpIntFmt) (rm_in : ST.rounding_mode)
    (rm : RoundingMode) (rd : freg_id) (rs1 : reg_id) tlb ic txns fetched t_fetch :
  let raw := encode_fp_i2f fmt ifmt rm_in rd rs1 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let ins := scalar_exact_fp_from_int_instruction fmt ifmt rm_in rd rs1 in
  let h_read := set_icache (set_tlb h tlb) ic in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  resolve_rm (Sail.encdec_rounding_mode_forwards rm_in) (csr_fcsr (hart_csr h)) = Some rm ->
  scalar_exact_fp_from_int_compatible h fmt ifmt rm_in rd rs1 ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  exists flags value final trace,
    let h_write := scalar_fp_binary_source_body h_read rd value flags in
    let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
    eval_fp_from_int_instr h_read ins = Some (flags, value) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) h_final (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true)
      s (board_memory sys) false final (board_memory sys) trace /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros raw irqs mtime sampled ins h_read Hboundary Hwait Hnone Hfs Hrm Hcompatible Hmatch Htrace.
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  unfold raw in Hsource. rewrite vm_decode_fp_i2f in Hsource.
  apply (scalar_exact_board_fp_accrue_result_macro_from_fetch_with_controls 0x80000000 sys h s step_no
    eval_fp_from_int_instr raw ins (scalar_fp_i2f_sail_instr fmt ifmt rm_in rd rs1)
    rd tlb ic txns Hboundary Hwait Hnone); [| | |exact Htrace].
  - intros sampled_regs Hsample _ _ Hsample_misa.
    pose proof (R_hart_frame_tlb h sampled_regs fetched Hsample Hframe) as Hfetched.
    pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
    assert (Hfetched_misa : ST.register_lookup sail_r_misa fetched = rva20s64_misa).
    { exact (eq_trans (Hframe sail_r_misa ltac:(discriminate)) (eq_trans Hsample_misa Hmisa)). }
    assert (HF :
      @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg fetched)) ('b"1") = true).
    { change (@eq_vec 1 (Sail._get_Misa_F (ST.register_lookup sail_r_misa fetched)) ('b"1") = true).
      rewrite Hfetched_misa. reflexivity. }
    assert (HD :
      @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg fetched)) ('b"1") = true).
    { change (@eq_vec 1 (Sail._get_Misa_D (ST.register_lookup sail_r_misa fetched)) ('b"1") = true).
      rewrite Hfetched_misa. reflexivity. }
    destruct (scalar_fp_sign_guard_runs reject_effects h fetched fmt
      Hfetched Hfs HF (fun _ => HD)) as (tg & Hguard).
    assert (Hdecoded : scalar_exact_fp_from_int_decoded fetched fmt ifmt rm_in rd rs1).
    { destruct fmt.
      - destruct ifmt.
        + exact (sail_decode_fp_i2f_s_w_from_guard reject_effects fetched rm_in rd rs1 tg Hguard).
        + exact (sail_decode_fp_i2f_s_wu_from_guard reject_effects fetched rm_in rd rs1 tg Hguard).
        + exact (sail_decode_fp_i2f_s_long_from_guard reject_effects fetched false rm_in rd rs1 tg Hguard).
        + exact (sail_decode_fp_i2f_s_long_from_guard reject_effects fetched true rm_in rd rs1 tg Hguard).
      - destruct ifmt.
        + unfold scalar_fp_sign_guard, ST.Defs.and_boolM in Hguard.
          destruct (sail_run_bind_decompose _ _ _ _ _ _ _ Hguard)
            as (enabled & middle & prefix & tail & Hdouble & Htail & _).
          destruct enabled; cbn beta iota in Htail; inversion Htail; subst.
          exact (sail_decode_fp_i2f_d_w_from_guard reject_effects fetched rm_in rd rs1 prefix Hdouble).
        + unfold scalar_fp_sign_guard, ST.Defs.and_boolM in Hguard.
          destruct (sail_run_bind_decompose _ _ _ _ _ _ _ Hguard)
            as (enabled & middle & prefix & tail & Hdouble & Htail & _).
          destruct enabled; cbn beta iota in Htail; inversion Htail; subst.
          exact (sail_decode_fp_i2f_d_wu_from_guard reject_effects fetched rm_in rd rs1 prefix Hdouble).
        + exact (sail_decode_fp_i2f_d_long_from_guard reject_effects fetched false rm_in rd rs1 tg Hguard).
        + exact (sail_decode_fp_i2f_d_long_from_guard reject_effects fetched true rm_in rd rs1 tg Hguard). }
    destruct Hdecoded as (td & Hdecoded).
    split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, t_fetch, td. exact (conj Hfetch (conj Hcache (conj Hframe Hdecoded))).
  - intros body Hbody.
    destruct (scalar_sail_fp_i2f_state_agrees reject_effects h_read body fmt ifmt rm_in rm
      rd rs1 Hbody Hrm) as (flags & value & trace & Heval & Hexecute & Hrelated).
    assert (Hread_compatible : @eval_fp_from_int_instr fops h_read ins =
        @eval_fp_from_int_instr SailFloatOps h_read ins).
    { unfold scalar_exact_fp_from_int_compatible in Hcompatible.
      unfold h_read, ins, scalar_exact_fp_from_int_instruction.
      unfold scalar_exact_fp_from_int_instruction in Hcompatible.
      destruct fmt, ifmt; exact Hcompatible. }
    exists flags, value, trace. split.
    + exact (eq_trans Hread_compatible Heval).
    + exact (conj Hexecute Hrelated).
  - intros flags value Hf Heval.
    unfold scalar_fp_binary_source_body.
    eapply StepUsing_FP_WriteFreg with (ins := ins);
      [exact Hwait | exact Hnone | exact Hf | exact Hfs | reflexivity |].
    right. exact Heval.
Qed.

Definition scalar_exact_board_observed_fp_from_int_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fmt ifmt rm_in rm rd rs1,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = encode_fp_i2f fmt ifmt rm_in rd rs1 /\
      resolve_rm (Sail.encdec_rounding_mode_forwards rm_in)
        (ST.register_lookup (ST.R_bitvector_32 ST.fcsr) s) = Some rm.

Theorem scalar_exact_board_observed_fp_from_int_outcome_matcher
    initial_ram disk sectors :
  @scalar_exact_board_ram_outcome_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_fp_from_int_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & Hfs & Hadmit) Hrun.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  destruct (Hadmit waiting final final_mem trace Hrun)
    as (info & fmt & ifmt & rm_in & rm & rd & rs1 & Htyped & Hcompressed & Hbits & Hrm).
  pose proof (R_hart_fcsr _ _ Hhart) as Hfcsr. unfold R_fcsr in Hfcsr.
  rewrite Hfcsr in Hrm.
  rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  pose proof (scalar_exact_board_active_success_observes_retirement
    (input_step_no i) s (board_memory sys) waiting trace info Htyped) as Hretired.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite <- Hactive in Htyped.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info
    (encode_fp_i2f fmt ifmt rm_in rd rs1) Hinvariant Hfixed Hretired Htyped Hcompressed Hbits)
    as (Hwait & txns & tlb & ic & fetched & t_fetch & Hmatch & Hsafe).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace Hboundary Hwait Hfixed Hretired) as Hnone.
  assert (Hcompat : @scalar_exact_fp_from_int_compatible SailFloatOps h fmt ifmt rm_in rd rs1)
    by reflexivity.
  destruct (scalar_exact_board_fp_from_int_from_matched_fetch_with_controls
    sys h s (input_step_no i) fmt ifmt rm_in rm rd rs1 tlb ic txns fetched t_fetch
    Hboundary Hwait Hnone Hfs Hrm Hcompat Hmatch Hsafe)
    as (flags & value & paired & paired_trace & _ & Hlabel & Hpaired & Hobserve & Hclocked & Hexact & Hcontrols).
  set (h' := set_sbuf (retire_to
    (scalar_fp_binary_source_body (set_icache (set_tlb h tlb) ic) rd value flags)
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hpaired)
    as (-> & -> & -> & ->).
  exists sys', h', (mkHartMacroObservation HRetired txns).
  split; [reflexivity|]. constructor.
  - exact Hlabel.
  - now rewrite Hexit.
  - exact Hclocked.
  - split.
    + destruct Hclocked as [[Hpath _ _] _].
      eapply rt_trans; [exact Hreach|].
      now apply scalar_exact_board_silent_steps_reachable.
    + split; [|exact Hexact].
      destruct Hmatch as (Hsource & Hbus & _).
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
      apply (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
        (sys_ram sys) txns 4 (encode_fp_i2f fmt ifmt rm_in rd rs1)
        (decode32 (encode_fp_i2f fmt ifmt rm_in rd rs1)) tlb ic
        (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus)).
  - exact Hcontrols.
Qed.
