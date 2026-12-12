(** * Exact-PMA replay of single- and double-precision FMIN and FMAX *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull FenceEquiv MacroSchedule ICacheBoundary SeqMacroOutcome
  BoundaryOutcomeAgreement ScalarAccessFpMinMaxEncoding ScalarAccessFpMinMaxDecode
  ScalarAccessFpMinMaxState ScalarAccessFpBinaryState
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaFpWrite.
From RocqVMProofs.SailEquiv Require SailPostlude.

From Stdlib Require Import Lia.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls SailRunDeterminism
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaBaseAluSchedule
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaRetiredBaseFetch
  ScalarAccessBoardExactPmaFetchCoherence SailMacroOutcome.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_fp_minmax_instruction fmt op rd rs1 rs2 :=
  I_FMinMax fmt op rd rs1 rs2.

(** Only the arithmetic result and flags for this instruction need to
    agree with SailFloatOps. The default Sail instance discharges this by
    reflexivity. Allowing a different FloatOps instance keeps the common
    replay invariant independent of the arithmetic backend. *)
Definition scalar_exact_fp_minmax_compatible `{fops : FloatOps} h fmt op rd rs1 rs2 : Prop :=
  let ins := scalar_exact_fp_minmax_instruction fmt op rd rs1 rs2 in
  @eval_fp_arith_instr fops h ins = @eval_fp_arith_instr SailFloatOps h ins.

Theorem scalar_exact_board_fp_minmax_from_matched_fetch_with_controls `{fops : FloatOps}
    sys h s step_no (fmt : FpWidth) (op : FpMinMaxOp)
    (rd rs1 rs2 : freg_id) tlb ic txns fetched t_fetch :
  let raw := encode_fp_minmax fmt op rd rs1 rs2 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let ins := scalar_exact_fp_minmax_instruction fmt op rd rs1 rs2 in
  let h_read := set_icache (set_tlb h tlb) ic in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  scalar_exact_fp_minmax_compatible h fmt op rd rs1 rs2 ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  exists flags value final trace,
    let h_write := scalar_fp_binary_source_body h_read rd value flags in
    let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
    eval_fp_arith_instr h_read ins = Some (flags, value) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) h_final (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true)
      s (board_memory sys) false final (board_memory sys) trace /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros raw irqs mtime sampled ins h_read Hboundary Hwait Hnone Hfs Hcompatible Hmatch Htrace.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  unfold raw in Hsource. rewrite vm_decode_fp_minmax in Hsource.
  apply (scalar_exact_board_fp_accrue_result_macro_from_fetch_with_controls 0x80000000 sys h s step_no
    eval_fp_arith_instr raw ins (scalar_fp_minmax_sail_instr fmt op rd rs1 rs2)
    rd tlb ic txns Hboundary Hwait Hnone); [| | |exact Htrace].
  - intros sampled_regs Hsample _ _ Hsample_misa.
    pose proof (R_hart_frame_tlb h sampled_regs fetched Hsample Hframe) as Hfetched.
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
    destruct (sail_decode_fp_minmax_agrees reject_effects h fetched fmt op rd rs1 rs2
      Hfetched Hfs HF (fun _ => HD)) as (td & Hdecoded).
    split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, t_fetch, td. exact (conj Hfetch (conj Hcache (conj Hframe Hdecoded))).
  - intros body Hbody.
    destruct (sail_scalar_fp_minmax_body_agrees reject_effects h_read body fmt op
      rd rs1 rs2 Hbody) as (flags & value & trace & Heval & Hexecute & Hrelated).
    assert (Hread_compatible : @eval_fp_arith_instr fops h_read ins =
        @eval_fp_arith_instr SailFloatOps h_read ins).
    { unfold scalar_exact_fp_minmax_compatible in Hcompatible.
      unfold h_read, ins, scalar_exact_fp_minmax_instruction.
      unfold scalar_exact_fp_minmax_instruction in Hcompatible.
      destruct fmt, op; exact Hcompatible. }
    exists flags, value, trace. split.
    + exact (eq_trans Hread_compatible Heval).
    + exact (conj Hexecute Hrelated).
  - intros flags value Hf Heval.
    assert (Heval_old : eval_fp_arith_instr h ins = Some (flags, value)).
    { unfold ins, scalar_exact_fp_minmax_instruction.
      unfold h_read, ins, scalar_exact_fp_minmax_instruction in Heval.
      destruct fmt, op; exact Heval. }
    unfold scalar_fp_binary_source_body.
    eapply StepUsing_FP_WriteFreg with (ins := ins);
      [exact Hwait | exact Hnone | exact Hf | exact Hfs | reflexivity |].
    exact (or_introl Heval_old).
Qed.

Definition scalar_exact_board_observed_fp_minmax_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  negb (bool_decide (bv_unsigned (bv_extract 13 2
    (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info fmt op rd rs1 rs2,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i)
        (ST.HART_ACTIVE tt) s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = encode_fp_minmax fmt op rd rs1 rs2.

Theorem scalar_exact_board_observed_fp_minmax_outcome_matcher
    initial_ram disk sectors :
  @scalar_exact_board_ram_outcome_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_observed_fp_minmax_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant _ (Hexit & Htick & Hfs & Hadmit) Hrun.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  destruct (Hadmit waiting final final_mem trace Hrun)
    as (info & fmt & op & rd & rs1 & rs2 & Htyped & Hcompressed & Hbits).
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
    (encode_fp_minmax fmt op rd rs1 rs2) Hinvariant Hfixed Hretired Htyped Hcompressed Hbits)
    as (Hwait & txns & tlb & ic & fetched & t_fetch & Hmatch & Hsafe).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s (input_step_no i)
    waiting final final_mem trace Hboundary Hwait Hfixed Hretired) as Hnone.
  assert (Hcompat : @scalar_exact_fp_minmax_compatible SailFloatOps h fmt op rd rs1 rs2)
    by reflexivity.
  destruct (scalar_exact_board_fp_minmax_from_matched_fetch_with_controls
    sys h s (input_step_no i) fmt op rd rs1 rs2 tlb ic txns fetched t_fetch
    Hboundary Hwait Hnone Hfs Hcompat Hmatch Hsafe)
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
        (sys_ram sys) txns 4 (encode_fp_minmax fmt op rd rs1 rs2)
        (decode32 (encode_fp_minmax fmt op rd rs1 rs2)) tlb ic
        (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus)).
  - exact Hcontrols.
Qed.
