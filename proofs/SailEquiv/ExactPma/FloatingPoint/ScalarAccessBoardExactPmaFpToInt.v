(** * Exact-PMA replay of FCVT.W.S with accrued flags and integer writeback *)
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
  BoundaryOutcomeAgreement ScalarAccessFpCompareState ScalarAccessFpCvtF2I
  ScalarAccessFpCvtF2IEncoding ScalarAccessFpCvtF2IDecodePrefix ScalarAccessFpCvtF2IState
  ScalarAccessFpSignEncoding
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaFpCompare.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_fp_to_int_instruction rm_in rd rs1 :=
  I_FCvtFToI Fp32 FmtI32 (Sail.encdec_rounding_mode_forwards rm_in) rd rs1.

(** Only the arithmetic result and flags for this instruction need to
    agree with SailFloatOps. The default Sail instance discharges this by
    reflexivity. Allowing a different FloatOps instance keeps the common
    replay invariant independent of the arithmetic backend. *)
Definition scalar_exact_fp_to_int_compatible `{fops : FloatOps} h rm_in rd rs1 : Prop :=
  let ins := scalar_exact_fp_to_int_instruction rm_in rd rs1 in
  @eval_fp_to_int_instr fops h ins = @eval_fp_to_int_instr SailFloatOps h ins.

Theorem scalar_exact_board_fp_to_int_from_matched_fetch `{fops : FloatOps}
    sys h s step_no (rm_in : ST.rounding_mode)
    (rm : RoundingMode) (rd : reg_id) (rs1 : freg_id) tlb ic txns fetched t_fetch :
  let raw := encode_fp_f2i Fp32 FmtI32 rm_in rd rs1 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let ins := scalar_exact_fp_to_int_instruction rm_in rd rs1 in
  let h_read := set_icache (set_tlb h tlb) ic in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  resolve_rm (Sail.encdec_rounding_mode_forwards rm_in) (csr_fcsr (hart_csr h)) = Some rm ->
  scalar_exact_fp_to_int_compatible h rm_in rd rs1 ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  exists flags value final trace,
    let h_write := scalar_fp_compare_source_body h_read rd value flags in
    let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
    eval_fp_to_int_instr h_read ins = Some (flags, value) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) h_final (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true)
      s (board_memory sys) false final (board_memory sys) trace /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final.
Proof.
  intros raw irqs mtime sampled ins h_read Hboundary Hwait Hnone Hfs Hrm Hcompatible Hmatch Htrace.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  unfold raw in Hsource. rewrite vm_decode_fp_f2i in Hsource.
  apply (scalar_exact_board_fp_accrue_xreg_macro_from_fetch 0x80000000 sys h s step_no
    eval_fp_to_int_instr raw ins (scalar_fp_f2i_s_sail_instr FmtI32 rd rs1 rm_in)
    rd tlb ic txns Hboundary Hwait Hnone); [| | |exact Htrace].
  - intros sampled_regs Hsample _ _ Hsample_misa.
    pose proof (R_hart_frame_tlb h sampled_regs fetched Hsample Hframe) as Hfetched.
    assert (Hfetched_misa : ST.register_lookup sail_r_misa fetched = rva20s64_misa).
    { exact (eq_trans (Hframe sail_r_misa ltac:(discriminate)) (eq_trans Hsample_misa Hmisa)). }
    assert (HF :
      @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg fetched)) ('b"1") = true).
    { change (@eq_vec 1 (Sail._get_Misa_F (ST.register_lookup sail_r_misa fetched)) ('b"1") = true).
      rewrite Hfetched_misa. reflexivity. }
    destruct (scalar_fp_sign_guard_runs reject_effects h fetched Fp32
      Hfetched Hfs HF ltac:(intro Hwidth; discriminate Hwidth)) as (t_guard & Hguard).
    destruct (sail_decode_fp_f2i_w_s_from_guard reject_effects fetched rm_in rd rs1
      t_guard Hguard) as (td & Hdecoded).
    split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, t_fetch, td. exact (conj Hfetch (conj Hcache (conj Hframe Hdecoded))).
  - intros body Hbody.
    destruct (scalar_sail_fp_f2i_state_agrees reject_effects h_read body Fp32 FmtI32 rm_in rm
      rd rs1 Hbody Hrm) as (flags & value & trace & _ & Hexecute & Heval & Hrelated).
    assert (Hread_compatible : @eval_fp_to_int_instr fops h_read ins =
        @eval_fp_to_int_instr SailFloatOps h_read ins).
    { exact Hcompatible. }
    exists flags, value, trace. split.
    + exact (eq_trans Hread_compatible Heval).
    + exact (conj Hexecute Hrelated).
  - intros flags value Hf Heval.
    unfold scalar_fp_compare_source_body.
    eapply StepUsing_FP_WriteXreg with (ins := ins);
      [exact Hwait | exact Hnone | exact Hf | exact Hfs | reflexivity | exact Heval].
Qed.

Section Replay.
Context `{fops : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_fp_to_int_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  negb (bool_decide (bv_unsigned
    (bv_extract 13 2 (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists rm_in rm rd rs1 fetched trace,
    resolve_rm (Sail.encdec_rounding_mode_forwards rm_in)
      (ST.register_lookup (ST.R_bitvector_32 ST.fcsr) s) = Some rm /\
    (forall sys h, related sys h s -> mem = board_memory sys ->
      scalar_exact_fp_to_int_compatible h rm_in rd rs1) /\
    sail_run handle (Sail.fetch tt)
      (sampled, mem) (ST.F_Base (encode_fp_f2i Fp32 FmtI32 rm_in rd rs1)) (fetched, mem) trace).

Theorem scalar_exact_board_fp_to_int_round i sys h s :
  related sys h s ->
  scalar_exact_board_fp_to_int_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (_ & _ & Hactive & Hfs & Hdispatch & rm_in & rm & rd & rs1
      & fetched & t_fetch & Hrm & Hcompatible & Hactual).
  specialize (Hcompatible sys h Hrelated eq_refl).
  destruct Hrelated as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hwait : hart_wait h = false) by exact (proj2 (proj2 (R_hart_wait h s Hhart)) Hactive).
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  pose proof (R_hart_fcsr _ _ Hhart) as Hfcsr. unfold R_fcsr in Hfcsr.
  rewrite Hfcsr in Hrm.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s (encode_fp_f2i Fp32 FmtI32 rm_in rd rs1)
    fetched t_fetch Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  destruct (scalar_exact_board_fp_to_int_from_matched_fetch sys h s (input_step_no i)
    rm_in rm rd rs1 tlb ic txns fetched t_fetch
    Hboundary Hwait Hnone Hfs Hrm Hcompatible Hmatch Htrace)
    as (flags & value & final & trace & _ & _ & Hrun & _ & Hclocked & Hexact).
  set (h' := set_sbuf (retire_to
    (scalar_fp_compare_source_body (set_icache (set_tlb h tlb) ic) rd value flags)
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  destruct Hclocked as [[Hsource _ _] _].
  exists sys', h', final, trace. split; [exact Hsource|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', scalar_fp_compare_source_body, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
Qed.

End Replay.
