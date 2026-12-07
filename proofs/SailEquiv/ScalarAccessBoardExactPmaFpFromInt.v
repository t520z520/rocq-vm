(** * Exact-PMA replay of certified integer-to-floating-point conversions *)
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
  BoundaryOutcomeAgreement ScalarAccessFpBinaryState
  ScalarAccessFpCvtToFEncoding ScalarAccessFpCvtToFState
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaFpWrite.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_fp_from_int_instruction fmt ifmt rm_in rd rs1 :=
  I_FCvtIToF fmt ifmt (Sail.encdec_rounding_mode_forwards rm_in) rd rs1.

(** The generated decoder must return the I2F instruction from the
    actual sampled fetch's register state and leave that state intact. *)
Definition scalar_exact_fp_from_int_decoded fetched fmt ifmt rm_in rd rs1 : Prop :=
  exists trace, sail_run (with_registers reject_effects)
    (Sail.ext_decode (encode_fp_i2f fmt ifmt rm_in rd rs1))
    fetched (scalar_fp_i2f_sail_instr fmt ifmt rm_in rd rs1) fetched trace.

(** Only the arithmetic result and flags for this instruction need to
    agree with SailFloatOps. The default Sail instance discharges this by
    reflexivity. Allowing a different FloatOps instance keeps the common
    replay invariant independent of the arithmetic backend. *)
Definition scalar_exact_fp_from_int_compatible `{fops : FloatOps} h fmt ifmt rm_in rd rs1 : Prop :=
  let ins := scalar_exact_fp_from_int_instruction fmt ifmt rm_in rd rs1 in
  @eval_fp_from_int_instr fops h ins = @eval_fp_from_int_instr SailFloatOps h ins.

Theorem scalar_exact_board_fp_from_int_from_matched_fetch `{fops : FloatOps}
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
  scalar_exact_fp_from_int_decoded fetched fmt ifmt rm_in rd rs1 ->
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
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final.
Proof.
  intros raw irqs mtime sampled ins h_read Hboundary Hwait Hnone Hfs Hrm Hcompatible Hmatch Hdecoded Htrace.
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  unfold raw in Hsource. rewrite vm_decode_fp_i2f in Hsource.
  apply (scalar_exact_board_fp_accrue_result_macro_from_fetch 0x80000000 sys h s step_no
    eval_fp_from_int_instr raw ins (scalar_fp_i2f_sail_instr fmt ifmt rm_in rd rs1)
    rd tlb ic txns Hboundary Hwait Hnone); [| | |exact Htrace].
  - intros sampled_regs _ _ _ _.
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

Section Replay.
Context `{fops : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_fp_from_int_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  negb (bool_decide (bv_unsigned
    (bv_extract 13 2 (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists fmt ifmt rm_in rm rd rs1 fetched trace,
    resolve_rm (Sail.encdec_rounding_mode_forwards rm_in)
      (ST.register_lookup (ST.R_bitvector_32 ST.fcsr) s) = Some rm /\
    (forall sys h, related sys h s -> mem = board_memory sys ->
      scalar_exact_fp_from_int_compatible h fmt ifmt rm_in rd rs1) /\
    scalar_exact_fp_from_int_decoded fetched fmt ifmt rm_in rd rs1 /\
    sail_run handle (Sail.fetch tt)
      (sampled, mem) (ST.F_Base (encode_fp_i2f fmt ifmt rm_in rd rs1)) (fetched, mem) trace).

Theorem scalar_exact_board_fp_from_int_round i sys h s :
  related sys h s ->
  scalar_exact_board_fp_from_int_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (_ & _ & Hactive & Hfs & Hdispatch & fmt & ifmt & rm_in & rm & rd & rs1
      & fetched & t_fetch & Hrm & Hcompatible & Hdecoded & Hactual).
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
  destruct (scalar_exact_board_actual_base_fetch_match sys h s (encode_fp_i2f fmt ifmt rm_in rd rs1)
    fetched t_fetch Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  destruct (scalar_exact_board_fp_from_int_from_matched_fetch sys h s (input_step_no i)
    fmt ifmt rm_in rm rd rs1 tlb ic txns fetched t_fetch
    Hboundary Hwait Hnone Hfs Hrm Hcompatible Hmatch Hdecoded Htrace)
    as (flags & value & final & trace & _ & _ & Hrun & _ & Hclocked & Hexact).
  set (h' := set_sbuf (retire_to
    (scalar_fp_binary_source_body (set_icache (set_tlb h tlb) ic) rd value flags)
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  destruct Hclocked as [[Hsource _ _] _].
  exists sys', h', final, trace. split; [exact Hsource|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    exact Hicache.
Qed.

End Replay.

Local Definition fcvt_s_w_fixture_state :=
  ST.register_set SailPostlude.sail_priv_reg ST.Machine
    (ST.register_set (ST.R_bitvector_64 ST.mstatus) (Z_to_bv 64 0x2000)
      (ST.register_set sail_r_misa rva20s64_misa ST.init_regstate)).

Local Definition fcvt_s_w_fixture_raw :=
  encode_fp_i2f Fp32 FmtI32 ST.RM_RNE (Z_to_bv 5 0) (Z_to_bv 5 0).

Local Definition fcvt_s_w_fixture_run :=
  run_sail 32 (with_registers reject_effects) (Sail.ext_decode fcvt_s_w_fixture_raw)
    fcvt_s_w_fixture_state.

Local Definition fcvt_s_w_fixture_trace :=
  match fcvt_s_w_fixture_run with inl (_, _, trace) => trace | inr _ => [] end.

Lemma scalar_exact_fp_from_int_fcvt_s_w_fixture :
  scalar_exact_fp_from_int_decoded fcvt_s_w_fixture_state Fp32 FmtI32 ST.RM_RNE
    (Z_to_bv 5 0) (Z_to_bv 5 0).
Proof.
  exists fcvt_s_w_fixture_trace.
  eapply run_sail_sound with (fuel := 32%nat).
  change (fcvt_s_w_fixture_run =
    inl (scalar_fp_i2f_sail_instr Fp32 FmtI32 ST.RM_RNE (Z_to_bv 5 0) (Z_to_bv 5 0),
      fcvt_s_w_fixture_state, fcvt_s_w_fixture_trace)).
  vm_compute.
  repeat first [solve [reflexivity | apply bv_eq; reflexivity] | progress f_equal].
Qed.
