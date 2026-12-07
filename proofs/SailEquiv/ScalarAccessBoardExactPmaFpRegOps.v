(** * Exact-PMA replay of floating-register moves and sign injection *)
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
  BoundaryOutcomeAgreement ScalarAccessFpMoveEncoding ScalarAccessFpMoveDecode ScalarAccessFpMoveState
  ScalarAccessFpSignEncoding ScalarAccessFpSignDecode ScalarAccessFpSignState ScalarAccessFpBinaryState
  ScalarAccessBoardDispatchFpSign ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaFpWrite ScalarAccessBoardControls.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Inductive ExactFpRegOp :=
| ExactFpMoveFromInt (fmt : FpWidth) (rs1 : reg_id)
| ExactFpSign (fmt : FpWidth) (op : FpSgnjOp) (rs1 rs2 : freg_id).

Definition encode_exact_fp_reg (instruction : ExactFpRegOp) (rd : freg_id) : word32 :=
  match instruction with
  | ExactFpMoveFromInt fmt rs1 => encode_fp_move fmt true rd rs1
  | ExactFpSign fmt op rs1 rs2 => encode_fp_sign fmt op rd rs1 rs2
  end.

Definition vm_exact_fp_reg (instruction : ExactFpRegOp) (rd : freg_id) : Instr :=
  match instruction with
  | ExactFpMoveFromInt fmt rs1 => I_FMvXToF fmt rd rs1
  | ExactFpSign fmt op rs1 rs2 => I_FSgnj fmt op rd rs1 rs2
  end.

Definition sail_exact_fp_reg (instruction : ExactFpRegOp) (rd : freg_id) : ST.instruction :=
  match instruction with
  | ExactFpMoveFromInt fmt rs1 => scalar_fp_move_from_x_sail_instr fmt rd rs1
  | ExactFpSign fmt op rs1 rs2 => scalar_fp_sign_instr fmt op rd rs1 rs2
  end.

Local Definition evaluate_exact_fp_reg `{FloatOps} (instruction : ExactFpRegOp) :
    HartState -> Instr -> option (fp_flags * word64) :=
  match instruction with
  | ExactFpMoveFromInt _ _ => eval_fp_from_int_instr
  | ExactFpSign _ _ _ _ => eval_fp_arith_instr
  end.

Local Lemma scalar_exact_fp_reg_decoded h s instruction rd :
  R_hart h s ->
  fp_enabled (hart_csr h) = true ->
  ST.register_lookup sail_r_misa s = rva20s64_misa ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.ext_decode (encode_exact_fp_reg instruction rd))
    s (sail_exact_fp_reg instruction rd) s trace.
Proof.
  intros Hhart Hfs Hmisa.
  assert (HF :
    @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true).
  { change (@eq_vec 1 (Sail._get_Misa_F (ST.register_lookup sail_r_misa s)) ('b"1") = true).
    rewrite Hmisa. reflexivity. }
  assert (HD :
    @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true).
  { change (@eq_vec 1 (Sail._get_Misa_D (ST.register_lookup sail_r_misa s)) ('b"1") = true).
    rewrite Hmisa. reflexivity. }
  destruct instruction as [fmt rs1 | fmt op rs1 rs2].
  - exact (sail_decode_fp_move_agrees reject_effects h s fmt true rd rs1 Hhart Hfs HF (fun _ => HD)).
  - exact (sail_decode_fp_sign_agrees reject_effects h s fmt op rd rs1 rs2 Hhart Hfs HF (fun _ => HD)).
Qed.

Theorem scalar_exact_board_fp_reg_from_matched_fetch_with_controls `{FloatOps}
    sys h s step_no (instruction : ExactFpRegOp) (rd : freg_id) tlb ic txns fetched t_fetch :
  let raw := encode_exact_fp_reg instruction rd in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let h_read := set_icache (set_tlb h tlb) ic in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  exists flags value final trace,
    let h_write := scalar_fp_binary_source_body h_read rd value flags in
    let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
    evaluate_exact_fp_reg instruction h_read (vm_exact_fp_reg instruction rd) = Some (flags, value) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) h_final (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true)
      s (board_memory sys) false final (board_memory sys) trace /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros raw irqs mtime sampled h_read Hboundary Hwait Hnone Hfs Hmatch Htrace.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  assert (Hsource_decode : decode32 raw = Some (vm_exact_fp_reg instruction rd)).
  { unfold raw. destruct instruction; [apply vm_decode_fp_move | apply vm_decode_fp_sign]. }
  rewrite Hsource_decode in Hsource.
  apply (scalar_exact_board_fp_accrue_result_macro_from_fetch_with_controls 0x80000000 sys h s step_no
    (evaluate_exact_fp_reg instruction) raw (vm_exact_fp_reg instruction rd)
    (sail_exact_fp_reg instruction rd) rd tlb ic txns Hboundary Hwait Hnone); [| | |exact Htrace].
  - intros sampled_regs Hsample _ _ Hsample_misa.
    pose proof (R_hart_frame_tlb h sampled_regs fetched Hsample Hframe) as Hfetched.
    assert (Hfetched_misa : ST.register_lookup sail_r_misa fetched = rva20s64_misa).
    { exact (eq_trans (Hframe sail_r_misa ltac:(discriminate)) (eq_trans Hsample_misa Hmisa)). }
    destruct (scalar_exact_fp_reg_decoded h fetched instruction rd Hfetched Hfs Hfetched_misa)
      as (td & Hdecoded).
    split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, t_fetch, td. exact (conj Hfetch (conj Hcache (conj Hframe Hdecoded))).
  - intros body Hbody.
    destruct instruction as [fmt rs1 | fmt op rs1 rs2].
    + destruct (sail_scalar_fp_move_from_x_body_agrees reject_effects h_read body fmt rd rs1 Hbody)
        as (value & trace & Heval & Hexecute & Hrelated).
      exists fflag_NONE, value, trace. split.
      * destruct fmt; exact Heval.
      * exact (conj Hexecute Hrelated).
    + destruct (ScalarAccessBoardDispatchFpSign.scalar_fp_sign_accrue_body_agrees
        h_read body fmt op rd rs1 rs2 Hbody) as (flags & value & trace & Heval & Hexecute & Hrelated).
      exists flags, value, trace. split.
      * destruct fmt; exact Heval.
      * exact (conj Hexecute Hrelated).
  - intros flags value Hf Heval. unfold scalar_fp_binary_source_body.
    eapply StepUsing_FP_WriteFreg with (ins := vm_exact_fp_reg instruction rd);
      [exact Hwait | exact Hnone | exact Hf | exact Hfs | destruct instruction; reflexivity |].
    destruct instruction as [fmt rs1 | fmt op rs1 rs2].
    + right. destruct fmt; exact Heval.
    + left. destruct fmt; exact Heval.
Qed.

Theorem scalar_exact_board_fp_reg_from_matched_fetch `{FloatOps}
    sys h s step_no (instruction : ExactFpRegOp) (rd : freg_id) tlb ic txns fetched t_fetch :
  let raw := encode_exact_fp_reg instruction rd in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let h_read := set_icache (set_tlb h tlb) ic in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  exists flags value final trace,
    let h_write := scalar_fp_binary_source_body h_read rd value flags in
    let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
    evaluate_exact_fp_reg instruction h_read (vm_exact_fp_reg instruction rd) = Some (flags, value) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) h_final (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true)
      s (board_memory sys) false final (board_memory sys) trace /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final.
Proof.
  intros raw irqs mtime sampled h_read Hboundary Hwait Hnone Hfs Hmatch Htrace.
  destruct (scalar_exact_board_fp_reg_from_matched_fetch_with_controls
    sys h s step_no instruction rd tlb ic txns fetched t_fetch
    Hboundary Hwait Hnone Hfs Hmatch Htrace)
    as (flags & value & final & trace & Heval & Hlabel & Hrun & Hobserve & Hclock & Hexact & _).
  exists flags, value, final, trace.
  exact (conj Heval (conj Hlabel (conj Hrun (conj Hobserve (conj Hclock Hexact))))).
Qed.

Definition scalar_exact_board_fp_reg_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  negb (bool_decide (bv_unsigned
    (bv_extract 13 2 (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s)) = 0)) = true /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists instruction rd fetched trace,
    sail_run handle (Sail.fetch tt)
      (sampled, mem) (ST.F_Base (encode_exact_fp_reg instruction rd)) (fetched, mem) trace).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_fp_reg_round i sys h s :
  related sys h s ->
  scalar_exact_board_fp_reg_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hfs & Hdispatch & instruction & rd & fetched & t_fetch & Hactual).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hwait : hart_wait h = false) by exact (proj2 (proj2 (R_hart_wait h s Hhart)) Hactive).
  rewrite (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hhart)) in Hfs.
  change (fp_enabled (hart_csr h) = true) in Hfs.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s (encode_exact_fp_reg instruction rd)
    fetched t_fetch Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  destruct (scalar_exact_board_fp_reg_from_matched_fetch sys h s (input_step_no i)
    instruction rd tlb ic txns fetched t_fetch Hboundary Hwait Hnone Hfs Hmatch Htrace)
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
