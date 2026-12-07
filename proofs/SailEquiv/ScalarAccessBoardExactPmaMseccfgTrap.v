(** * Machine CSRRW to the unimplemented mseccfg CSR traps on the exact board *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull ActiveOpImm ScalarAccessActiveLoad ScalarAccessPmaRangeComposition
  MacroSchedule ICacheBoundary CsrComposition PCBridge
  ScalarAccessSourceBoardMacro ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaIllegal
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardMachinePmmCsrExecute ScalarAccessBoardMachinePmmSourceCsrReject
  ScalarAccessBoardMachinePmmCsrDecode.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition mseccfg_address : csr_addr := Z_to_bv 12 0x747.
Local Definition mseccfg_csrrw_word rs1 rd :=
  encode_csr_reg mseccfg_address rs1 rd ST.CSRRW.

Definition scalar_exact_board_csrrw_mseccfg_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  ST.register_lookup sail_priv_reg s = ST.Machine /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists rs1 rd fetched trace, sail_run handle (Sail.fetch tt)
    (sampled, mem) (ST.F_Base (mseccfg_csrrw_word rs1 rd)) (fetched, mem) trace).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_csrrw_mseccfg_round i sys h s :
  related sys h s ->
  scalar_exact_board_csrrw_mseccfg_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hmachine & Hdispatch & rs1 & rd & fetched & tf & Hactual).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hwait : hart_wait h = false) by exact (proj2 (proj2 (R_hart_wait h s Hhart)) Hactive).
  assert (Hmachine_priv : hart_priv h = PrivM).
  { pose proof (R_hart_privilege _ _ Hhart) as Hpriv.
    unfold R_privilege in Hpriv.
    change (ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine) in Hmachine.
    rewrite Hmachine in Hpriv. destruct (hart_priv h); try discriminate; reflexivity. }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hpmp & Haligned & Hepc & Hsd & Hstatus & Hvec & _).
  set (raw := mseccfg_csrrw_word rs1 rd).
  set (source := I_CSRReg CsrRW rd rs1 mseccfg_address).
  set (target := ST.CSRReg (mseccfg_address, ST.Regidx rs1, ST.Regidx rd, ST.CSRRW)).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw
    fetched tf Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  destruct (decode_mseccfg_csrrw_register_agrees rs1 rd) as [Hvm Hsail].
  change (decode32 raw = Some source) in Hvm.
  change (Sail.ext_decode raw = ST.returnM target) in Hsail.
  rewrite Hvm in Hmatch.
  pose proof (Hvec (exception_code ExcIllegalInstr)) as Htrap_vec.
  set (sampled := sample_retirement_state (sail_mip_before_callback s)).
  set (body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (raw_outcome := HTrap false (exception_code ExcIllegalInstr) (zext64 raw)).
  set (h' := apply_trap h_read false (exception_code ExcIllegalInstr) (zext64 raw)).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  assert (Hactive_opcode : forall td,
    R_hart h_read body ->
    ST.register_lookup sail_r_misa fetched = rva20s64_misa ->
    ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
    sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, board_memory sys) None (sampled, board_memory sys) td ->
    sail_run handle (Sail.fetch tt) (sampled, board_memory sys) (ST.F_Base raw)
      (fetched, board_memory sys) tf ->
    exists info tb,
      ST.instr_info_instbits info = raw /\
      sail_run handle (Sail.run_hart_active (input_step_no i))
        (sampled, board_memory sys) (ST.Step_Execute (ST.Illegal_Instruction tt, info))
        (body, board_memory sys) tb).
  { intros td Hbody _ Hlanding Hnoirq Hfetch.
    assert (Hbody_machine : ST.register_lookup sail_priv_reg body = ST.Machine).
    { pose proof (R_hart_privilege _ _ Hbody) as Hpriv.
      unfold R_privilege in Hpriv.
      change (ST.register_lookup SailPostlude.sail_priv_reg body = ST.Machine).
      change (hart_priv h_read) with (hart_priv h) in Hpriv.
      now rewrite Hpriv, Hmachine_priv. }
    destruct (sail_execute_mseccfg_csrreg_machine_illegal reject_effects body rs1 rd ST.CSRRW
      Hbody_machine) as (te & Hexec_reg).
    assert (Hexec : sail_run handle (Sail.execute target)
      (body, board_memory sys) (ST.Illegal_Instruction tt) (body, board_memory sys) te).
    { now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical. }
    assert (Hdecode : sail_run handle (Sail.ext_decode raw)
      (fetched, board_memory sys) target (fetched, board_memory sys) []) by (rewrite Hsail; constructor).
    assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg sampled)) (sampled, board_memory sys) false
      (sampled, board_memory sys) []).
    { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
    destruct (sail_run_hart_active_scalar_base handle
      ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity)
      sampled (board_memory sys) fetched (board_memory sys) fetched (board_memory sys)
      body (board_memory sys) (input_step_no i) raw target false td [] tf [] te
      (outcome := ST.Illegal_Instruction tt) Hnoirq Hreenter Hfetch Hdecode Hlanding I Hexec)
      as (tr & Hrun).
    exists (active_base_instruction_info sampled raw target false), tr. split; [|exact Hrun].
    change (@Sail.zero_extend' 32 32 raw = raw).
    apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
    cbn. apply bv_wrap_small, bv_unsigned_in_range. }
  set (cfg := board_to_platform_cfg board 0).
  set (irqs := derive_irqs board sys 0).
  set (mtime := clint_mtime (sys_clint sys)).
  assert (Hsource_step : fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source) tlb ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun result event => (result, event)) cfg irqs mtime h (raw_outcome, HBus txns) h').
  { intro Hfetch.
    eapply StepUsing_CSRFault with (op := CsrRW) (rd := rd) (csr := mseccfg_address)
      (src_v := read_xreg h rs1) (do_write := true); try eassumption.
    - left. exists rs1. repeat split; reflexivity.
    - cbn beta iota zeta. destruct (bool_decide (bv_unsigned rd = 0)).
      + right. split; [reflexivity|]. exists (Z_to_bv 64 0).
        split; [reflexivity|apply scalar_source_csr_write_mseccfg_none].
      + left. split; [reflexivity|apply scalar_source_csr_read_mseccfg_none]. }
  destruct (scalar_exact_board_illegal_from_matched_fetch sys h s (input_step_no i)
    4 raw (Some source) (ST.F_Base raw) txns tlb ic fetched tf Hboundary Hwait Hnone Hmatch
    Hactive_opcode Hsource_step Htrace Hepc Hsd (fun _ => Hstatus) Htrap_vec)
    as (final & trace & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', apply_trap, take_trap. cbn beta zeta. destruct (_ && _); exact Hicache.
Qed.

End Replay.
