(** Exact cold-reset C.ADDI through generated dispatch and clock tick. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SailScalarPhysicalBus SailPhysicalBus
  MacroSchedule SailBoardInputs ClockBridge PCBridge HartStateEquiv
  BareFetch FetchWordAgreement IrqEquivUpdateFull SailPostlude TryStepSuccess
  XRegBridge RvcDecode RvcAddiComposition ScalarAccessActiveRvc
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaBoundary ScalarAccessExactBoardResetDispatchSlot16
  ScalarAccessExactBoardResetCompressedFetch
  ScalarAccessExactBoardResetCAddiPhysicalBody
  ScalarAccessRetiredMacro ScalarAccessMacroObservation BoundaryOutcomeAgreement RamChunks JumpAlignment DecodedBaseALU IrqEquivTimerProfile.

Import ListNotations.
Open Scope Z_scope.


Local Definition reset_board := sail_rva20s64_board_config 0x80000000.
Local Definition reset_handle := sail_scalar_physical_effects reset_board.

Theorem scalar_exact_board_reset_c_addi_macro_observed
    ram disk sectors step_no (half : word16) (imm : bv 6) (rd : reg_id) :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  rvc_ci_fields half imm rd ->
  ST.Regidx rd <> ST.Regidx rvc_x0 ->
  ram_half ram (hart_pc h) = half ->
  fetch_instr_direct (board_to_platform_cfg reset_board 0) h
    [ram_read_txn ram RFetch (hart_pc h, W2)]
    (FetchOk 2 (BitOps.zext32 half)
      (Some (I_OpImm AluADD rd rd (sext64 imm)))
      (hart_tlb h) (icache_insert_half (hart_icache h) (hart_pc h)
        half)) /\
  bus_txns_step (ram_bus_step (vb_ram_base reset_board) (vb_ram_size reset_board))
    [ram_read_txn ram RFetch (hart_pc h, W2)] ram ram /\
  exists trace,
    sail_macro_step reset_handle step_no false (fun _ => true) s mem false
      (tick_clock_state
        (successful_try_step_state
          (active_c_addi_body_state h
            (sample_retirement_state (sail_mip_before_callback s))
            imm rd))) mem trace /\
    sail_macro_observes_hart_outcome reset_handle step_no false s mem false
      trace HRetired.
Proof.
  intros sys h s mem Hfields Hrd Hhalf.
  destruct (scalar_exact_board_reset_compressed_fetch ram disk sectors
      half Hhalf (rvc_fields_compressed half imm rd Hfields))
    as (Hsource & Hbus & fetch_trace & Hfetch & Hsafe_fetch).
  assert (Hsource' : fetch_instr_direct (board_to_platform_cfg reset_board 0) h
      [ram_read_txn ram RFetch (hart_pc h, W2)]
      (FetchOk 2 (BitOps.zext32 half)
        (Some (I_OpImm AluADD rd rd (sext64 imm)))
        (hart_tlb h) (icache_insert_half (hart_icache h) (hart_pc h)
          half))).
  { rewrite (vm_decode_c_ci _ _ _ Hfields) in Hsource. exact Hsource. }

  destruct (scalar_exact_board_reset_slot16_dispatch_phases ram disk sectors)
    as (ti & td & tr & Hupdate & Hsafe_update & Hactive_irq & Htrigger_irq
      & Hdispatch & Hsafe_dispatch & Hreenter).
  set (sampled := sample_retirement_state (sail_mip_before_callback s)).
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors
      ltac:(lia)) as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s 0 false
      Hboundary) as (_ & _ & _ & Hsample & _ & _ & _ & Hmisa).
  assert (Hactive_initial : ST.register_lookup SailPostlude.sail_hart_state_reg s =
      ST.HART_ACTIVE tt).
  { exact (R_hart_active h s Hhart eq_refl). }
  assert (Hactive_sampled : ST.register_lookup SailPostlude.sail_hart_state_reg sampled =
      ST.HART_ACTIVE tt).
  { unfold sampled. rewrite sample_retirement_lookup_other by reflexivity.
    exact Hactive_irq. }
  assert (Htrigger_sampled : ST.register_lookup SailPostlude.sail_written_trigger_index_reg
      sampled = None).
  { unfold sampled. rewrite sample_retirement_lookup_other by reflexivity.
    exact Htrigger_irq. }
  assert (Hx : R_xregs h sampled) by (apply R_hart_xregs; exact Hsample).
  assert (Hc : sail_misa_c_enabled sampled).
  { change (Sail._get_Misa_C (ST.register_lookup sail_r_misa sampled) = Z_to_bv 1 1).
    change (ST.register_lookup sail_r_misa sampled = rva20s64_misa) in Hmisa.
    rewrite Hmisa. apply bv_eq. reflexivity. }
  assert (Hdecode : exists trace,
      sail_run (with_registers reject_effects)
        (Sail.ext_decode_compressed half) sampled
        (ST.C_ADDI (imm, ST.Regidx rd)) sampled trace).
  { exact (sail_decode_c_addi_runs reject_effects sampled half
      imm rd Hc Hfields Hrd). }

  set (entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 2)).
  destruct (scalar_c_addi_physical_decode_and_body reset_board mem h sampled
      half imm rd Hx Hc Hfields Hrd)
    as (td0 & tb0 & Hdecoded_physical & Hexecute & Hcomposed).
  rewrite sail_execute_c_addi in Hcomposed. cbn beta iota zeta in Hcomposed.
  assert (Hbody : sail_run reset_handle
      (Sail.execute
        (ST.ITYPE (@Sail.sign_extend' 6 12 imm,
          ST.Regidx rd, ST.Regidx rd, ST.ADDI)))
      (entry, mem) Sail.RETIRE_SUCCESS
      (sail_xwrite entry rd
        (base_alu_value
          (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd) h), mem)
      tb0).
  { exact Hcomposed. }
  assert (Hdispatch' : sail_run reset_handle (Sail.dispatchInterrupt ST.Machine)
      (sampled, mem) None (sampled, mem) td) by exact Hdispatch.
  assert (Hreenter' : sail_run reset_handle
      (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
      (sampled, mem) false (sampled, mem) tr) by exact Hreenter.
  destruct (sail_scalar_run_hart_active_rvc_redirect reset_board mem sampled sampled
      step_no half
      (ST.C_ADDI (imm, ST.Regidx rd))
      (ST.ITYPE (@Sail.sign_extend' 6 12 imm,
        ST.Regidx rd, ST.Regidx rd, ST.ADDI))
      (ST.Retire_Success tt)
      (sail_xwrite entry rd
        (base_alu_value
          (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd) h))
      false td tr fetch_trace tb0
      Hc Hdecode Hexecute Hdispatch' Hreenter' Hfetch
      (R_hart_no_landing_pad h sampled Hsample) Hbody)
    as (tb & Hactive_run).
  assert (Hbody_active : ST.register_lookup SailPostlude.sail_hart_state_reg
      (sail_xwrite entry rd
        (base_alu_value
          (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd) h)) =
      ST.HART_ACTIVE tt).
  { rewrite sail_xwrite_lookup_other by (intros; reflexivity).
    unfold entry, put_sail_nextpc.
    rewrite register_lookup_set_other by reflexivity. exact Hactive_sampled. }
  assert (Hbody_trigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg
      (sail_xwrite entry rd
        (base_alu_value
          (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd) h)) = None).
  { rewrite sail_xwrite_lookup_other by (intros; reflexivity).
    unfold entry, put_sail_nextpc.
    rewrite register_lookup_set_other by reflexivity. exact Htrigger_sampled. }
  destruct (sail_scalar_macro_retired_from_active reset_board step_no false s mem
      (sail_mip_before_callback s)
      (sail_xwrite entry rd
        (base_alu_value
          (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd) h))
      mem
      (active_rvc_redirect_info half sampled
        (ST.C_ADDI (imm, ST.Regidx rd))
        (ST.ITYPE (@Sail.sign_extend' 6 12 imm,
          ST.Regidx rd, ST.Regidx rd, ST.ADDI)) false)
      ti tb Hupdate Hactive_irq Hactive_run Hbody_active Hbody_trigger)
    as (trace & Hmacro).
  assert (Htyped : sail_architectural_outcome
      (ST.register_lookup SailPostlude.sail_hart_state_reg s)
      (ST.Step_Execute (ST.Retire_Success tt,
        active_rvc_redirect_info half sampled
          (ST.C_ADDI (imm, ST.Regidx rd))
          (ST.ITYPE (@Sail.sign_extend' 6 12 imm,
            ST.Regidx rd, ST.Regidx rd, ST.ADDI)) false)) = Some HRetired).
  { unfold sail_architectural_outcome. rewrite Hactive_initial. reflexivity. }
  split; [exact Hsource' |].
  split; [exact Hbus |].
  exists trace.
  split; [exact Hmacro |].
  eapply sail_scalar_macro_observes_active;
    [exact Hupdate | exact Hactive_irq | exact Hactive_run | exact Hmacro | exact Htyped].
Qed.
