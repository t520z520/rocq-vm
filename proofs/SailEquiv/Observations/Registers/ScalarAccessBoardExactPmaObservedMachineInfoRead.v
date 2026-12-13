(** * Shared exact observed replay of machine information CSR reads *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap list decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull SailIrqUpdate ActiveOpImm ScalarAccessActiveLoad
  ScalarAccessPmaRangeComposition XRegBridge MacroSchedule ICacheBoundary SeqMacroOutcome
  BoundaryOutcomeAgreement PCBridge CsrComposition CsrExecCore
  ScalarAccessMachineInfoRead ScalarAccessCounterGates ScalarAccessCsrDecodeSymbolicComplete
  SailRunDeterminism SailMacroOutcome ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaRetiredBaseFetch ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessCsrDecodeComplete
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardControls ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaIntWrite FenceEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude ScalarAccessUpdateMip.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_machine_info_read_from_matched_fetch_with_controls `{FloatOps}
    sys h s step_no (address : csr_addr) (expected_value : word64)
    (read_reg : ST.register) (read_reg_frame_exclusions : read_reg <> sail_tlb_reg /\ read_reg <> sail_nextpc_reg /\ read_reg <> sail_minstret_increment_reg /\ read_reg <> r_mip)
    (read_value : ST.regstate -> word64)
    (read_value_frame : forall s1 s2,
      ST.register_lookup read_reg s1 = ST.register_lookup read_reg s2 -> read_value s1 = read_value s2)
    (SailExecute : forall body (rd : reg_id) (immediate clear : bool),
      ST.register_lookup sail_priv_reg body = ST.Machine ->
      exists trace, sail_run (with_registers reject_effects)
        (Sail.execute (machine_info_read_insn address rd immediate clear))
        body Sail.RETIRE_SUCCESS (sail_xwrite body rd (read_value body)) trace)
    (rd : reg_id) (immediate clear : bool) tlb ic txns fetched t_fetch :
  let raw := machine_info_read_word address rd immediate clear in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let value := expected_value in
  let retired := retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd value)
    (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  read_value s = expected_value ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_priv h = PrivM ->
  csr_read cfg (hart_csr h) (hart_priv h) irqs mtime address = Some expected_value ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) h_final (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true)
      s (board_memory sys) false final (board_memory sys) trace /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros raw irqs mtime sampled value retired h_final sys_final
    Hboundary Hread_value Hwait Hnone Hpriv Hsource_read Hmatch Htrace.
  assert (Hvm : decode32 raw = Some (machine_info_read_source_insn address rd immediate clear)).
  { unfold raw, machine_info_read_word, machine_info_read_source_insn, machine_info_read_op, machine_info_read_source_op.
    destruct immediate, clear.
    - apply (vm_decode_csr_imm address rvc_x0 rd ST.CSRRC).
    - apply (vm_decode_csr_imm address rvc_x0 rd ST.CSRRS).
    - apply (vm_decode_csr_reg address rvc_x0 rd ST.CSRRC).
    - apply (vm_decode_csr_reg address rvc_x0 rd ST.CSRRS). }
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  change (decode32 raw = Some (machine_info_read_source_insn address rd immediate clear)) in Hvm.
  rewrite Hvm in Hsource.
  apply (scalar_exact_board_int_write_from_related_fetch_with_frame 0x80000000 sys h s step_no 4 raw
    (machine_info_read_source_insn address rd immediate clear)
    (machine_info_read_insn address rd immediate clear) (ST.F_Base raw)
    rd value tlb ic txns Hboundary Hwait Hnone); [| | | |exact Htrace].
  - intros _ _ _ _. split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, t_fetch. exact (conj Hfetch (conj Hcache Hframe)).
  - intros sampled_regs addressed result td tf te _ _ _ Hlanding Hdispatch Hgenerated Hexec.
    pose proof (scalar_sail_decode_csr_symbolic address rvc_x0 rd immediate
      (machine_info_read_op clear)) as Hsail.
    change (Sail.ext_decode raw = ST.returnM (machine_info_read_insn address rd immediate clear)) in Hsail.
    assert (Hdecode_regs : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      addressed (machine_info_read_insn address rd immediate clear)
      addressed []) by (rewrite Hsail; constructor).
    pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board (board_memory sys) _ _ _ _ _ _ Hdecode_regs) as Hdecode.
    assert (Hreenter : sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg sampled_regs))
      (sampled_regs, board_memory sys) false (sampled_regs, board_memory sys) []).
    { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
    destruct (sail_run_hart_active_scalar_base handle
      ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity)
      sampled_regs (board_memory sys) addressed (board_memory sys) addressed (board_memory sys)
      result (board_memory sys) step_no raw (machine_info_read_insn address rd immediate clear)
      false td [] tf [] te (outcome := Sail.RETIRE_SUCCESS)
      Hdispatch Hreenter Hgenerated Hdecode Hlanding I Hexec) as (trace & Hrun).
    exists (active_base_instruction_info sampled_regs raw (machine_info_read_insn address rd immediate clear) false),
      trace. exact Hrun.
  - intros body Hbody Hbody_frame.
    assert (Hmachine : ST.register_lookup sail_priv_reg body = ST.Machine).
    { pose proof (R_hart_privilege _ _ Hbody) as Hrelated.
      unfold R_privilege in Hrelated.
      change (ST.register_lookup SailPostlude.sail_priv_reg body = ST.Machine).
      change (hart_priv h) with (hart_priv (set_icache (set_tlb h tlb) ic)) in Hpriv.
      now rewrite Hrelated, Hpriv. }
    assert (Hread_reg_body : ST.register_lookup read_reg body = ST.register_lookup read_reg s).
    { destruct read_reg_frame_exclusions as [Htlb [Hnextpc [Hminstret Hmip]]].
      rewrite Hbody_frame by assumption. unfold sampled.
      rewrite sample_retirement_lookup_other by now apply register_beq_false_of_neq.
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by now apply register_beq_false_of_neq.
      reflexivity. }
    pose proof (read_value_frame body s Hread_reg_body) as Hread_value_body.
    unfold value. rewrite <- Hread_value, <- Hread_value_body.
    exact (SailExecute body rd immediate clear Hmachine).
  - intros Hfetch_source.
    exact (machine_info_read_source_retires cfg irqs mtime h txns raw tlb ic
      address expected_value rd immediate clear Hpriv Hwait Hnone Hfetch_source Hsource_read).
Qed.

Theorem scalar_exact_board_reachable_observed_machine_info_read_retires `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace (info : ST.instr_info)
    (address : csr_addr) (expected_value : word64) (read_reg : ST.register)
    (read_reg_frame_exclusions : read_reg <> sail_tlb_reg /\ read_reg <> sail_nextpc_reg /\ read_reg <> sail_minstret_increment_reg /\ read_reg <> r_mip)
    (read_value : ST.regstate -> word64)
    (read_value_frame : forall s1 s2,
      ST.register_lookup read_reg s1 = ST.register_lookup read_reg s2 -> read_value s1 = read_value s2)
    (SailExecute : forall body (rd : reg_id) (immediate clear : bool),
      ST.register_lookup sail_priv_reg body = ST.Machine ->
      exists trace, sail_run (with_registers reject_effects)
        (Sail.execute (machine_info_read_insn address rd immediate clear))
        body Sail.RETIRE_SUCCESS (sail_xwrite body rd (read_value body)) trace)
    (rd : reg_id) (immediate clear : bool) :
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = machine_info_read_word address rd immediate clear ->
  hart_priv h = PrivM ->
  read_value s = expected_value ->
  csr_read cfg (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) address = Some expected_value ->
  exists fetch_txns tlb ic,
    let raw := machine_info_read_word address rd immediate clear in
    let writeback := write_xreg (set_icache (set_tlb h tlb) ic) rd (expected_value) in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation HRetired fetch_txns) retired ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final retired final /\
    waiting = false /\ final_mem = mem /\ scalar_board_controls_preserved s final.
Proof.
  intros ram mem initial Hinvariant Hactual Hretired Htyped Hcompressed Hbits Hmachine Hread_value Hsource_read.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info
    (machine_info_read_word address rd immediate clear) Hinvariant Hactual Hretired Htyped Hcompressed Hbits)
    as (Hactive & fetch_txns & tlb & ic & fetched & t_fetch & Hmatch & Hsafe).
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final
    final_mem trace Hboundary Hactive Hactual Hretired) as Hno_irq.
  destruct (scalar_exact_board_machine_info_read_from_matched_fetch_with_controls
    sys h s step_no address expected_value read_reg read_reg_frame_exclusions read_value read_value_frame SailExecute
    rd immediate clear tlb ic fetch_txns fetched t_fetch
    Hboundary Hread_value Hactive Hno_irq Hmachine Hsource_read Hmatch Hsafe)
    as (paired & paired_trace & Hlabel & Hpaired & _ & Hclocked & Hexact & Hcontrols).
  destruct Hmatch as (Hsource & Hbus & _).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hpaired)
    as (Hwaiting & Hend & Hmemory & _).
  subst paired.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    fetch_txns 4 (machine_info_read_word address rd immediate clear) (decode32 (machine_info_read_word address rd immediate clear)) tlb ic ram
    Hsize Hcoherent Hsource Hbus)) as Hcoherent_fetch.
  exists fetch_txns, tlb, ic.
  refine (conj Hsource (conj Hlabel (conj Hclocked (conj _ (conj Hwaiting
    (conj Hmemory Hcontrols)))))).
  split.
  - eapply rt_trans; [exact Hreach|].
    destruct Hclocked as [[Hschedule _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
  - split; [|exact Hexact].
    change (icache_byte_matches_ram ram
      (hart_icache (write_xreg (set_icache (set_tlb h tlb) ic) rd expected_value))).
    unfold write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hcoherent_fetch.
Qed.

Definition scalar_exact_board_observed_machine_info_read_input (address : csr_addr) (expected_value : word64) (read_value : ST.regstate -> word64) i s (mem : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine /\
  read_value s = expected_value /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists info rd immediate clear,
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) (ST.HART_ACTIVE tt)
        s mem waiting trace
        (observe_sail_macro_outcome (ST.HART_ACTIVE tt) (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Retire_Success tt, info))) /\
      ST.instr_info_compressed info = false /\
      decode32 (ST.instr_info_instbits info) =
        Some (machine_info_read_source_insn address rd immediate clear).

Theorem scalar_exact_board_observed_machine_info_read_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors (address : csr_addr) (expected_value : word64)
    (read_reg : ST.register) (read_reg_frame_exclusions : read_reg <> sail_tlb_reg /\ read_reg <> sail_nextpc_reg /\ read_reg <> sail_minstret_increment_reg /\ read_reg <> r_mip)
    (read_value : ST.regstate -> word64)
    (read_value_frame : forall s1 s2,
      ST.register_lookup read_reg s1 = ST.register_lookup read_reg s2 -> read_value s1 = read_value s2)
    (Hsource_read : forall sys h, hart_priv h = PrivM ->
      csr_read cfg (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) address = Some expected_value)
    (SailExecute : forall body (rd : reg_id) (immediate clear : bool),
      ST.register_lookup sail_priv_reg body = ST.Machine ->
      exists trace, sail_run (with_registers reject_effects)
        (Sail.execute (machine_info_read_insn address rd immediate clear))
        body Sail.RETIRE_SUCCESS (sail_xwrite body rd (read_value body)) trace) :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_observed_machine_info_read_input address expected_value read_value).
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm
    (Hexit & Htick & Hmachine & Hread_value & Hadmit) Hrun.
  destruct (Hadmit waiting final final_mem trace Hrun) as (info & rd & immediate & clear & Htyped & Hcompressed & Hsource_decode).
  rewrite Hexit, Htick in Hrun. rewrite Hexit in Htyped.
  pose proof (proj1 Htyped) as Hactive.
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  assert (Hretired : sail_macro_observes_hart_outcome handle (input_step_no i) false
      s (board_memory sys) waiting trace HRetired).
  { unfold sail_macro_observes_hart_outcome.
    change (ST.register_lookup (ST.R_HartState ST.hart_state) s = ST.HART_ACTIVE tt) in Hactive.
    rewrite Hactive.
    exists (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting
      (ST.Step_Execute (ST.Retire_Success tt, info))).
    exact (conj Htyped eq_refl). }
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (R_hart_privilege _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hpriv.
  assert (Hmachine_source : hart_priv h = PrivM).
  { unfold R_privilege in Hpriv. rewrite Hmachine in Hpriv.
    destruct (hart_priv h); discriminate || reflexivity. }
  assert (Hbits : ST.instr_info_instbits info = machine_info_read_word address rd immediate clear).
  { unfold machine_info_read_word, machine_info_read_source_insn, machine_info_read_op, machine_info_read_source_op in Hsource_decode |- *.
    destruct immediate, clear.
    - exact (scalar_decoded_csrimm_is_encoded _ address rvc_x0 rd ST.CSRRC Hsource_decode).
    - exact (scalar_decoded_csrimm_is_encoded _ address rvc_x0 rd ST.CSRRS Hsource_decode).
    - exact (scalar_decoded_csrreg_is_encoded _ address rvc_x0 rd ST.CSRRC Hsource_decode).
    - exact (scalar_decoded_csrreg_is_encoded _ address rvc_x0 rd ST.CSRRS Hsource_decode). }
  destruct (scalar_exact_board_reachable_observed_machine_info_read_retires
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace info
    address expected_value read_reg read_reg_frame_exclusions read_value read_value_frame SailExecute rd immediate clear
    Hinvariant Hrun Hretired ltac:(now rewrite Hactive) Hcompressed Hbits Hmachine_source Hread_value
    (Hsource_read sys h Hmachine_source))
    as (txns & tlb & ic & _ & Hsource & Hclock & Hnext & _ & Hmem & Hcontrols).
  set (h' := set_sbuf (retire_to
    (write_xreg (set_icache (set_tlb h tlb) ic) rd expected_value)
    (bv_add_Z (hart_pc h) 4)) []).
  exists (scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))), h',
    (mkHartMacroObservation HRetired txns). split; [exact Hmem|]. constructor.
  - exact Hsource.
  - change (sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired). now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.


Local Lemma scalar_exact_board_mvendorid_read_value_frame s1 s2 :
  ST.register_lookup mvendorid_read_reg s1 = ST.register_lookup mvendorid_read_reg s2 ->
  mvendorid_read_value s1 = mvendorid_read_value s2.
Proof. intros H. unfold mvendorid_read_value. now rewrite H. Qed.

Local Lemma scalar_exact_board_mimpid_read_value_frame s1 s2 :
  ST.register_lookup mimpid_read_reg s1 = ST.register_lookup mimpid_read_reg s2 ->
  mimpid_read_value s1 = mimpid_read_value s2.
Proof. exact (fun H => H). Qed.

Local Lemma scalar_exact_board_mconfigptr_read_value_frame s1 s2 :
  ST.register_lookup mconfigptr_read_reg s1 = ST.register_lookup mconfigptr_read_reg s2 ->
  mconfigptr_read_value s1 = mconfigptr_read_value s2.
Proof. exact (fun H => H). Qed.

Local Lemma scalar_exact_board_mvendorid_source_read sys h :
  hart_priv h = PrivM ->
  csr_read cfg (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) mvendorid_read_addr = Some (cfg_mvendorid cfg).
Proof. intro Hpriv. rewrite Hpriv. unfold csr_read, csr_min_priv, priv_le, mvendorid_read_addr. vm_compute; reflexivity. Qed.

Local Lemma scalar_exact_board_mimpid_source_read sys h :
  hart_priv h = PrivM ->
  csr_read cfg (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) mimpid_read_addr = Some (cfg_mimpid cfg).
Proof. intro Hpriv. rewrite Hpriv. unfold csr_read, csr_min_priv, priv_le, mimpid_read_addr. vm_compute; reflexivity. Qed.

Local Lemma scalar_exact_board_mconfigptr_source_read sys h :
  hart_priv h = PrivM ->
  csr_read cfg (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) mconfigptr_read_addr = Some (Z_to_bv 64 0).
Proof. intro Hpriv. rewrite Hpriv. unfold csr_read, csr_min_priv, priv_le, mconfigptr_read_addr. vm_compute; reflexivity. Qed.

Local Lemma scalar_exact_board_mvendorid_execute body rd immediate clear :
  ST.register_lookup sail_priv_reg body = ST.Machine ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.execute (machine_info_read_insn mvendorid_read_addr rd immediate clear))
    body Sail.RETIRE_SUCCESS (sail_xwrite body rd (mvendorid_read_value body)) trace.
Proof. exact (sail_execute_mvendorid_read reject_effects body rd immediate clear). Qed.

Local Lemma scalar_exact_board_mimpid_execute body rd immediate clear :
  ST.register_lookup sail_priv_reg body = ST.Machine ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.execute (machine_info_read_insn mimpid_read_addr rd immediate clear))
    body Sail.RETIRE_SUCCESS (sail_xwrite body rd (mimpid_read_value body)) trace.
Proof. exact (sail_execute_mimpid_read reject_effects body rd immediate clear). Qed.

Local Lemma scalar_exact_board_mconfigptr_execute body rd immediate clear :
  ST.register_lookup sail_priv_reg body = ST.Machine ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.execute (machine_info_read_insn mconfigptr_read_addr rd immediate clear))
    body Sail.RETIRE_SUCCESS (sail_xwrite body rd (mconfigptr_read_value body)) trace.
Proof. exact (sail_execute_mconfigptr_read reject_effects body rd immediate clear). Qed.

Definition scalar_exact_board_observed_mvendorid_read_input i s mem :=
  scalar_exact_board_observed_machine_info_read_input mvendorid_read_addr
    (cfg_mvendorid cfg) mvendorid_read_value i s mem.
Definition scalar_exact_board_observed_mimpid_read_input i s mem :=
  scalar_exact_board_observed_machine_info_read_input mimpid_read_addr
    (cfg_mimpid cfg) mimpid_read_value i s mem.
Definition scalar_exact_board_observed_mconfigptr_read_input i s mem :=
  scalar_exact_board_observed_machine_info_read_input mconfigptr_read_addr
    (Z_to_bv 64 0) mconfigptr_read_value i s mem.

Theorem scalar_exact_board_observed_mvendorid_read_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_mvendorid_read_input.
Proof.
  exact (scalar_exact_board_observed_machine_info_read_ram_outcome_matcher
    initial_ram disk sectors mvendorid_read_addr (cfg_mvendorid cfg) mvendorid_read_reg
    ltac:(repeat split; discriminate) mvendorid_read_value scalar_exact_board_mvendorid_read_value_frame
    scalar_exact_board_mvendorid_source_read scalar_exact_board_mvendorid_execute).
Qed.

Theorem scalar_exact_board_observed_mimpid_read_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_mimpid_read_input.
Proof.
  exact (scalar_exact_board_observed_machine_info_read_ram_outcome_matcher
    initial_ram disk sectors mimpid_read_addr (cfg_mimpid cfg) mimpid_read_reg
    ltac:(repeat split; discriminate) mimpid_read_value scalar_exact_board_mimpid_read_value_frame
    scalar_exact_board_mimpid_source_read scalar_exact_board_mimpid_execute).
Qed.

Theorem scalar_exact_board_observed_mconfigptr_read_ram_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_mconfigptr_read_input.
Proof.
  exact (scalar_exact_board_observed_machine_info_read_ram_outcome_matcher
    initial_ram disk sectors mconfigptr_read_addr (Z_to_bv 64 0) mconfigptr_read_reg
    ltac:(repeat split; discriminate) mconfigptr_read_value scalar_exact_board_mconfigptr_read_value_frame
    scalar_exact_board_mconfigptr_source_read scalar_exact_board_mconfigptr_execute).
Qed.
