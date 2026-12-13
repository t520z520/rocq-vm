(** * AUIPC initializes a RAM-base register in the first exact-board round *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule SailBoardInputs BareFetch PCBridge ClockBridge
  HartStateEquiv MachineRegisterEquiv XRegBridge TryStepSuccess ActiveOpImm SailIrqUpdate IrqEquivTimerProfile PrivEquiv_MretSret
  DecodeEquiv_Upper ExecEquiv_Upper ScalarAccessActiveLoad ScalarAccessPaging ICacheBoundary
  ScalarPagingProfilePreservation SatpModePreservation PmpAddressPreservation
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaUpperSchedule
  ScalarAccessBoardMachinePmmLegalize
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessPmaRangeComposition ScalarAccessRetiredMacro
  ScalarAccessExactBoardBareFetchSlot16Trace ScalarAccessUpdateMipRegisterFrame
  ScalarAccessExactBoardAlignedPhaseWitnesses ScalarAccessExactBoardPmpCsrObservedPhases
  ScalarAccessAuipcSlot16Trace ScalarAccessInterruptSlot16Trace ScalarAccessUpdateMipSlot16Trace
  ScalarAccessActiveBaseSlot16Trace ScalarAccessTryStepSlot16Trace ScalarAccessClockSlot16Trace
  ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule SailRunDeterminism
  IrqEquivTrapBoundary.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Definition scalar_reset_auipc_imm (next_page : bool) : bv 20 :=
  Z_to_bv 20 (if next_page then 1 else 0).

Definition scalar_reset_auipc_word_for next_page : word32 :=
  encode_upper ST.AUIPC (scalar_reset_auipc_imm next_page) (Z_to_bv 5 5).

Definition scalar_reset_auipc_value (next_page : bool) : word64 :=
  Z_to_bv 64 (if next_page then 0x80001000 else 0x80000000).

Definition scalar_reset_auipc_word : word32 := scalar_reset_auipc_word_for false.

Definition scalar_reset_auipc_configuration_registers : list ST.register :=
  [sail_priv_reg; r_mie; sail_r_misa; mstatus_reg; mepc_reg;
   ST.R_bitvector_64 ST.mtvec; ST.R_bitvector_64 ST.medeleg; ST.R_bitvector_64 ST.satp;
   SailPostlude.sail_hart_state_reg; SailPostlude.sail_written_trigger_index_reg;
   ST.R_bitvector_1 ST.elp; ST.R_vector_64_bitvector_8 ST.pmpcfg_n;
   ST.R_vector_64_bitvector_64 ST.pmpaddr_n; ST.R_list_PMA_Region ST.pma_regions;
   ST.R_option_bitvector_64 ST.htif_tohost_base].

Definition scalar_reset_auipc_preserves_configuration s final :=
  forall r, In r scalar_reset_auipc_configuration_registers ->
    ST.register_lookup r final = ST.register_lookup r s.

Theorem scalar_exact_board_reset_auipc_reaches_address ram disk sectors next_page :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let i := sail_board_macro_input 0x80000000 sys 0 false in
  ram_word32 ram (hart_pc h) = (scalar_reset_auipc_word_for next_page) ->
  exists final trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem false final mem trace /\
    scalar_exact_board_observed_upper_input i s mem /\
    sail_xread final (Z_to_bv 5 5) = scalar_reset_auipc_value next_page /\
    sail_pc final = Z_to_bv 64 0x80000004 /\
    scalar_reset_auipc_preserves_configuration s final /\
    scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  intros sys h s mem i Hword.
  assert (Hsize : 4 <= 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors Hsize) as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hpc : hart_pc h = sail_pc s) by exact (R_hart_pc _ _ Hhart).
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite (scalar_exact_board_boundary_misa _ _ _ _ Hboundary); reflexivity).
  assert (Hmie : ST.register_lookup r_mie s = sail_zero64).
  { change (ST.register_lookup (ST.R_bitvector_64 ST.mie) s = sail_zero64).
    rewrite (R_mc_mie _ _ (R_hart_machine_csrs _ _ Hhart)). reflexivity. }
  assert (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    by exact (R_hart_privilege _ _ Hhart).
  pose proof (R_hart_active h s Hhart eq_refl) as Hactive.
  pose proof (R_hart_no_trigger_index h s Hhart) as Htrigger.
  assert (Halign : Z.rem (bv_unsigned (sail_pc s)) 4 = 0)
    by (rewrite <- Hpc; exact scalar_board_reset_pc_aligned).
  assert (Hdomain : scalar_exact_board_bare_ram_fetch_domain 0x80000000 (hart_csr h) PrivM s ram).
  { unfold scalar_exact_board_bare_ram_fetch_domain. cbv beta zeta.
    split; [lia|]. split; [exact (R_hart_pmp _ _ Hhart)|].
    split; [apply reset_hart_pmp_addresses_legal|].
    split.
    { apply (scalar_paging_registers_from_hart h s PrivM Hhart).
      - apply reset_hart_scalar_paging_profile.
      - apply reset_hart_satp_mode_legal. }
    split; [reflexivity|].
    pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hcontrols.
    split; [exact (scalar_exact_board_sv39_pma _ _ Hcontrols)|].
    split; [exact (scalar_exact_board_sv39_htif _ _ Hcontrols)|].
    left. rewrite <- Hpc. split; [exact scalar_board_reset_pc_aligned|].
    split; [rewrite Hword; destruct next_page; reflexivity|].
    split; [exact (scalar_board_reset_pc_in_ram 0x80000000 Hsize)|reflexivity]. }
  destruct (scalar_exact_board_quiescent_aligned_base_phases (hart_csr h) PrivM s
    (sys_rom sys) ram (scalar_reset_auipc_word_for next_page) HS Hpriv Hmie Halign
    ltac:(rewrite <- Hpc; exact Hword) Hdomain)
    as (s_irq & ti & td & reentrant & tf & Hupdate & Hdispatch & Hreenter & Hfetch).
  set (sampled := sample_retirement_state s_irq) in *.
  assert (Hframe : forall r : ST.register, r_mip <> r -> sail_minstret_increment_reg <> r ->
      ST.register_lookup r sampled = ST.register_lookup r s).
  { intros r Hm Hr. unfold sampled.
    eapply sail_scalar_sample_after_update_mip_register_frame; [exact HS| | |exact Hupdate].
    - exact (PrivEquiv_MretSret.xret_register_beq_other r r_mip Hm).
    - exact (PrivEquiv_MretSret.xret_register_beq_other r sail_minstret_increment_reg Hr). }
  assert (Hsampled_pc : sail_pc sampled = sail_pc s).
  { unfold sampled, sail_pc. rewrite Hframe by discriminate. reflexivity. }
  assert (Hsampled_priv : ST.register_lookup sail_priv_reg sampled = ST.Machine)
    by (rewrite Hframe by discriminate; exact Hpriv).
  assert (Help : ST.register_lookup (ST.R_bitvector_1 ST.elp) sampled = ('b"0"))
    by (rewrite Hframe by discriminate; exact (R_hart_no_landing_pad _ _ Hhart)).
  set (imm := scalar_reset_auipc_imm next_page).
  set (rd := Z_to_bv 5 5).
  set (ins := ST.UTYPE (imm, ST.Regidx rd, ST.AUIPC)).
  set (entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)).
  set (value := bv_add (sail_pc entry) (upper_imm imm)).
  set (body := sail_xwrite entry rd value).
  destruct (sail_execute_auipc_slot16_run entry rd imm) as (te & Hexec & Hsafe_exec).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexec) as Hexec_physical.
  assert (Hdecode : sail_run handle (Sail.ext_decode (scalar_reset_auipc_word_for next_page))
    (sampled, mem) ins (sampled, mem) []).
  { change (sail_run handle (Sail.ext_decode (encode_upper ST.AUIPC imm rd))
      (sampled, mem) ins (sampled, mem) []).
    rewrite sail_decode_upper. constructor. }
  change (sail_run handle (Sail.dispatchInterrupt ST.Machine)
    (sampled, mem) None (sampled, mem) td) in Hdispatch.
  change (sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (sampled, mem) reentrant (sampled, mem) []) in Hreenter.
  rewrite <- Hsampled_priv in Hdispatch, Hreenter.
  assert (Hmie_sampled : ST.register_lookup r_mie sampled = sail_zero64)
    by (rewrite Hframe by discriminate; exact Hmie).
  pose proof (sail_scalar_dispatch_mie_zero_slot16_safe_trace board _ sampled mem
    None (sampled, mem) td Hmie_sampled Hdispatch) as Hsafe_dispatch.
  pose proof (sail_scalar_breakpoint_reentrance_slot16_safe_trace board _ sampled mem
    reentrant (sampled, mem) [] Hreenter) as Hsafe_reenter.
  pose proof (scalar_exact_board_bare_ram_fetch_domain_after_update_mip 0x80000000
    (hart_csr h) PrivM s mem s_irq ti ram HS Hupdate Hdomain) as Hsample_domain.
  pose proof (sail_scalar_exact_board_bare_fetch_slot16_safe_trace_and_frame
    0x80000000 (hart_csr h) PrivM sampled (sys_rom sys) ram _ (sampled, mem) tf
    Hsampled_priv Hsample_domain Hfetch) as (_ & Hsafe_fetch).
  destruct (sail_run_hart_active_scalar_base_slot16_safe handle
    ltac:(intros T e [regs memory]; reflexivity) ltac:(reflexivity) ltac:(reflexivity)
    sampled mem sampled mem sampled mem body mem (input_step_no i) (scalar_reset_auipc_word_for next_page) ins
    reentrant td [] tf [] te (outcome := Sail.RETIRE_SUCCESS)
    Hdispatch Hreenter Hfetch Hdecode Help I Hexec_physical
    Hsafe_dispatch Hsafe_reenter Hsafe_fetch (Forall_nil _) Hsafe_exec)
    as (tb & Hbody & Hsafe_body).
  set (info := active_base_instruction_info sampled (scalar_reset_auipc_word_for next_page) ins reentrant) in *.
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { pose proof (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      SailPostlude.sail_hart_state_reg HS eq_refl eq_refl Hupdate) as Hframe_active.
    rewrite sample_retirement_lookup_other in Hframe_active by reflexivity.
    exact (eq_trans Hframe_active Hactive). }
  assert (Hbody_frame : forall r : ST.register,
    ST.register_beq r (ST.R_bitvector_64 ST.x5) = false ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_lookup r body = ST.register_lookup r sampled).
  { intros r Hrd Hnext. unfold body, entry.
    change (ST.register_lookup r (ST.register_set (ST.R_bitvector_64 ST.x5) value
      (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4))) = ST.register_lookup r sampled).
    unfold put_sail_nextpc. rewrite !register_lookup_set_other by assumption. reflexivity. }
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt)
    by (rewrite Hbody_frame by reflexivity; rewrite Hframe by discriminate; exact Hactive).
  assert (Htrigger_body : ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None)
    by (rewrite Hbody_frame by reflexivity; rewrite Hframe by discriminate; exact Htrigger).
  destruct (sail_scalar_macro_retired_from_active board (input_step_no i) (input_exit_wait i)
    s mem s_irq body mem info ti tb Hupdate Hactive_irq Hbody Hactive_body Htrigger_body)
    as (trace & Hrun).
  set (final := tick_clock_state (successful_try_step_state body)) in Hrun.
  pose proof (sail_scalar_update_mip_slot16_safe_trace board s mem tt
    (s_irq, mem) ti HS Hupdate) as Hsafe_update.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler
    board _ _ _ _ _ _) Hupdate) as Hupdate_reg.
  pose proof (proj1 (ScalarAccessRetiredMacro.scalar_run_register_handler
    board _ _ _ _ _ _) Hbody) as Hbody_reg.
  destruct (sail_try_step_success_from_hart_state_slot16_safe handle (input_step_no i)
    (input_exit_wait i) s mem s_irq mem body mem (ST.HART_ACTIVE tt) info ti tb
    Hupdate_reg Hactive_irq Hbody_reg Hactive_body Htrigger_body Hsafe_update Hsafe_body)
    as (t_step & Hstep_reg & Hsafe_step).
  pose proof (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler
    board _ _ _ _ _ _) Hstep_reg) as Hstep.
  pose proof (sail_scalar_macro_append_clock_slot16_safe board (input_step_no i) (input_exit_wait i)
    s mem false (successful_try_step_state body) mem t_step final mem trace
    Hstep Hsafe_step Hrun) as Hsafe_run.
  exists final, trace.
  refine (conj Hrun (conj _ _)).
  - split; [reflexivity|]. split; [intros waiting; reflexivity|].
    intros w f m t Hactual. exists info. split.
    + exact (ScalarAccessExactBoardPmpCsrObservedPhases.scalar_csr_active_phase_is_actual_observation
        board i s mem s_irq body mem (ST.Step_Execute (ST.Retire_Success tt, info))
        w f m ti tb t Hactive Hupdate Hactive_irq Hbody Hactual).
    + split; [reflexivity|]. right.
      unfold info, active_base_instruction_info.
      destruct next_page; apply bv_eq; vm_compute; reflexivity.
  - split.
    + change (ST.register_lookup (ST.R_bitvector_64 ST.x5)
        (SailPostlude.account_dispatch_state true (put_sail_pc body (sail_nextpc body))) =
        scalar_reset_auipc_value next_page).
      rewrite SailPostlude.account_dispatch_state_lookup_other by reflexivity.
      unfold put_sail_pc. rewrite register_lookup_set_other by reflexivity.
      change (sail_xread (sail_xwrite entry rd value) rd = scalar_reset_auipc_value next_page).
      rewrite sail_xread_write_same. cbn beta iota.
      change (value = scalar_reset_auipc_value next_page).
      unfold value, entry. rewrite sail_pc_put_nextpc, Hsampled_pc, <- Hpc.
      destruct next_page; apply bv_eq; vm_compute; reflexivity.
    + split.
      * change (sail_pc (SailPostlude.account_dispatch_state true (put_sail_pc body (sail_nextpc body))) =
          Z_to_bv 64 0x80000004).
        rewrite SailPostlude.account_dispatch_preserves_pc, sail_pc_put_pc.
        unfold body, entry. rewrite xwrite_preserves_sail_nextpc, sail_nextpc_put_nextpc,
          Hsampled_pc, <- Hpc. apply bv_eq. vm_compute. reflexivity.
      * split.
        -- intros r Hr. cbn [scalar_reset_auipc_configuration_registers In] in Hr.
           assert (Hpost : forall q,
             ST.register_beq q sail_mtime_reg = false ->
             ST.register_beq q sail_mcycle_reg = false ->
             ST.register_beq q SailPostlude.sail_written_event_index_reg = false ->
             ST.register_beq q sail_minstret_reg = false ->
             ST.register_beq q sail_pc_reg = false ->
             ST.register_lookup q final = ST.register_lookup q body).
           { intros q Htime Hcycle Hevent Hretire Hpcq.
             change (ST.register_lookup q (SailPostlude.account_dispatch_state true
               (put_sail_pc body (sail_nextpc body))) = ST.register_lookup q body).
             rewrite SailPostlude.account_dispatch_state_lookup_other by assumption.
             unfold put_sail_pc. now rewrite register_lookup_set_other. }
           repeat (destruct Hr as [<-|Hr];
             [rewrite Hpost, Hbody_frame by reflexivity; apply Hframe; discriminate|]).
           contradiction.
        -- exact (scalar_pmp_slot16_round_safe_from_run 0x80000000 i s mem
             false final mem trace Hrun Hsafe_run).
Qed.

Theorem scalar_exact_board_reset_auipc_reaches_ram_base ram disk sectors :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let i := sail_board_macro_input 0x80000000 sys 0 false in
  ram_word32 ram (hart_pc h) = scalar_reset_auipc_word ->
  exists final trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem false final mem trace /\
    scalar_exact_board_observed_upper_input i s mem /\
    sail_xread final (Z_to_bv 5 5) = Z_to_bv 64 0x80000000 /\
    sail_pc final = Z_to_bv 64 0x80000004.
Proof.
  intros sys h s mem i Hword.
  destruct (scalar_exact_board_reset_auipc_reaches_address ram disk sectors false Hword)
    as (final & trace & Hrun & Hlabel & Hreg & Hpc & _ & _).
  exists final, trace. exact (conj Hrun (conj Hlabel (conj Hreg Hpc))).
Qed.

Theorem scalar_exact_board_reset_auipc_prefix `{FloatOps} ram disk sectors :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let i := sail_board_macro_input 0x80000000 sys 0 false in
  ram_word32 ram (hart_pc h) = scalar_reset_auipc_word ->
  exists sys' h' final trace,
    sail_macro_schedule handle scalar_exact_board_observed_upper_input
      s mem [i] [(false, final, mem, trace)] final mem /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sys' h' final /\
    mem = mkSailPhysicalMemory (sys_rom sys') (sys_ram sys') /\
    sail_xread final (Z_to_bv 5 5) = Z_to_bv 64 0x80000000 /\
    sail_pc final = Z_to_bv 64 0x80000004.
Proof.
  intros sys h s mem i Hword.
  destruct (scalar_exact_board_reset_auipc_reaches_ram_base ram disk sectors Hword)
    as (final & trace & Hactual & Hupper & Hreg & Hpc).
  assert (Hinvariant : scalar_exact_board_fetch_fault_invariant ram disk sectors sys h s).
  { split; [apply rt_refl|].
    split; [apply icache_byte_matches_ram_empty|].
    apply scalar_exact_board_boundary_from_reset. lia. }
  destruct (scalar_exact_board_observed_upper_outcome_matcher ram disk sectors
    i sys h s false final mem trace Hinvariant
    (scalar_exact_board_reset_machine_pmm_disabled 0x80000000) Hupper Hactual)
    as (sys' & h' & observation & Hmem & Hround).
  destruct Hround as [Hsource Hobserved Hclocked Hboundary Hcontrols].
  exists sys', h', final, trace.
  refine (conj _ (conj Hboundary (conj Hmem (conj Hreg Hpc)))).
  econstructor; [exact Hupper|exact Hactual|constructor].
Qed.
