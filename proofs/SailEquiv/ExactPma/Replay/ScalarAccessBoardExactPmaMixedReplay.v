(** * Replay active and waiting rounds under one exact board invariant *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv
  IrqEquivUpdateFull MacroSchedule ICacheBoundary JumpAlignment
  ScalarAccessBoardExactPma ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaActiveReplay
  ScalarAccessBoardExactPmaRvcReplay ScalarAccessBoardExactPmaActiveInterrupt
  ScalarAccessBoardExactPmaAlignedDataReplay ScalarAccessBoardExactPmaJump
  ScalarAccessBoardExactPmaBranch ScalarAccessBoardExactPmaTimerLoad ScalarAccessBoardExactPmaFence
  ScalarAccessBoardExactPmaCNop
  ScalarAccessBoardExactPmaFpClass
  ScalarAccessBoardExactPmaXret
  ScalarAccessBoardExactPmaFpMoveToInt
  ScalarAccessBoardExactPmaSfence
  ScalarAccessBoardExactPmaFpRegOps
  ScalarAccessBoardExactPmaSoftwareTrap
  ScalarAccessBoardExactPmaIllegal
  ScalarAccessBoardExactPmaFpBinary
  ScalarAccessBoardExactPmaFpMinMax
  ScalarAccessBoardExactPmaSfenceSelectedReplay
  ScalarAccessBoardExactPmaFpSqrt
  ScalarAccessBoardExactPmaFpFma
  ScalarAccessBoardExactPmaFpPrecision
  ScalarAccessBoardExactPmaFpCompare
  ScalarAccessBoardExactPmaFpToIntWord
  ScalarAccessBoardExactPmaLrDecodedRound
  ScalarAccessBoardExactPmaFpFromInt
  ScalarAccessBoardExactPmaFpToIntCertified
  ScalarAccessBoardExactPmaAmoDecodedRound
  ScalarAccessBoardExactPmaScDecodedRound
  ScalarAccessBoardExactPmaMscratchRead
  ScalarAccessBoardExactPmaMachineCsrWriteRound
  ScalarAccessBoardExactPmaFpFromIntSymbolic
  ScalarAccessBoardExactPmaFpFromIntDoubleWord
  ScalarAccessBoardExactPmaFpFromIntSingleUnsignedWord
  ScalarAccessBoardExactPmaFpFromIntDoubleUnsignedWord
  ScalarAccessBoardExactPmaFpFromIntLong
  ScalarAccessBoardExactPmaFpFromIntDoubleLong
  ScalarAccessBoardExactPmaFpToIntDoubleWord
  ScalarAccessBoardExactPmaFpToIntLong
  ScalarAccessBoardExactPmaFpToIntDoubleLong
  ScalarAccessBoardExactPmaTimerStoreRound
  ScalarAccessBoardExactPmaServedSingleLoadRound
  ScalarAccessBoardExactPmaZbsRegister
  ScalarAccessBoardExactPmaServedTwoFragmentLoadRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadFaultRound
  ScalarAccessBoardExactPmaSingleFragmentRamLoadTranslationFaultRound
  ScalarAccessBoardExactPmaServedSingleFragmentLoadPageFaultRound
  ScalarAccessBoardExactPmaServedSplitPageFaultRound
  ScalarAccessBoardExactPmaServedSingleFragmentRamStoreRound
  ScalarAccessBoardExactPmaTwoFragmentRamStoreFaultRound
  ScalarAccessBoardExactPmaServedSplitStoreHighPageFaultRound
  ScalarAccessBoardExactPmaServedSplitStoreHighAccessFaultRound
  ScalarAccessBoardExactPmaServedStoreInitialAccessFaultRound
  ScalarAccessBoardExactPmaReadOnlyStoreAccessFault
  ScalarAccessBoardExactPmaServedMisalignedStoreAccessFaultRound
  ScalarAccessBoardExactPmaServedStoreEarlyPageFaultRound
  ScalarAccessBoardExactPmaMisalignedRamStorePmaFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmpFaultRound
  ScalarAccessBoardExactPmaMisalignedRamStorePmpFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamStoreHighPmaFaultRound
  ScalarAccessBoardExactPmaServedSplitRamStoreRound
  ScalarAccessBoardExactPmaMisalignedRamStoreEarlyFaultRound
  ScalarAccessBoardExactPmaBareLoadDenialRound
  ScalarAccessBoardExactPmaServedBareLoadAccessFaultRound
  ScalarAccessBoardExactPmaServedSingleFragmentLoadAccessFaultRound
  ScalarAccessBoardExactPmaServedSplitAccessFaultRound
  ScalarAccessBoardExactPmaSingleFragmentRamLoadPmpDenialRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmaFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadHighPmpFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadHighPmaFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmpFaultRound
  ScalarAccessBoardExactPmaSingleFragmentRamLoadPmaFaultRound
  ScalarAccessBoardExactPmaRvcControl
  ScalarAccessBoardExactPmaMul
  ScalarAccessBoardExactPmaUpper
  ScalarAccessBoardExactPmaZba
  ScalarAccessBoardExactPmaZbbZbs
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaWfiEntry
  ScalarAccessBoardExactPmaWfiIdle ScalarAccessBoardExactPmaWfiWake
  ScalarAccessBoardExactPmaWfiWakeReplay ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardClockSchedule ScalarAccessBoardRelatedReplay ScalarAccessSourceBoardMacro
  ScalarAccessBoardReachableProfile ScalarAccessBoardReachableFetch BoardCurrentPcAlignment
  DirectRelaxedBoard SailBoardInputs WfiEquiv_ActiveBody.
From RocqVMProofs.SailEquiv Require ActualResetRHart SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_wfi_entry_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (ST.register_lookup ClockBridge.sail_priv_reg s = ST.Machine \/
   ST.register_lookup ClockBridge.sail_priv_reg s = ST.Supervisor) /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup ClockBridge.sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists fetched trace, sail_run handle (Sail.fetch tt)
    (sampled, mem) (ST.F_Base wfi_base_word) (fetched, mem) trace).

Definition scalar_exact_board_waiting_admissible i s (_ : SailPhysicalMemory) : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  (exists info, sail_hart_state s = ST.HART_WAITING (ST.WAIT_WFI, info)) /\
  exists wake trace, sail_run (with_registers reject_effects) (Sail.shouldWakeForInterrupt tt)
    sampled wake sampled trace.

Section MixedReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_mixed_admissible i s mem : Prop :=
  scalar_exact_board_active_admissible i s mem \/
  scalar_exact_board_rvc_alu_admissible i s mem \/
  scalar_exact_board_interrupt_admissible i s mem \/
  scalar_exact_board_jump_admissible i s mem \/
  scalar_exact_board_branch_admissible i s mem \/
  scalar_exact_board_fence_admissible i s mem \/
  scalar_exact_board_rvc_control_admissible i s mem \/
  scalar_exact_board_mul_div_admissible i s mem \/
  scalar_exact_board_upper_admissible i s mem \/
  scalar_exact_board_zba_admissible i s mem \/
  scalar_exact_board_bitmanip_admissible i s mem \/
  scalar_exact_board_c_nop_admissible i s mem \/
  scalar_exact_board_fp_class_admissible i s mem \/
  scalar_exact_board_xret_admissible i s mem \/
  scalar_exact_board_fp_move_to_int_admissible i s mem \/
  scalar_exact_board_sfence_all_admissible i s mem \/
  scalar_exact_board_fp_reg_admissible i s mem \/
  scalar_exact_board_software_trap_admissible i s mem \/
  scalar_exact_board_illegal_zero_admissible i s mem \/
  scalar_exact_board_fp_binary_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_fp_minmax_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_sfence_selected_admissible i s mem \/
  scalar_exact_board_fp_sqrt_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_fp_fma_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_fp_precision_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_fp_compare_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_fp_to_int_single_word_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_lr_decoded_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_fp_from_int_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_fp_to_int_certified_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_amo_decoded_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_sc_decoded_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_mscratch_zero_read_admissible i s mem \/
  scalar_exact_board_fp_from_int_symbolic_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_fp_from_int_double_word_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_fp_from_int_single_unsigned_word_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_fp_from_int_double_unsigned_word_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_fp_from_int_single_long_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_fp_from_int_double_long_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_fp_to_int_double_word_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_fp_to_int_single_long_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_fp_to_int_double_long_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_machine_csr_write_admissible i s mem \/
  scalar_exact_board_served_single_load_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_served_two_fragment_load_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_decoded_bext_admissible i s mem \/
  scalar_exact_board_two_fragment_load_high_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_two_fragment_load_low_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_single_fragment_load_translation_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_two_fragment_load_low_pma_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_served_single_fragment_load_page_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_served_split_load_page_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_single_fragment_load_pma_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_two_fragment_load_low_pmp_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_two_fragment_load_high_pma_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_two_fragment_load_high_pmp_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_single_fragment_load_pmp_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_served_split_load_access_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_served_single_fragment_load_access_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_bare_load_denial_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_served_single_fragment_ram_store_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_served_bare_load_access_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_two_fragment_store_high_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_misaligned_store_initial_translation_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_served_misaligned_store_initial_page_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_served_split_store_high_page_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_misaligned_store_initial_pma_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_served_split_ram_store_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_two_fragment_store_high_pma_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_misaligned_store_initial_pmp_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_two_fragment_store_high_pmp_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_served_store_initial_access_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_served_split_store_high_access_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_read_only_store_initial_access_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_served_misaligned_store_access_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_timer_load_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_mtimecmp0_store_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_aligned_data_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_wfi_entry_admissible i s mem \/
  scalar_exact_board_waiting_admissible i s mem.

Theorem scalar_exact_board_wfi_entry_round i sys h s :
  related sys h s ->
  scalar_exact_board_wfi_entry_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) true final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hpriv & Hdispatch & Hfetch).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
  assert (Hwait : hart_wait h = false) by exact (proj2 (proj2 (R_hart_wait h s Hhart)) Hactive).
  assert (Hsource_priv : hart_priv h = PrivM \/ hart_priv h = PrivS).
  { pose proof (R_hart_privilege h s Hhart) as Hprivilege.
    unfold R_privilege in Hprivilege.
    change (ST.register_lookup ClockBridge.sail_priv_reg s = sail_privilege_of (hart_priv h)) in Hprivilege.
    rewrite Hprivilege in Hpriv. destruct (hart_priv h); simpl in Hpriv; auto.
    destruct Hpriv; discriminate. }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  pose proof Hreach as Hprofile.
  unfold scalar_board_reset_sys in Hprofile.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys h Hprofile Hlookup) as (_ & Hpaging & Hsatp & _ & Hpmp).
  destruct (reachable_board_current_pc_bit0_clear board ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys eq_refl Hprofile) as [_ Hpc].
  pose proof (scalar_pc_half_alignment_of_bit0_clear (hart_pc h) (Hpc 0%nat h Hlookup)) as Haligned.
  destruct (scalar_exact_board_wfi_entry_actual_sampled_fetch sys h s (input_step_no i)
    Hboundary Hwait Hnone Hsource_priv Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch)
    as (txns & tlb & ic & final & trace & _ & Hrun & _ & Hsource & Hnext & Hcache).
  eexists _, _, final, trace. split; [exact Hsource|]. split; [exact Hrun|].
  split; [|exact (conj Hcache Hnext)].
  eapply rt_trans; [exact Hreach|].
  now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
Qed.

Theorem scalar_exact_board_waiting_round i sys h s :
  related sys h s ->
  scalar_exact_board_waiting_admissible i s (board_memory sys) ->
  exists sys' h' final waiting trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) waiting final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary) (_ & _ & [info Hwaiting] & wake & probe & Hprobe).
  pose proof (R_hart_wait _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hwait_rel.
  assert (Hwait : hart_wait h = true).
  { apply (proj2 (proj1 Hwait_rel)). exists ST.WAIT_WFI, info. exact Hwaiting. }
  pose proof (scalar_exact_board_sampled_wake_agrees 0x80000000 sys h s wake probe Hboundary Hprobe)
    as Hdecision.
  destruct wake.
  - apply bool_decide_eq_true_1 in Hdecision.
    destruct (scalar_exact_board_wfi_wake_macro 0x80000000 sys h s (input_step_no i)
      Hboundary Hwait Hdecision) as (trace & _ & Hrun & _ & Hsource & Hnext).
    eexists _, (retire_waiting_wfi h), _, false, trace. split; [exact Hsource|]. split; [exact Hrun|].
    split.
    + eapply rt_trans; [exact Hreach|].
      now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
    + exact (conj Hcoherent Hnext).
  - assert (Hquiet : pending_interrupts (hart_csr h) (derive_irqs board sys 0)
          (clint_mtime (sys_clint sys)) = Z_to_bv 64 0).
    { apply bool_decide_eq_false_1 in Hdecision.
      destruct (decide (pending_interrupts (hart_csr h) (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) = Z_to_bv 64 0)); [assumption|contradiction]. }
    destruct (scalar_exact_board_wfi_idle_macro 0x80000000 sys h s (input_step_no i)
      Hboundary Hwait Hquiet) as (trace & _ & Hrun & _ & Hsource & Hnext).
    eexists _, (tick_waiting_hart h), _, true, trace. split; [exact Hsource|]. split; [exact Hrun|].
    split.
    + eapply rt_trans; [exact Hreach|].
      now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
    + exact (conj Hcoherent Hnext).
Qed.

Theorem realize_exact_board_mixed_schedule s mem inputs boundaries sf memf :
  sail_macro_schedule handle scalar_exact_board_mixed_admissible s mem inputs boundaries sf memf ->
  forall sys h,
    mem = board_memory sys ->
    related sys h s ->
    exists sysf hf,
      scalar_board_related_sail_replay board related sys h s inputs boundaries sysf hf /\
      related sysf hf sf /\ memf = board_memory sysf.
Proof.
  apply (realize_covered_sail_board_schedule_related board related scalar_exact_board_mixed_admissible).
  intros i sys h s0 waiting s' mem' trace Hrelated
    [[Hfault | Halu] |
     [Hrvc | [Hirq | [Hjump | [Hbranch |
     [Hfence | [Hrvc_control | [Hmul | [Hupper |
     [Hzba | [Hbitmanip | [Hcnop | [Hfpclass |
     [Hxret | [Hfpmove | [Hsfence | [Hfpreg |
     [Hsoftware_trap | [Hillegal_zero | [Hfpbinary | [Hfpminmax |
     [Hsfence_selected | [Hfpsqrt | [Hfpfma | [Hfpprecision |
     [Hfpcompare | [Hfptoint | [Hlr_decoded | [Hfpfromint |
     [Hfptointcert | [Hamo_decoded | [Hsc_decoded | [Hmscratch |
     [Hfpfromintsym | [Hfpfromintdoubleword | [Hfpfromintsingleunsignedword | [Hfpfromintdoubleunsignedword |
     [Hfpfromintsinglelong | [Hfpfromintdoublelong | [Hfptointdoubleword | [Hfptointsinglelong |
     [Hfptointdoublelong | [Hmachine_csr_write | [Hserved_single_load | [Htwo_fragment_load |
     [Hdecoded_bext | [Htwo_fragment_load_high_fault | [Htwo_fragment_load_low_fault | [Hsingle_fragment_load_translation_fault |
     [Htwo_fragment_load_low_pma_fault | [Hserved_single_fragment_load_page_fault | [Hserved_split_load_page_fault | [Hsingle_fragment_load_pma_fault |
     [Htwo_fragment_load_low_pmp_fault | [Htwo_fragment_load_high_pma_fault | [Htwo_fragment_load_high_pmp_fault | [Hsingle_fragment_load_pmp_fault |
     [Hserved_split_load_access_fault | [Hserved_single_fragment_load_access_fault | [Hbare_load_denial | [Hserved_single_fragment_ram_store |
     [Hserved_bare_load_access_fault | [Htwo_fragment_store_high_fault | [Hmisaligned_store_initial_translation_fault | [Hserved_misaligned_store_initial_page_fault |
     [Hserved_split_store_high_page_fault | [Hmisaligned_store_initial_pma_fault | [Hserved_split_ram_store | [Htwo_fragment_store_high_pma_fault |
     [Hmisaligned_store_initial_pmp_fault | [Htwo_fragment_store_high_pmp_fault | [Hserved_store_initial_access_fault | [Hserved_split_store_high_access_fault |
     [Hread_only_store_initial_access_fault | [Hserved_misaligned_store_access_fault | [Htimer | [Htimer_store |
     [Hdata | [Hentry | Hwaiting]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]] Hactual.
  - pose proof Hfault as (Hexit & Htick & _).
    destruct (scalar_exact_board_match_fetch_fault_round initial_ram disk sectors
      i sys h s0 waiting s' mem' trace Hrelated Hfault Hactual)
      as (sys1 & h1 & (Hclocked & _) & Hnext & _).
    destruct Hclocked as [[Hsource [waiting1 [trace1 Hrun]] _] _].
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, s', waiting1, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Halu as (Hexit & Htick & _).
    destruct (scalar_exact_board_base_alu_round initial_ram disk sectors i sys h s0 Hrelated Halu)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hrvc as (Hexit & Htick & _).
    destruct (scalar_exact_board_rvc_alu_round initial_ram disk sectors i sys h s0 Hrelated Hrvc)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hirq as (Hexit & Htick & _).
    destruct (scalar_exact_board_interrupt_round initial_ram disk sectors i sys h s0 Hrelated Hirq)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hjump as (Hexit & Htick & _).
    destruct (scalar_exact_board_jump_round initial_ram disk sectors i sys h s0 Hrelated Hjump)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hbranch as (Hexit & Htick & _).
    destruct (scalar_exact_board_branch_round initial_ram disk sectors i sys h s0 Hrelated Hbranch)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfence as (Hexit & Htick & _).
    destruct (scalar_exact_board_fence_round initial_ram disk sectors i sys h s0 Hrelated Hfence)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hrvc_control as (Hexit & Htick & _).
    destruct (scalar_exact_board_rvc_control_round initial_ram disk sectors i sys h s0 Hrelated Hrvc_control)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hmul as (Hexit & Htick & _).
    destruct (scalar_exact_board_mul_div_round initial_ram disk sectors i sys h s0 Hrelated Hmul)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hupper as (Hexit & Htick & _).
    destruct (scalar_exact_board_upper_round initial_ram disk sectors i sys h s0 Hrelated Hupper)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hzba as (Hexit & Htick & _).
    destruct (scalar_exact_board_zba_round initial_ram disk sectors i sys h s0 Hrelated Hzba)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hbitmanip as (Hexit & Htick & _).
    destruct (scalar_exact_board_bitmanip_round initial_ram disk sectors i sys h s0 Hrelated Hbitmanip)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hcnop as (Hexit & Htick & _).
    destruct (scalar_exact_board_c_nop_round initial_ram disk sectors i sys h s0 Hrelated Hcnop)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfpclass as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_class_round initial_ram disk sectors i sys h s0 Hrelated Hfpclass)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hxret as (Hexit & Htick & _).
    destruct (scalar_exact_board_xret_round initial_ram disk sectors i sys h s0 Hrelated Hxret)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfpmove as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_move_to_int_round initial_ram disk sectors i sys h s0 Hrelated Hfpmove)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hsfence as (Hexit & Htick & _).
    destruct (scalar_exact_board_sfence_all_round initial_ram disk sectors i sys h s0 Hrelated Hsfence)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfpreg as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_reg_round initial_ram disk sectors i sys h s0 Hrelated Hfpreg)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hsoftware_trap as (Hexit & Htick & _).
    destruct (scalar_exact_board_software_trap_round initial_ram disk sectors i sys h s0 Hrelated Hsoftware_trap)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hillegal_zero as (Hexit & Htick & _).
    destruct (scalar_exact_board_illegal_zero_round initial_ram disk sectors i sys h s0 Hrelated Hillegal_zero)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfpbinary as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_binary_round initial_ram disk sectors i sys h s0 Hrelated Hfpbinary)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfpminmax as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_minmax_round initial_ram disk sectors i sys h s0 Hrelated Hfpminmax)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hsfence_selected as (Hexit & Htick & _).
    destruct (scalar_exact_board_sfence_selected_round initial_ram disk sectors i sys h s0 Hrelated Hsfence_selected)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfpsqrt as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_sqrt_round initial_ram disk sectors i sys h s0 Hrelated Hfpsqrt)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfpfma as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_fma_round initial_ram disk sectors i sys h s0 Hrelated Hfpfma)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfpprecision as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_precision_round initial_ram disk sectors i sys h s0 Hrelated Hfpprecision)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfpcompare as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_compare_round initial_ram disk sectors i sys h s0 Hrelated Hfpcompare)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfptoint as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_to_int_single_word_round initial_ram disk sectors i sys h s0 Hrelated Hfptoint)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hlr_decoded as (Hexit & Htick & _).
    destruct (scalar_exact_board_lr_decoded_round initial_ram disk sectors i sys h s0 Hrelated Hlr_decoded)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfpfromint as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_from_int_round initial_ram disk sectors i sys h s0 Hrelated Hfpfromint)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfptointcert as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_to_int_certified_round initial_ram disk sectors i sys h s0 Hrelated Hfptointcert)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hamo_decoded as (Hexit & Htick & _).
    destruct (scalar_exact_board_amo_decoded_round initial_ram disk sectors i sys h s0 Hrelated Hamo_decoded)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hsc_decoded as (Hexit & Htick & _).
    destruct (scalar_exact_board_sc_decoded_round initial_ram disk sectors i sys h s0 Hrelated Hsc_decoded)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hmscratch as (Hexit & Htick & _).
    destruct (scalar_exact_board_mscratch_zero_read_round initial_ram disk sectors i sys h s0 Hrelated Hmscratch)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfpfromintsym as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_from_int_symbolic_round initial_ram disk sectors i sys h s0 Hrelated Hfpfromintsym)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfpfromintdoubleword as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_from_int_double_word_round initial_ram disk sectors i sys h s0 Hrelated Hfpfromintdoubleword)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfpfromintsingleunsignedword as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_from_int_single_unsigned_word_round initial_ram disk sectors i sys h s0 Hrelated Hfpfromintsingleunsignedword)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfpfromintdoubleunsignedword as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_from_int_double_unsigned_word_round initial_ram disk sectors i sys h s0 Hrelated Hfpfromintdoubleunsignedword)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfpfromintsinglelong as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_from_int_single_long_round initial_ram disk sectors i sys h s0 Hrelated Hfpfromintsinglelong)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfpfromintdoublelong as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_from_int_double_long_round initial_ram disk sectors i sys h s0 Hrelated Hfpfromintdoublelong)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfptointdoubleword as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_to_int_double_word_round initial_ram disk sectors i sys h s0 Hrelated Hfptointdoubleword)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfptointsinglelong as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_to_int_single_long_round initial_ram disk sectors i sys h s0 Hrelated Hfptointsinglelong)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hfptointdoublelong as (Hexit & Htick & _).
    destruct (scalar_exact_board_fp_to_int_double_long_round initial_ram disk sectors i sys h s0 Hrelated Hfptointdoublelong)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hmachine_csr_write as (Hexit & Htick & _).
    destruct (scalar_exact_board_machine_csr_write_round initial_ram disk sectors i sys h s0 Hrelated Hmachine_csr_write)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hserved_single_load as (Hexit & Htick & _).
    destruct (scalar_exact_board_served_single_load_round initial_ram disk sectors i sys h s0 Hrelated Hserved_single_load)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Htwo_fragment_load as (Hexit & Htick & _).
    destruct (scalar_exact_board_served_two_fragment_load_round initial_ram disk sectors i sys h s0 Hrelated Htwo_fragment_load)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hdecoded_bext as (Hexit & Htick & _).
    destruct (scalar_exact_board_decoded_bext_round initial_ram disk sectors i sys h s0 Hrelated Hdecoded_bext)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Htwo_fragment_load_high_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_two_fragment_load_high_fault_round initial_ram disk sectors i sys h s0 Hrelated Htwo_fragment_load_high_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Htwo_fragment_load_low_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_two_fragment_load_low_fault_round initial_ram disk sectors i sys h s0 Hrelated Htwo_fragment_load_low_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hsingle_fragment_load_translation_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_single_fragment_load_translation_fault_round initial_ram disk sectors i sys h s0 Hrelated Hsingle_fragment_load_translation_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Htwo_fragment_load_low_pma_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_two_fragment_load_low_pma_fault_round initial_ram disk sectors i sys h s0 Hrelated Htwo_fragment_load_low_pma_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hserved_single_fragment_load_page_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_served_single_fragment_load_page_fault_round initial_ram disk sectors i sys h s0 Hrelated Hserved_single_fragment_load_page_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hserved_split_load_page_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_served_split_load_page_fault_round initial_ram disk sectors i sys h s0 Hrelated Hserved_split_load_page_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hsingle_fragment_load_pma_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_single_fragment_load_pma_fault_round initial_ram disk sectors i sys h s0 Hrelated Hsingle_fragment_load_pma_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Htwo_fragment_load_low_pmp_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_two_fragment_load_low_pmp_fault_round initial_ram disk sectors i sys h s0 Hrelated Htwo_fragment_load_low_pmp_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Htwo_fragment_load_high_pma_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_two_fragment_load_high_pma_fault_round initial_ram disk sectors i sys h s0 Hrelated Htwo_fragment_load_high_pma_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Htwo_fragment_load_high_pmp_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_two_fragment_load_high_pmp_fault_round initial_ram disk sectors i sys h s0 Hrelated Htwo_fragment_load_high_pmp_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hsingle_fragment_load_pmp_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_single_fragment_load_pmp_fault_round initial_ram disk sectors i sys h s0 Hrelated Hsingle_fragment_load_pmp_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hserved_split_load_access_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_served_split_load_access_fault_round initial_ram disk sectors i sys h s0 Hrelated Hserved_split_load_access_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hserved_single_fragment_load_access_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_served_single_fragment_load_access_fault_round initial_ram disk sectors i sys h s0 Hrelated Hserved_single_fragment_load_access_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hbare_load_denial as (Hexit & Htick & _).
    destruct (scalar_exact_board_bare_load_denial_round initial_ram disk sectors i sys h s0 Hrelated Hbare_load_denial)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hserved_single_fragment_ram_store as (Hexit & Htick & _).
    destruct (scalar_exact_board_served_single_fragment_ram_store_round initial_ram disk sectors i sys h s0 Hrelated Hserved_single_fragment_ram_store)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hserved_bare_load_access_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_served_bare_load_access_fault_round initial_ram disk sectors i sys h s0 Hrelated Hserved_bare_load_access_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Htwo_fragment_store_high_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_two_fragment_store_high_fault_round initial_ram disk sectors i sys h s0 Hrelated Htwo_fragment_store_high_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hmisaligned_store_initial_translation_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_misaligned_store_initial_translation_fault_round initial_ram disk sectors i sys h s0 Hrelated Hmisaligned_store_initial_translation_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hserved_misaligned_store_initial_page_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_served_misaligned_store_initial_page_fault_round initial_ram disk sectors i sys h s0 Hrelated Hserved_misaligned_store_initial_page_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hserved_split_store_high_page_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_served_split_store_high_page_fault_round initial_ram disk sectors i sys h s0 Hrelated Hserved_split_store_high_page_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hmisaligned_store_initial_pma_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_misaligned_store_initial_pma_fault_round initial_ram disk sectors i sys h s0 Hrelated Hmisaligned_store_initial_pma_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hserved_split_ram_store as (Hexit & Htick & _).
    destruct (scalar_exact_board_served_split_ram_store_round initial_ram disk sectors i sys h s0 Hrelated Hserved_split_ram_store)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Htwo_fragment_store_high_pma_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_two_fragment_store_high_pma_fault_round initial_ram disk sectors i sys h s0 Hrelated Htwo_fragment_store_high_pma_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hmisaligned_store_initial_pmp_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_misaligned_store_initial_pmp_fault_round initial_ram disk sectors i sys h s0 Hrelated Hmisaligned_store_initial_pmp_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Htwo_fragment_store_high_pmp_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_two_fragment_store_high_pmp_fault_round initial_ram disk sectors i sys h s0 Hrelated Htwo_fragment_store_high_pmp_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hserved_store_initial_access_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_served_store_initial_access_fault_round initial_ram disk sectors i sys h s0 Hrelated Hserved_store_initial_access_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hserved_split_store_high_access_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_served_split_store_high_access_fault_round initial_ram disk sectors i sys h s0 Hrelated Hserved_split_store_high_access_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hread_only_store_initial_access_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_read_only_store_initial_access_fault_round initial_ram disk sectors i sys h s0 Hrelated Hread_only_store_initial_access_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hserved_misaligned_store_access_fault as (Hexit & Htick & _).
    destruct (scalar_exact_board_served_misaligned_store_access_fault_round initial_ram disk sectors i sys h s0 Hrelated Hserved_misaligned_store_access_fault)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Htimer as (Hexit & Htick & _).
    destruct (scalar_exact_board_timer_load_round initial_ram disk sectors i sys h s0 Hrelated Htimer)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Htimer_store as (Hexit & Htick & _).
    destruct (scalar_exact_board_mtimecmp0_store_round initial_ram disk sectors i sys h s0 Hrelated Htimer_store)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hdata as (Hexit & Htick & _).
    destruct (scalar_exact_board_aligned_data_round initial_ram disk sectors i sys h s0 Hrelated Hdata)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hentry as (Hexit & Htick & _).
    destruct (scalar_exact_board_wfi_entry_round i sys h s0 Hrelated Hentry)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, true, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Hwaiting as (Hexit & Htick & _).
    destruct (scalar_exact_board_waiting_round i sys h s0 Hrelated Hwaiting)
      as (sys1 & h1 & final & waiting1 & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, waiting1, trace1. exact (conj Hsource (conj Hrun Hnext)).
Qed.

Theorem realize_exact_board_mixed_schedule_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_mixed_admissible
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_board_related_sail_replay board related sys0 h0 s0 inputs boundaries sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    related sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  assert (Hinitial : related sys0 h0 s0).
  { split; [apply rt_refl|].
    split; [apply icache_byte_matches_ram_empty|].
    apply scalar_exact_board_boundary_from_reset. lia. }
  destruct (realize_exact_board_mixed_schedule s0 (board_memory sys0)
    inputs boundaries sf memf Hschedule sys0 h0 eq_refl Hinitial)
    as (sysf & hf & Hreplay & Hfinal & Hmem).
  exists sysf, hf. split; [exact Hreplay|]. split; [|now split].
  eapply scalar_board_related_replay_has_relaxed_source_schedule; [reflexivity|exact Hreplay].
Qed.

End MixedReplay.
