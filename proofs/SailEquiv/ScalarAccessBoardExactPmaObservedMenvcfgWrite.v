(** * Exact observed replay of machine menvcfg updates with the STIP latch *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome MacroSchedule
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv MachineRegisterEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull XRegBridge PCBridge WfiBoundary
  ScalarAccessSourceBoardMacro ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile
  ScalarAccessBoardControls ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardInitialBare ICacheBoundary
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaObservedMenvcfgFetch
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessPointerMask
  ScalarAccessMenvcfgWriteMask ScalarAccessMachineMenvcfgWriteBody
  BoardMenvcfgFiomStcePreservation ScalarAccessBoardTrapCsrRound ScalarAccessBoardMenvcfgWrite.
From RocqVMProofs.SailEquiv Require ActualResetRHart SailPostlude ScalarAccessUpdateMip.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_observed_machine_menvcfg_update_retires `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_machine_menvcfg_update_input i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists operand rd immediate modify txns tlb ic cs',
    let after := scalar_menvcfg_update_after h operand modify (clint_mtime (sys_clint sys)) cs' in
    let writeback := write_xreg (set_csr (set_icache (set_tlb h tlb) ic) after)
      rd (scalar_csrrw_menvcfg_old h rd) in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys' := scalar_source_board_tick (scalar_source_board retired sys (sys_ram sys)) in
    scalar_menvcfg_write_csr h operand immediate modify = Some cs' /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) retired (sys_ram sys) /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace HRetired /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' retired final /\
    waiting = false /\ final_mem = board_memory sys' /\
    sail_pc final = bv_add_Z (hart_pc h) 4 /\
    sail_xread final rd = scalar_csrrw_menvcfg_old h rd /\
    ST.register_lookup scalar_menvcfg_reg final = csr_menvcfg cs' /\
    scalar_board_controls_except_menvcfg s final.
Proof.
  intros Hinvariant Hadmit Hactual.
  destruct (scalar_exact_board_observed_machine_menvcfg_update_fetch initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hadmit Hactual)
    as (operand & rd & immediate & modify & txns & tlb & ic & fetched & tf
      & Hpriv & Hactive & Hnone & Hobserved & Hmatch & Hsafe & Hdecode).
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof Hadmit as (Hexit & Htick & _).
  rewrite Hexit, Htick in Hactual.
  pose proof (scalar_exact_board_boundary_misa _ _ _ _ Hboundary) as Hmisa_value.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true)
    by (rewrite Hmisa_value; reflexivity).
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware
    Hwaiting Hreservation Hzero Hmisa Hmhartid].
  assert (Hsource_misa : csr_misa (hart_csr h) = rva20s64_misa).
  { rewrite <- (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hrel)). exact Hmisa_value. }
  pose proof Hreach as Hreset_reach. unfold scalar_board_reset_sys in Hreset_reach.
  pose proof (reachable_board_hart_menvcfg_fiom_stce_only board ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys 0%nat h Hreset_reach Hhart0) as Hprofile.
  set (irq := sail_mip_before_callback s).
  assert (Hzero_irq : scalar_board_clock_filters_clear irq).
  { unfold irq. destruct Hzero as [Hcy Hir]. split;
      rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity; assumption. }
  destruct (scalar_board_clock_filter_bits_clear _ (ST.register_lookup sail_priv_reg irq) Hzero_irq)
    as [Hcycle Hretire].
  destruct (scalar_menvcfg_write_csr_available h operand immediate modify) as (cs' & Hwrite).
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hfetched_cache & Hframe).
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 (scalar_menvcfg_update_word operand rd immediate modify)
    (Some (scalar_menvcfg_update_insn operand rd immediate modify)) tlb ic
    (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus)) as Hicache.
  destruct (scalar_sail_board_menvcfg_checked_fetch 0x80000000 sys h s (input_step_no i)
    operand rd immediate modify tlb ic txns cs'
    Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hsoftware HS Hactive Hnone Hpriv Hsource_misa Hprofile Hwrite
    ltac:(intros Hsample Hsample_cache; split; [exact Hsource|]; split; [exact Hbus|];
      exists fetched, tf, []; exact (conj Hfetch (conj Hfetched_cache (conj Hframe Hdecode))))
    Hsafe Hcycle Hretire)
    as (paired & paired_trace & Hlabel & Hmacro & _ & Hround & Hhart_final & Hdevices_final &
      Hcache_final & Hmip_final & Hpc & Hwb & Hcsr & Hframe_final & Hwait_final &
      Hreserve_final & Hmhartid_final).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hmacro)
    as (Hwait_actual & Hend & Hmemory & _).
  subst paired.
  set (after := scalar_menvcfg_update_after h operand modify (clint_mtime (sys_clint sys)) cs').
  set (h' := set_sbuf (retire_to
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) after) rd (scalar_csrrw_menvcfg_old h rd))
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  assert (Hclock : scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final).
  { constructor; [exact Hround |].
    split; apply Hframe_final; simpl; tauto || discriminate. }
  destruct Hround as [Hsource_steps _ _].
  exists operand, rd, immediate, modify, txns, tlb, ic, cs'.
  refine (conj Hwrite (conj Hlabel (conj Hobserved (conj Hclock
    (conj _ (conj Hwait_actual (conj Hmemory (conj Hpc (conj Hwb (conj Hcsr Hframe_final)))))))))).
  split.
  - eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable.
  - split.
    + change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
      unfold h', retire_to, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
    + constructor; try assumption.
      * intros hid Hhid.
        change (<[0%nat := h']> (sys_harts sys) !! hid = None).
        rewrite lookup_insert_ne by congruence. now apply Hsingle.
      * change (<[0%nat := h']> (sys_harts sys) !! 0%nat = Some h'). apply lookup_insert_eq.
      * exact (R_hart_sbuf_nil _ _ Hhart_final).
      * destruct Hcontrols as [Hpma Hhtif Hukte _ _].
        destruct (scalar_menvcfg_update_preserves_profile h operand immediate modify cs' Hprofile Hwrite)
          as (fiom & stce & Hvalue).
        constructor.
        -- rewrite Hframe_final; [exact Hpma | simpl; tauto | discriminate].
        -- rewrite Hframe_final; [exact Hhtif | simpl; tauto | discriminate].
        -- rewrite Hframe_final; [exact Hukte | simpl; tauto | discriminate].
        -- change (Sail._get_MEnvcfg_SSE (ST.register_lookup scalar_menvcfg_reg final) =
             MachineWord.N_to_word 1 0).
           rewrite Hcsr, Hvalue.
           destruct fiom, stce; apply bv_eq; vm_compute; reflexivity.
        -- change (Sail._get_MEnvcfg_PBMTE (ST.register_lookup scalar_menvcfg_reg final) =
             MachineWord.N_to_word 1 0).
           rewrite Hcsr, Hvalue.
           destruct fiom, stce; apply bv_eq; vm_compute; reflexivity.
      * exact (Hreserve_final Hreservation).
      * eapply scalar_board_counter_filter_frame_clear; [|exact Hzero].
        exact (scalar_clocked_macro_counter_frame _ _ _ _ _ _ _ _ Hclock).
      * exact (scalar_board_silent_schedule_preserves_misa board sys sys' Hsource_steps Hmisa).
      * exact (eq_trans Hmhartid_final Hmhartid).
Qed.

Theorem scalar_exact_board_observed_machine_menvcfg_update_round `{FloatOps}
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  scalar_exact_board_observed_machine_menvcfg_update_input i s (board_memory sys) ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' observation,
    final_mem = board_memory sys' /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h (sys_ram sys) observation h' (sys_ram sys') /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome observation) /\
    scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' h' final /\
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys' h' final.
Proof.
  intros (Hinvariant & Hpmm) Hadmit Hrun.
  destruct (scalar_exact_board_observed_machine_menvcfg_update_retires
    initial_ram disk sectors i sys h s waiting final final_mem trace Hinvariant Hadmit Hrun)
    as (operand & rd & immediate & modify & txns & tlb & ic & cs'
      & _ & Hsource & Hobserved & Hclock & Hnext & _ & Hmem & _ & _ & _ & Hcontrols).
  assert (Hpmm_next : scalar_pmm_disabled final PrivM).
  { unfold scalar_pmm_disabled in *.
    rewrite Hcontrols; [exact Hpmm | simpl; tauto | discriminate]. }
  set (after := scalar_menvcfg_update_after h operand modify (clint_mtime (sys_clint sys)) cs').
  set (h' := set_sbuf (retire_to
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) after) rd (scalar_csrrw_menvcfg_old h rd))
    (bv_add_Z (hart_pc h) 4)) []).
  exists (scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))), h',
    (mkHartMacroObservation HRetired txns).
  exact (conj Hmem (conj Hsource (conj Hobserved (conj Hclock (conj Hnext Hpmm_next))))).
Qed.
