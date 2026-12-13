(** * Recover a served source fetch from the observed synchronous macro *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values MachineWord Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailRunDeterminism
  SailStepObservation SailMacroOutcome BoundaryOutcomeAgreement SailPhysicalBus SailScalarPhysicalBus
  HartStateEquiv ClockBridge IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessPmaRangeComposition
  ScalarAccessSampledActiveInversion ScalarAccessActiveFetchInversion ScalarAccessUpdateMip
  ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaObservedActive
  ScalarAccessBoardExactPmaRetiredNoInterrupt.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma scalar_active_dispatch_prefix_from_observed_body bcfg step_no exit_wait
    s mem irq irq_mem body body_mem observed t_irq t_active :
  let effects := sail_scalar_physical_effects bcfg in
  sail_run effects (Sail.update_mip tt) (s, mem) tt (irq, irq_mem) t_irq ->
  ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt ->
  sail_run effects (Sail.run_hart_active step_no) (sample_retirement_state irq, irq_mem)
    observed (body, body_mem) t_active ->
  exists prefix, sail_run effects (sail_try_step_dispatch step_no exit_wait)
    (s, mem) observed (body, body_mem) prefix.
Proof.
  intros effects Hirq Hactive Hbody.
  destruct (SailPostlude.sail_read_reg_runs reject_effects irq sail_priv_reg) as (tp & Hp).
  destruct (sail_retire_gate_runs reject_effects irq (ST.register_lookup sail_priv_reg irq))
    as (tg & Hg).
  assert (Hactive_sample : ST.register_lookup SailPostlude.sail_hart_state_reg
      (sample_retirement_state irq) = ST.HART_ACTIVE tt).
  { now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (SailPostlude.sail_read_reg_runs reject_effects (sample_retirement_state irq)
    SailPostlude.sail_hart_state_reg) as (th & Hh).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical bcfg irq_mem _ _ _ _ _ _ Hp) as Hp_board.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical bcfg irq_mem _ _ _ _ _ _ Hg) as Hg_board.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical bcfg irq_mem _ _ _ _ _ _ Hh) as Hh_board.
  unfold sail_try_step_dispatch. eexists.
  eapply sail_run_bind.
  { eapply sail_run_bind; [exact Hirq|exact Hp_board]. }
  eapply sail_run_bind; [exact Hg_board|].
  eapply sail_run_bind.
  { eapply sail_run_bind; [|exact Hh_board].
    econstructor; [reflexivity|constructor]. }
  rewrite Hactive_sample. exact Hbody.
Qed.

Theorem scalar_exact_board_reachable_observed_sync_trap_fetch_matches `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace cause trap_address :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state irq in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  hart_wait h = false /\
  exists observed executed t_irq t_dispatch t_active fetch_txns source result tlb fetched t_fetch,
    sail_run handle (Sail.update_mip tt) (s, mem) tt (irq, mem) t_irq /\
    ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt /\
    sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) t_dispatch /\
    sail_run handle (Sail.run_hart_active step_no) (sampled, mem) observed executed t_active /\
    sail_macro_observation handle step_no false initial s mem waiting trace
      (observe_sail_macro_outcome initial false waiting observed) /\
    sail_architectural_outcome initial observed = Some (HTrap false cause trap_address) /\
    Forall scalar_ram_load_store_success fetch_txns /\
    scalar_exact_board_fetch_match h sampled rom ram fetch_txns source result tlb fetched t_fetch.
Proof.
  intros rom ram mem irq sampled initial (Hreach & Hcoherent & Hboundary) Hactual Hobserve.
  pose proof (scalar_exact_board_synchronous_trap_starts_active 0x80000000 sys h s step_no
    waiting final final_mem trace cause trap_address Hboundary Hactual Hobserve) as Hwait.
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt sys h s step_no
    waiting final final_mem trace cause trap_address Hboundary Hwait Hactual Hobserve) as Hnone.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @Operators_mwords.eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
      (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa; reflexivity).
  destruct (sail_scalar_update_mip_and_sampled_dispatch_none 0x80000000 sys step_no false
    h s mem Hhart HS (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) Hnone)
    as (t_irq & t_dispatch & Hirq & Hdispatch & Hsampled).
  pose proof (R_hart_active h sampled Hsampled Hwait) as Hactive.
  assert (Hirq_active : ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt).
  { unfold sampled in Hactive. now rewrite sample_retirement_lookup_other in Hactive by reflexivity. }
  destruct (sail_macro_sampled_active_inversion board step_no false (fun _ => true)
    s mem irq waiting final final_mem trace t_irq Hirq Hactive Hactual)
    as (observed & (active_regs, active_mem) & t_active & Hactive_run).
  destruct (scalar_active_dispatch_prefix_from_observed_body board step_no false
    s mem irq mem active_regs active_mem observed t_irq t_active Hirq Hirq_active Hactive_run)
    as (prefix & Hcanonical_prefix).
  destruct Hobserve as (old_obs & (Hinitial & (old_step & middle & before & after & Hprefix & Htrace & ->))
    & Houtcome).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hprefix Hcanonical_prefix)
    as (Hstep & _).
  subst old_step.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hlegal Hcoherent Haligned)
    as (fetch_txns & source & result & tlb & fetched & t_fetch & Hsafe & Hmatch).
  pose proof Hmatch as (_ & _ & _ & Hcanonical_fetch & _).
  destruct (sail_scalar_run_hart_active_fetch_inversion board step_no sampled mem t_dispatch
    observed (active_regs, active_mem) t_active Hdispatch Hactive_run)
    as (actual_fetched & actual_result & actual_trace & Hactual_fetch).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual_fetch Hcanonical_fetch)
    as (-> & -> & ->).
  split; [exact Hwait|].
  exists observed, (active_regs, active_mem), t_irq, t_dispatch, t_active, fetch_txns, source,
    result, tlb, fetched, t_fetch.
  split; [exact Hirq|]. split; [exact Hirq_active|]. split; [exact Hdispatch|]. split; [exact Hactive_run|].
  split.
  { split; [exact Hinitial|].
    exists observed, middle, before, after.
    exact (conj Hprefix (conj Htrace eq_refl)). }
  exact (conj Houtcome (conj Hsafe Hmatch)).
Qed.
