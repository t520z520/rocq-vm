(** * Recover a typed retirement body and its served source fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import MachineWord Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessUpdateMip ScalarAccessObservedRetirementActive
  ScalarAccessSampledActiveInversion ScalarAccessActiveFetchInversion ScalarAccessActiveFetchInstructionBits
  ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaObservedTrapFetchMatch ScalarAccessBoardExactPmaRetiredNoInterrupt.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Lemma sail_architectural_retirement_step_has_info initial step :
  sail_architectural_outcome initial step = Some HRetired ->
  exists info, step = ST.Step_Execute (ST.Retire_Success tt, info).
Proof.
  destruct step as [[irq priv]|trigger|trigger|ext_fault|fault|[result info]|reason];
    cbn [sail_architectural_outcome]; try discriminate.
  - destruct result as [[]|instr|reason|[]|[]|[[priv ctx] pc]|trigger|[]|ctrl|data|[]];
      cbn; try discriminate.
    + intro Hretired. now exists info.
    + destruct reason; discriminate.
  - destruct reason; discriminate.
Qed.

Theorem scalar_exact_board_reachable_observed_retirement_fetch_witness `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state irq in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  hart_wait h = false /\
  exists info executed t_irq t_dispatch t_active fetch_txns source result tlb fetched t_fetch,
    sail_run handle (Sail.update_mip tt) (s, mem) tt (irq, mem) t_irq /\
    ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt /\
    sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) t_dispatch /\
    sail_run handle (Sail.run_hart_active step_no)
      (sampled, mem) (ST.Step_Execute (ST.Retire_Success tt, info)) executed t_active /\
    sail_macro_observation handle step_no false initial s mem waiting trace
      (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) /\
    Forall scalar_ram_load_store_success fetch_txns /\
    scalar_exact_board_fetch_match h sampled rom ram fetch_txns source result tlb fetched t_fetch.
Proof.
  intros board handle rom ram mem irq sampled initial (Hreach & Hcoherent & Hboundary)
    Hactual Hretired.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (scalar_source_hart_active_from_retirement handle step_no false h s mem
    waiting trace Hhart Hretired) as Hwait.
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final
    final_mem trace Hboundary Hwait Hactual Hretired) as Hnone.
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
  destruct (ScalarAccessBoardExactPmaObservedTrapFetchMatch.scalar_active_dispatch_prefix_from_observed_body
    board step_no false s mem irq mem active_regs active_mem observed t_irq t_active
    Hirq Hirq_active Hactive_run) as (prefix & Hcanonical_prefix).
  destruct Hretired as (old_obs & (Hinitial & (old_step & middle & before & after & Hprefix & Htrace & ->))
    & Houtcome).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hprefix Hcanonical_prefix) as (Hstep & _).
  subst old_step.
  destruct (sail_architectural_retirement_step_has_info initial observed Houtcome) as [info ->].
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hlegal Hcoherent Haligned)
    as (fetch_txns & source & result & tlb & fetched & t_fetch & Hsafe & Hmatch).
  pose proof Hmatch as (_ & _ & _ & Hcanonical_fetch & _).
  destruct (sail_scalar_run_hart_active_fetch_inversion board step_no sampled mem t_dispatch
    (ST.Step_Execute (ST.Retire_Success tt, info)) (active_regs, active_mem) t_active Hdispatch Hactive_run)
    as (actual_fetched & actual_result & actual_trace & Hactual_fetch).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual_fetch Hcanonical_fetch)
    as (-> & -> & ->).
  split; [exact Hwait|].
  exists info, (active_regs, active_mem), t_irq, t_dispatch, t_active, fetch_txns, source,
    result, tlb, fetched, t_fetch.
  split; [exact Hirq|]. split; [exact Hirq_active|]. split; [exact Hdispatch|]. split; [exact Hactive_run|].
  split.
  { split; [exact Hinitial|].
    exists (ST.Step_Execute (ST.Retire_Success tt, info)), middle, before, after.
    exact (conj Hprefix (conj Htrace eq_refl)). }
  exact (conj Hsafe Hmatch).
Qed.

Theorem scalar_exact_board_reachable_observed_retirement_fetch_bits `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  hart_wait h = false /\
  exists info fetch_txns tlb ic fetched t_fetch,
    sail_macro_observation handle step_no false initial s mem waiting trace
      (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) /\
    Forall scalar_ram_load_store_success fetch_txns /\
    ((exists raw,
      ST.instr_info_compressed info = false /\
      ST.instr_info_instbits info = raw /\
      scalar_exact_board_fetch_match h sampled rom ram fetch_txns
        (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch) \/
     (exists half,
      ST.instr_info_compressed info = true /\
      ST.instr_info_instbits info = bv_zero_extend 32 half /\
      scalar_exact_board_fetch_match h sampled rom ram fetch_txns
        (FetchOk 2 (zext32 half) (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched t_fetch)).
Proof.
  intros board handle rom ram mem sampled initial Hinvariant Hactual Hretired.
  destruct (scalar_exact_board_reachable_observed_retirement_fetch_witness
    initial_ram disk sectors sys h s step_no waiting final final_mem trace Hinvariant Hactual Hretired)
    as (Hwait & info & executed & t_irq & t_dispatch & t_active & fetch_txns & source &
      result & tlb & fetched & t_fetch & _ & _ & Hdispatch & Hrun & Hobserve & Hsafe & Hmatch).
  pose proof Hmatch as (_ & _ & Hagree & Hfetch & _).
  destruct (sail_scalar_run_hart_active_fetch_bits board step_no sampled mem fetched mem
    result t_dispatch t_fetch executed t_active (ST.Step_Execute (ST.Retire_Success tt, info))
    Hdispatch Hfetch Hrun) as [(raw & -> & Hcompressed & Hbits)| (half & -> & Hcompressed & Hbits)].
  - inversion Hagree as [lo tlb' ic | word tlb' ic | exc va tlb' trap Htrap].
    subst source word.
    split; [exact Hwait|].
    exists info, fetch_txns, tlb, ic, fetched, t_fetch.
    split; [exact Hobserve|]. split; [exact Hsafe|].
    left. exists raw. exact (conj Hcompressed (conj Hbits Hmatch)).
  - inversion Hagree as [lo tlb' ic | word tlb' ic | exc va tlb' trap Htrap].
    subst source lo.
    split; [exact Hwait|].
    exists info, fetch_txns, tlb, ic, fetched, t_fetch.
    split; [exact Hobserve|]. split; [exact Hsafe|].
    right. exists half. exact (conj Hcompressed (conj Hbits Hmatch)).
Qed.
