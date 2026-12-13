(** * Exact board safety for actual WFI entry through ordinary Bare RAM fetch *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun MacroSchedule
  ClockBridge PCBridge ActiveOpImm MachineRegisterEquiv IrqEquivTimerProfile
  WfiEquiv_ActiveBody SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessInterruptSlot16Trace ScalarAccessOrdinaryPendingSetSlot16Trace
  ScalarAccessExactBoardBareFetchSlot16Trace ScalarAccessUpdateMipRegisterFrame
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessWfiEntrySlot16Trace
  ScalarAccessWfiEntryActiveSlot16Trace.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem sail_scalar_certify_exact_board_wfi_entry_round_from_phases
    ram_size cs rom ram i s s_irq fetched fetched_mem pm reentrant ti t_dispatch t_reenter t_fetch :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state s_irq in
  input_tick i = (fun _ => true) ->
  pm = PrivM \/ pm = PrivS ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup sail_priv_reg s = sail_privilege_of pm ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  sail_run effects (Sail.dispatchInterrupt (sail_privilege_of pm)) (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint (sail_privilege_of pm))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base wfi_base_word) (fetched, fetched_mem) t_fetch ->
  scalar_exact_board_bare_ram_fetch_domain ram_size cs pm s ram ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  (exists trace, sail_run effects (Sail.run_hart_active (input_step_no i)) (sampled, mem)
    (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI,
      active_base_instruction_info sampled wfi_base_word (ST.WFI tt) reentrant))
    (put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4), mem) trace) /\
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros board effects mem sampled Htick Hpm HS Hactive Hpriv Hupdate Hdispatch Hreenter Hfetch Hdomain Help.
  pose proof (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti HS Hupdate) as HS_sampled.
  assert (Hpriv_sampled : ST.register_lookup sail_priv_reg sampled = sail_privilege_of pm).
  { unfold sampled.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      sail_priv_reg HS eq_refl eq_refl Hupdate).
    exact Hpriv. }
  assert (Help_sampled : ST.register_lookup (ST.R_bitvector_1 ST.elp) sampled = ('b"0")).
  { unfold sampled.
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
      (ST.R_bitvector_1 ST.elp) HS eq_refl eq_refl Hupdate).
    exact Help. }
  pose proof (scalar_exact_board_bare_ram_fetch_domain_after_update_mip
    ram_size cs pm s mem s_irq ti ram HS Hupdate Hdomain) as Hsample_domain.
  destruct (sail_scalar_exact_board_bare_fetch_slot16_safe_trace_and_frame
    ram_size cs pm sampled rom ram _ (fetched, fetched_mem) t_fetch Hpriv_sampled Hsample_domain Hfetch)
    as (Hframe & Hsafe_fetch).
  injection Hframe as Hfetched Hfetched_mem. subst fetched fetched_mem.
  pose proof (sail_scalar_dispatch_ordinary_slot16_safe_trace board sampled mem pm _ _ _
    HS_sampled Hdispatch) as Hsafe_dispatch.
  pose proof (sail_scalar_breakpoint_reentrance_slot16_safe_trace _ _ _ _ _ _ _ Hreenter)
    as Hsafe_reenter.
  rewrite <- Hpriv_sampled in Hdispatch, Hreenter.
  assert (Hmodes : ST.register_lookup sail_priv_reg sampled = ST.Machine \/
       ST.register_lookup sail_priv_reg sampled = ST.Supervisor).
  { rewrite Hpriv_sampled. destruct Hpm as [-> | ->]; [left | right]; reflexivity. }
  destruct (sail_scalar_wfi_entry_active_slot16_safe board (input_step_no i) sampled mem
    reentrant t_dispatch t_reenter t_fetch Hmodes Hdispatch Hreenter Hfetch Help_sampled
    Hsafe_dispatch Hsafe_reenter Hsafe_fetch) as (tb & Hbody & Hsafe_body).
  split; [now exists tb|].
  eapply sail_scalar_certify_wfi_entry_round_slot16_from_phases; eassumption.
Qed.
