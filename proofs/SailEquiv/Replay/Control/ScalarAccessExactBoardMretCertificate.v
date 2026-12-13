(** * Exact board safety for successful MRET through ordinary Bare RAM fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro TryStepSuccess MacroSchedule ClockBridge PCBridge ActiveOpImm MachineRegisterEquiv IrqEquivTimerProfile
  PrivEquiv_MretSret PrivEquiv_MretSretMacro SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessInterruptSlot16Trace ScalarAccessOrdinaryPendingSetSlot16Trace
  ScalarAccessExactBoardBareFetchSlot16Trace ScalarAccessUpdateMipRegisterFrame
  ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessPmaRangeComposition
  ScalarAccessMretSlot16Trace ScalarAccessActiveBaseSlot16Trace ScalarAccessTryStepSlot16Trace
  ScalarAccessClockSlot16Trace ScalarAccessUpdateMipSlot16Trace ScalarAccessRetiredMacro SailIrqUpdate.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.
Import ListNotations.

Theorem sail_scalar_certify_exact_board_mret_round_with_endpoint
    ram_size cs rom ram i s s_irq fetched fetched_mem reentrant ti td tr tf :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state s_irq in
  let bits := Z_to_bv 32 0x30200073 in
  let info := active_base_instruction_info sampled bits (ST.MRET tt) reentrant in
  let mpp := match priv_of_bv (bv_extract 11 2 (ST.register_lookup mstatus_reg s)) with
     | Some p => p | None => PrivU end in
  input_tick i = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  bv_extract 11 2 (ST.register_lookup mstatus_reg s) <> Z_to_bv 2 2 ->
  bv_bit (ST.register_lookup mstatus_reg s) 39 = false ->
  bv_bit (ST.register_lookup SailPostlude.sail_misa_reg s) 20 = true ->
  epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg s) (ST.register_lookup mepc_reg s) ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  scalar_exact_board_bare_ram_fetch_domain ram_size cs PrivM s ram ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  sail_run effects (Sail.dispatchInterrupt ST.Machine) (sampled, mem) None (sampled, mem) td ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (sampled, mem) reentrant (sampled, mem) tr ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base bits) (fetched, fetched_mem) tf ->
  (exists body tb,
    sail_run effects (Sail.run_hart_active (input_step_no i)) (sampled, mem)
      (ST.Step_Execute (ST.Retire_Success tt, info)) (body, mem) tb /\
    ST.register_lookup sail_priv_reg body = sail_privilege_of mpp) /\
  scalar_pmp_slot16_round_safe ram_size i s mem /\
  exists final trace, sail_macro_step effects (input_step_no i) (input_exit_wait i)
    (input_tick i) s mem false final mem trace /\
    ST.register_lookup sail_priv_reg final = sail_privilege_of mpp.
Proof.
  intros board effects mem sampled bits info mpp Htick HS Hactive Htrigger Hpriv Hmpp Hmpv Hu
    Halign Help Hdomain Hupdate Hdispatch Hreenter Hfetch.
  pose proof (sail_scalar_sample_after_update_mip_preserves_misa board s mem s_irq ti HS Hupdate) as HS_sampled.
  assert (Hframe : forall r : ST.register, ST.R_bitvector_64 ST.mip <> r ->
      sail_minstret_increment_reg <> r ->
      ST.register_lookup r sampled = ST.register_lookup r s).
  { intros r Hm Hr. unfold sampled.
    eapply sail_scalar_sample_after_update_mip_register_frame; [exact HS| | |exact Hupdate].
    - exact (PrivEquiv_MretSret.xret_register_beq_other r r_mip Hm).
    - exact (PrivEquiv_MretSret.xret_register_beq_other r sail_minstret_increment_reg Hr). }
  assert (Hpriv_sampled : ST.register_lookup sail_priv_reg sampled = ST.Machine).
  { rewrite Hframe by discriminate. exact Hpriv. }
  assert (Help_sampled : ST.register_lookup (ST.R_bitvector_1 ST.elp) sampled = ('b"0")).
  { rewrite Hframe by discriminate. exact Help. }
  pose proof (scalar_exact_board_bare_ram_fetch_domain_after_update_mip ram_size cs PrivM
    s mem s_irq ti ram HS Hupdate Hdomain) as Hsample_domain.
  destruct (sail_scalar_exact_board_bare_fetch_slot16_safe_trace_and_frame
    ram_size cs PrivM sampled rom ram _ (fetched, fetched_mem) tf Hpriv_sampled Hsample_domain Hfetch)
    as (Hfetch_frame & Hsafe_fetch).
  injection Hfetch_frame as Hfetched Hfetched_mem. subst fetched fetched_mem.
  pose proof (sail_scalar_dispatch_ordinary_slot16_safe_trace board sampled mem PrivM _ _ _
    HS_sampled Hdispatch) as Hsafe_dispatch.
  pose proof (sail_scalar_breakpoint_reentrance_slot16_safe_trace _ _ _ _ _ _ _ Hreenter)
    as Hsafe_reenter.
  rewrite <- Hpriv_sampled in Hdispatch, Hreenter.
  set (entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)).
  assert (Hentry : forall r : ST.register, ST.R_bitvector_64 ST.nextPC <> r ->
      ST.R_bitvector_64 ST.mip <> r -> sail_minstret_increment_reg <> r ->
      ST.register_lookup r entry = ST.register_lookup r s).
  { intros r Hpc Hm Hr. unfold entry, put_sail_nextpc.
    rewrite register_lookup_set_other.
    - now apply Hframe.
    - exact (PrivEquiv_MretSret.xret_register_beq_other r sail_nextpc_reg Hpc). }
  assert (Hp : ST.register_lookup sail_priv_reg entry = ST.Machine)
    by (rewrite Hentry by discriminate; exact Hpriv).
  assert (Hm : bv_extract 11 2 (ST.register_lookup mstatus_reg entry) <> Z_to_bv 2 2)
    by (rewrite Hentry by discriminate; exact Hmpp).
  assert (Hv : bv_bit (ST.register_lookup mstatus_reg entry) 39 = false)
    by (rewrite Hentry by discriminate; exact Hmpv).
  assert (Hum : bv_bit (ST.register_lookup SailPostlude.sail_misa_reg entry) 20 = true)
    by (rewrite Hentry by discriminate; exact Hu).
  assert (Ha : epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg entry) (ST.register_lookup mepc_reg entry))
    by (rewrite !Hentry by discriminate; exact Halign).
  destruct (sail_execute_mret_slot16_safe entry Hp Hm Hv Hum Ha) as (te & body & Hexec & Hsafe_exec).
  destruct (sail_execute_MRET_runs entry Hp Hm Hv Hum Ha)
    as (te' & body' & Hexec' & _ & Hnewpriv & _ & Hbody_frame).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexec' Hexec) as (_ & -> & _).
  assert (Hnew : ST.register_lookup sail_priv_reg body = sail_privilege_of mpp).
  { unfold mpp. rewrite <- Hentry by discriminate. exact Hnewpriv. }
  assert (Hbody_active : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt)
    by (rewrite Hbody_frame, Hentry by discriminate; exact Hactive).
  assert (Hbody_trigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None)
    by (rewrite Hbody_frame, Hentry by discriminate; exact Htrigger).
  assert (Hdecode : sail_run effects (Sail.ext_decode bits) (sampled, mem) (ST.MRET tt) (sampled, mem) []).
  { unfold bits. rewrite sail_decode_mret. constructor. }
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hexec) as Hexec_physical.
  destruct (sail_run_hart_active_scalar_base_slot16_safe effects
    ltac:(intros T e [regs memory]; reflexivity) ltac:(reflexivity) ltac:(reflexivity)
    sampled mem sampled mem sampled mem body mem (input_step_no i) bits (ST.MRET tt)
    reentrant td tr tf [] te (outcome := ST.Retire_Success tt)
    Hdispatch Hreenter Hfetch Hdecode Help_sampled I Hexec_physical
    Hsafe_dispatch Hsafe_reenter Hsafe_fetch (Forall_nil _) Hsafe_exec)
    as (tb & Hbody & Hsafe_body).
  split; [exists body, tb; exact (conj Hbody Hnew)|].
  pose proof (sail_scalar_update_mip_slot16_safe_trace board s mem tt (s_irq, mem) ti HS Hupdate) as Hsafe_update.
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_hart_state_reg s_irq eq_refl).
    change (ST.register_lookup SailPostlude.sail_hart_state_reg sampled = ST.HART_ACTIVE tt).
    rewrite Hframe by discriminate. exact Hactive. }
  apply ScalarAccessRetiredMacro.scalar_run_register_handler in Hupdate, Hbody.
  destruct (sail_try_step_success_from_hart_state_slot16_safe effects (input_step_no i) (input_exit_wait i)
    s mem s_irq mem body mem (ST.HART_ACTIVE tt) info ti tb Hupdate Hactive_irq Hbody
    Hbody_active Hbody_trigger Hsafe_update Hsafe_body) as (expected & Hexpected & Hsafe_expected).
  apply (proj2 (ScalarAccessRetiredMacro.scalar_run_register_handler board _ _ _ _ _ _)) in Hexpected.
  destruct (ScalarAccessClockSlot16Trace.scalar_pmp_slot16_clock_run reject_effects
    (successful_try_step_state body)) as (t_clock & Hclock & _).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hclock) as Hclock_physical.
  assert (Hcanonical : sail_macro_step effects (input_step_no i) (input_exit_wait i) (fun _ => true)
    s mem false (tick_clock_state (successful_try_step_state body)) mem (expected ++ (t_clock ++ []))).
  { unfold sail_macro_step, sail_macro_program.
    eapply sail_run_bind; [exact Hexpected|].
    cbn beta. eapply sail_run_bind; [exact Hclock_physical|constructor]. }
  split.
  - intros waiting final final_mem trace Hrun. rewrite Htick in Hrun.
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hcanonical)
      as (-> & _ & _ & _).
    exact (sail_scalar_macro_append_clock_slot16_safe board (input_step_no i)
      (input_exit_wait i) s mem false (successful_try_step_state body) mem expected
      final final_mem trace Hexpected Hsafe_expected Hrun).
  - exists (tick_clock_state (successful_try_step_state body)), (expected ++ (t_clock ++ [])).
    split.
    + rewrite Htick. exact Hcanonical.
    + change (ST.register_lookup sail_priv_reg (SailPostlude.account_dispatch_state true
        (put_sail_pc body (sail_nextpc body))) = sail_privilege_of mpp).
      rewrite SailPostlude.account_dispatch_state_lookup_other by reflexivity.
      unfold put_sail_pc. now rewrite register_lookup_set_other by reflexivity.
Qed.

Theorem sail_scalar_certify_exact_board_mret_round_from_phases
    ram_size cs rom ram i s s_irq fetched fetched_mem reentrant ti td tr tf :
  let board := sail_rva20s64_board_config ram_size in
  let effects := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state s_irq in
  let bits := Z_to_bv 32 0x30200073 in
  let info := active_base_instruction_info sampled bits (ST.MRET tt) reentrant in
  let mpp := match priv_of_bv (bv_extract 11 2 (ST.register_lookup mstatus_reg s)) with
     | Some p => p | None => PrivU end in
  input_tick i = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  bv_extract 11 2 (ST.register_lookup mstatus_reg s) <> Z_to_bv 2 2 ->
  bv_bit (ST.register_lookup mstatus_reg s) 39 = false ->
  bv_bit (ST.register_lookup SailPostlude.sail_misa_reg s) 20 = true ->
  epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg s) (ST.register_lookup mepc_reg s) ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  scalar_exact_board_bare_ram_fetch_domain ram_size cs PrivM s ram ->
  sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  sail_run effects (Sail.dispatchInterrupt ST.Machine) (sampled, mem) None (sampled, mem) td ->
  sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (sampled, mem) reentrant (sampled, mem) tr ->
  sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base bits) (fetched, fetched_mem) tf ->
  (exists body tb,
    sail_run effects (Sail.run_hart_active (input_step_no i)) (sampled, mem)
      (ST.Step_Execute (ST.Retire_Success tt, info)) (body, mem) tb /\
    ST.register_lookup sail_priv_reg body = sail_privilege_of mpp) /\
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  intros board effects mem sampled bits info mpp Htick HS Hactive Htrigger Hpriv Hmpp Hmpv Hu
    Halign Help Hdomain Hupdate Hdispatch Hreenter Hfetch.
  destruct (sail_scalar_certify_exact_board_mret_round_with_endpoint
    ram_size cs rom ram i s s_irq fetched fetched_mem reentrant ti td tr tf Htick HS Hactive
    Htrigger Hpriv Hmpp Hmpv Hu Halign Help Hdomain Hupdate Hdispatch Hreenter Hfetch)
    as (Hactive_body & Hsafe & _).
  exact (conj Hactive_body Hsafe).
Qed.
