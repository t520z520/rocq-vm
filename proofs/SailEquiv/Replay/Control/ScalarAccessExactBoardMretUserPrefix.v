(** * Extend a configured board prefix with a machine return into User mode *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule ClockBridge PrivEquiv_MretSret
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaCertifiedMatcherReplay
  ScalarAccessExactBoardMretCertificate ScalarAccessExactBoardPmpCsrWithMretReplay
  ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase
  ScalarAccessExactBoardPmpCsrWithWaitInterruptReplay
  ScalarAccessExactBoardPmpCsrWithWfiEntryReplay ScalarAccessExactBoardWfiIdleLabelledPhase
  ScalarAccessExactBoardPmpDenialEndpoint.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Lemma scalar_exact_board_mret_phase_executes_to_user i s mem :
  bv_extract 11 2 (ST.register_lookup mstatus_reg s) = Z_to_bv 2 0 ->
  scalar_exact_board_mret_round_phases i s mem ->
  exists user trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem false user mem trace /\
    ST.register_lookup sail_priv_reg user = ST.User.
Proof.
  destruct mem as [rom ram].
  intros Huser (Hexit & Htick & cs & s_irq & fetched & fetched_mem & reentrant &
    ti & td & tr & tf & HS & Hactive & Htrigger & Hpriv & Hmpp & Hmpv & Hu &
    Halign & Help & Hdomain & Hupdate & Hdispatch & Hreenter & Hfetch).
  destruct (sail_scalar_certify_exact_board_mret_round_with_endpoint
    0x80000000 cs rom ram i s s_irq fetched fetched_mem reentrant ti td tr tf Htick HS Hactive
    Htrigger Hpriv Hmpp Hmpv Hu Halign Help Hdomain Hupdate Hdispatch Hreenter Hfetch)
    as (_ & _ & user & trace & Hrun & Hpriv_user).
  exists user, trace. split; [exact Hrun|].
  rewrite Huser in Hpriv_user. exact Hpriv_user.
Qed.

Section ConfiguredPrefix.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_mret_extends_configured_prefix_to_user
    prefix prefix_boundaries s mem i :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let phases := scalar_exact_board_pmp_csr_or_mret_phases initial_ram disk sectors in
  sail_macro_schedule handle phases s0 (board_memory sys0) prefix prefix_boundaries s mem ->
  bv_extract 11 2 (ST.register_lookup mstatus_reg s) = Z_to_bv 2 0 ->
  scalar_exact_board_mret_round_phases i s mem ->
  exists user trace,
    sail_macro_schedule handle phases s0 (board_memory sys0)
      (prefix ++ [i]) (prefix_boundaries ++ [(false, user, mem, trace)]) user mem /\
    ST.register_lookup sail_priv_reg user = ST.User.
Proof.
  intros sys0 s0 phases Hprefix Hmpp Hphase.
  destruct (scalar_exact_board_mret_phase_executes_to_user i s mem Hmpp Hphase)
    as (user & trace & Hrun & Huser).
  exists user, trace. split; [|exact Huser].
  eapply scalar_exact_board_mmio_macro_schedule_append; [exact Hprefix|].
  econstructor; [exact (or_intror Hphase)|exact Hrun|constructor].
Qed.

Theorem scalar_exact_board_mret_user_pmp_denial_extends_configured_prefix
    prefix prefix_boundaries s mem iret icsr :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let s0 := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let phases := scalar_exact_board_pmp_csr_or_mret_phases initial_ram disk sectors in
  sail_macro_schedule handle phases s0 (board_memory sys0) prefix prefix_boundaries s mem ->
  bv_extract 11 2 (ST.register_lookup mstatus_reg s) = Z_to_bv 2 0 ->
  scalar_exact_board_mret_round_phases iret s mem ->
  input_exit_wait icsr = false ->
  input_tick icsr = (fun _ => true) ->
  (forall user trace,
    sail_macro_step handle (input_step_no iret) (input_exit_wait iret) (input_tick iret)
      s mem false user mem trace ->
    ST.register_lookup sail_priv_reg user = ST.User ->
    scalar_exact_board_privilege_denied_pmp_bare_round_phases icsr user mem) ->
  exists user trapped t_ret t_csr,
    sail_macro_schedule handle phases s0 (board_memory sys0)
      (prefix ++ [iret; icsr])
      (prefix_boundaries ++ [(false, user, mem, t_ret); (false, trapped, mem, t_csr)])
      trapped mem /\
    ST.register_lookup sail_priv_reg user = ST.User.
Proof.
  intros sys0 s0 phases Hprefix Hmpp Hphase Hexit Htick Hnext.
  destruct (scalar_exact_board_mret_phase_executes_to_user iret s mem Hmpp Hphase)
    as (user & t_ret & Hrun & Huser).
  pose proof (Hnext user t_ret Hrun Huser) as Hdenied.
  destruct (scalar_exact_board_privilege_denied_pmp_executes_to_trap icsr user mem Htick Hdenied)
    as (trapped & t_csr & Htrap).
  exists user, trapped, t_ret, t_csr. split; [|exact Huser].
  eapply scalar_exact_board_mmio_macro_schedule_append; [exact Hprefix|].
  econstructor; [exact (or_intror Hphase)|exact Hrun|].
  econstructor; [|exact Htrap|constructor].
  unfold phases, scalar_exact_board_pmp_csr_or_mret_phases,
    scalar_exact_board_pmp_csr_or_wfi_entry_phases,
    scalar_exact_board_pmp_csr_or_wait_or_interrupt_phases,
    scalar_exact_board_pmp_csr_or_wait_idle_phases,
    scalar_exact_board_pmp_csr_or_privilege_denied_phases.
  left. left. left. left. right.
  exact (conj Hexit (conj Htick (or_introl Hdenied))).
Qed.
End ConfiguredPrefix.
