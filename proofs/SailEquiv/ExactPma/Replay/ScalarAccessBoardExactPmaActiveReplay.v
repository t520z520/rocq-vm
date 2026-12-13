(** * Exact-PMA replay of encoded base ALU and fetch-fault rounds *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv
  IrqEquivUpdateFull MacroSchedule ICacheBoundary JumpAlignment
  DecodedBaseALU RvcBaseHalfwordFamilies ScalarAccessBoardExactPma
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaBaseAlu ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule
  ScalarAccessBoardRelatedReplay ScalarAccessSourceBoardMacro
  ScalarAccessBoardReachableProfile ScalarAccessBoardReachableFetch BoardCurrentPcAlignment
  DirectRelaxedBoard.
From RocqVMProofs.SailEquiv Require ActualResetRHart SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_base_alu_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists c rd fetched trace, sail_run handle (Sail.fetch tt)
    (sampled, mem) (ST.F_Base (encode_base_alu c rd)) (fetched, mem) trace).

Definition scalar_exact_board_active_admissible i s mem : Prop :=
  (scalar_exact_board_fetch_fault_admissible i s mem \/
   scalar_exact_board_base_alu_admissible i s mem)%type.

Section ActiveReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_base_alu_round i sys h s :
  related sys h s ->
  scalar_exact_board_base_alu_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hdispatch & c & rd & fetched & fetch_trace & Hfetch).
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
  assert (Hwait : hart_wait h = false).
  { exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive). }
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  pose proof Hreach as Hprofile.
  unfold scalar_board_reset_sys in Hprofile.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys h Hprofile Hlookup) as (_ & Hpaging & Hsatp & _ & Hpmp).
  destruct (reachable_board_current_pc_bit0_clear board ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys eq_refl Hprofile) as [_ Hpc].
  pose proof (scalar_pc_half_alignment_of_bit0_clear (hart_pc h) (Hpc 0%nat h Hlookup)) as Haligned.
  destruct (scalar_exact_board_base_alu_actual_sampled_fetch sys h s (input_step_no i)
    c rd (encode_base_alu c rd) Hboundary Hwait Hnone eq_refl Hpaging Hsatp Hpmp
    Hcoherent Haligned (ex_intro _ fetched (ex_intro _ fetch_trace Hfetch)))
    as (txns & tlb & ic & final & trace & Hmain & Hrun & Houtcome & Hclocked & Hexact & Hcache).
  set (h' := set_sbuf (retire_base_alu h c rd tlb ic 4) nil).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  destruct Hclocked as [[Hsource _ _] _].
  exists sys', h', final, trace. split; [exact Hsource|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', retire_base_alu, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hcache.
Qed.

Theorem realize_exact_board_active_schedule s mem inputs boundaries sf memf :
  sail_macro_schedule handle scalar_exact_board_active_admissible s mem inputs boundaries sf memf ->
  forall sys h,
    mem = board_memory sys ->
    related sys h s ->
    exists sysf hf,
      scalar_board_related_sail_replay board related sys h s inputs boundaries sysf hf /\
      related sysf hf sf /\ memf = board_memory sysf.
Proof.
  apply (realize_covered_sail_board_schedule_related board related scalar_exact_board_active_admissible).
  intros i sys h s0 waiting s' mem' trace Hrelated [Hfault | Halu] Hactual.
  - pose proof Hfault as (Hexit & Htick & _).
    destruct (scalar_exact_board_match_fetch_fault_round initial_ram disk sectors
      i sys h s0 waiting s' mem' trace Hrelated Hfault Hactual)
      as (sys1 & h1 & (Hclocked & _) & Hnext & _).
    destruct Hclocked as [[Hsource [waiting1 [trace1 Hrun]] _] _].
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, s', waiting1, trace1. exact (conj Hsource (conj Hrun Hnext)).
  - pose proof Halu as (Hexit & Htick & _).
    destruct (scalar_exact_board_base_alu_round i sys h s0 Hrelated Halu)
      as (sys1 & h1 & final & trace1 & Hsource & Hrun & Hnext).
    split; [exact Hexit|]. split; [exact Htick|].
    exists sys1, h1, final, false, trace1. exact (conj Hsource (conj Hrun Hnext)).
Qed.

Theorem realize_exact_board_active_schedule_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_active_admissible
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
  destruct (realize_exact_board_active_schedule s0 (board_memory sys0)
    inputs boundaries sf memf Hschedule sys0 h0 eq_refl Hinitial)
    as (sysf & hf & Hreplay & Hfinal & Hmem).
  exists sysf, hf. split; [exact Hreplay|]. split; [|now split].
  eapply scalar_board_related_replay_has_relaxed_source_schedule; [reflexivity|exact Hreplay].
Qed.

End ActiveReplay.
