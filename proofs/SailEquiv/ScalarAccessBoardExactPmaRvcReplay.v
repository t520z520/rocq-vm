(** * Exact-PMA replay of field-certified compressed ALU rounds *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv
  IrqEquivUpdateFull MacroSchedule ICacheBoundary JumpAlignment
  RvcAddiComposition RvcEquiv_AluMacro ScalarAccessBoardDispatchRvcAluCoverage
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRvcWrite
  ScalarAccessBoardInitialBare ScalarAccessBoardReachableProfile
  ScalarAccessBoardReachableFetch BoardCurrentPcAlignment
  ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require ActualResetRHart SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_rvc_alu_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists half fetched trace,
    scalar_rvc_alu_field_coverage half /\
    sail_run handle (Sail.fetch tt)
      (sampled, mem) (ST.F_RVC half) (fetched, mem) trace).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_rvc_alu_round i sys h s :
  related sys h s ->
  scalar_exact_board_rvc_alu_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hdispatch & half & actual_fetched & actual_trace &
      (insn & body & rd & Hencoding) & Hactual).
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
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hpmp Hcoherent Haligned)
    as (txns & source & result & tlb & fetched & canonical & Htrace & Hmatch).
  unfold scalar_exact_board_fetch_match in Hmatch.
  destruct Hmatch as (Hsource & Hbus & Hagree & Hcanonical & _ & Hfetched_cache & Hframe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical Hactual)
    as (Hresult & _ & _).
  rewrite Hresult in Hagree, Hcanonical.
  inversion Hagree; subst.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 2 (BitOps.zext32 half) (decode16 half)
    tlb ic (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus) as [Hicache _].
  destruct (scalar_exact_board_rvc_write_from_matched_fetch sys h s (input_step_no i)
    txns half tlb ic insn body rd Hboundary Hwait Hnone Hencoding
    ltac:(intros Hhart Hcache Hcontrols Hmisa;
      split; [exact Hsource|]; split; [exact Hbus|];
      exists fetched, canonical; exact (conj Hcanonical (conj Hfetched_cache Hframe)))
    Htrace) as (final & trace & _ & Hrun & _ & Hclocked & Hexact).
  set (h' := set_sbuf (retire_rvc_body h body rd tlb ic) nil).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  destruct Hclocked as [[Hsource_steps _ _] _].
  exists sys', h', final, trace. split; [exact Hsource_steps|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', retire_rvc_body, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
Qed.

End Replay.
