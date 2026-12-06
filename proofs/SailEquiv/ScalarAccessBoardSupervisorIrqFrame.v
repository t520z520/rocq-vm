(** * Architectural and board state after an actual delegated supervisor interrupt trap *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge ClockBridge PCBridge
  HartStateEquiv FenceEquiv WfiEquiv_EntryMacro EcallEbreakEquiv
  IrqEquivSelect IrqEquivMtiFullState IrqEquivTrapBoundary IrqEquivUpdateFull
  IrqEquivSourceMipBridge IrqEquivTimerProfile TrapEquivProjection TrapEquivMtiRun
  SailBoardInputs ClintEquiv_Profile SigEquiv ScalarAccessUpdateMip
  ScalarAccessBoardBoundary ScalarAccessSourceBoardMacro
  ScalarAccessBoardControls ScalarAccessBoardSoftwareMip ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessTrappedMacro ScalarAccessSupervisorTrap ScalarAccessSupervisorInterruptRun ScalarAccessSupervisorIrqHart SailPhysicalBus.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Ltac supervisor_irq_frame :=
  apply supervisor_interrupt_store_state_frame; discriminate.

Local Ltac supervisor_irq_committed_frame :=
  unfold interrupt_try_step_state, put_sail_pc, put_sail_nextpc;
  rewrite SailPostlude.sail_postlude_dispatch_lookup_other, !register_lookup_set_other
    by reflexivity; supervisor_irq_frame.

Theorem scalar_supervisor_irq_board_postlude_frame `{FloatOps} ram_size sys h s (step_no : Z) irq :
  let board := sail_rva20s64_board_config ram_size in
  let code := interrupt_code irq in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let inner := supervisor_interrupt_store_state sampled (hart_priv h) (sail_pc sampled)
    (Sail.interruptType_bits_forwards (sail_interrupt_of irq)) in
  let next := apply_trap h true code (Z_to_bv 64 0) in
  let committed := interrupt_try_step_state (put_sail_nextpc inner (hart_pc next)) in
  let final := tick_clock_state committed in
  let sys' := scalar_source_board_tick (scalar_source_board next sys (sys_ram sys)) in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  (negb (bool_decide (hart_priv h = PrivM)) &&
    bv_bit (csr_mideleg (hart_csr h)) (Z.to_N code))%bool = true ->
  hart_wait h = false ->
  R_hart (trap_body_hart h true code (Z_to_bv 64 0))
    (put_sail_pc inner (hart_pc (trap_body_hart h true code (Z_to_bv 64 0)))) ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s) ST.Supervisor = ('b"0") ->
  R_hart next final /\
  R_sail_board_devices sys' final /\
  R_scalar_direct_translation_cache (hart_tlb next) final /\
  scalar_board_controls_preserved s final /\
  scalar_mip_software_frame (hart_csr next) final.
Proof.
  intros board code s_irq sampled inner next committed final sys' Hboundary HS Hdeleg Hwait
    Hbody Hfilter.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware].
  assert (Hnext : next = tick_waiting_hart (trap_body_hart h true code (Z_to_bv 64 0))).
  { unfold next, apply_trap, trap_body_hart.
    destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) true code
      (Z_to_bv 64 0)) as [[priv' pc'] cs'].
    unfold tick_waiting_hart. rewrite Hwait. reflexivity. }
  assert (Hbody_pc : hart_pc next = hart_pc (trap_body_hart h true code (Z_to_bv 64 0))).
  { rewrite Hnext. reflexivity. }
  assert (Hpriv : ST.register_lookup sail_priv_reg committed = ST.Supervisor).
  { unfold committed, interrupt_try_step_state, put_sail_pc, put_sail_nextpc.
    rewrite SailPostlude.sail_postlude_dispatch_lookup_other, !register_lookup_set_other
      by reflexivity.
    unfold inner, supervisor_interrupt_store_state. cbn beta zeta.
    apply register_lookup_set_same. }
  assert (Hfilter_final : Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) committed)
      (ST.register_lookup sail_priv_reg committed) = ('b"0")).
  { rewrite Hpriv.
    assert (Hcfg : ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) committed =
      ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) sampled).
    { unfold committed, inner. supervisor_irq_committed_frame. }
    rewrite Hcfg. unfold sampled, s_irq.
    now rewrite sample_retirement_lookup_other, ScalarAccessUpdateMip.scalar_mip_update_lookup
      by reflexivity. }
  assert (Hfinal : R_hart next final).
  { unfold final. rewrite Hnext at 1. apply R_hart_waiting_tick; [|exact Hfilter_final].
    unfold committed. apply R_hart_nonretiring_pc_commit. now rewrite Hbody_pc. }
  assert (Hdev_sample : R_sail_board_devices sys sampled).
  { assert (Hdev_irq : R_sail_board_devices sys s_irq).
    { unfold s_irq. now apply scalar_update_mip_preserves_board_devices. }
    destruct Hdev_irq as [Hclint Hsig]. constructor.
    - destruct Hclint as [Hmsip Hcmp Htime]. constructor;
        unfold sampled; rewrite sample_retirement_lookup_other by reflexivity; assumption.
    - unfold R_sail_sig in *. destruct Hsig as [Hmsip [Hmeip [Hseip Hssip]]].
      unfold sampled. repeat split;
        rewrite sample_retirement_lookup_other by reflexivity; assumption. }
  assert (Hdevices : R_sail_board_devices sys' final).
  { destruct Hdev_sample as [Hclint Hsig]. constructor.
    - change (R_clint_hart_zero (clint_tick (sys_clint sys)) (tick_clock_state committed)).
      apply clint_clock_tick_preserves_R_hart_zero.
      destruct Hclint as [Hmsip Hcmp Htime]. constructor.
      all: unfold committed, inner, interrupt_try_step_state, put_sail_pc, put_sail_nextpc.
      all: rewrite SailPostlude.sail_postlude_dispatch_lookup_other, !register_lookup_set_other
        by reflexivity.
      all: rewrite supervisor_interrupt_store_state_frame by discriminate.
      all: assumption.
    - change (R_sail_sig (sys_sig sys) final). unfold R_sail_sig in *.
      unfold final, committed, inner. rewrite !scalar_trap_macro_lookup_other by reflexivity.
      now rewrite !supervisor_interrupt_store_state_frame by discriminate. }
  assert (Hcache_final : R_scalar_direct_translation_cache (hart_tlb next) final).
  { replace (hart_tlb next) with (hart_tlb h).
    - apply scalar_direct_cache_lookup_frame with (s := s); [|exact Hcache].
      unfold final, committed, inner. rewrite scalar_trap_macro_lookup_other by reflexivity.
      rewrite supervisor_interrupt_store_state_frame by discriminate.
      unfold sampled, s_irq. now rewrite sample_retirement_lookup_other,
        ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity.
    - unfold next, apply_trap. destruct (take_trap _ _ _ _ _) as [[p pc] cs].
      reflexivity. }
  assert (Hcontrols_final : scalar_board_controls_preserved s final).
  { intros r Hin. unfold scalar_board_control_registers in Hin.
    repeat destruct Hin as [<-|Hin]; try contradiction.
    all: unfold final, committed, inner; rewrite scalar_trap_macro_lookup_other by reflexivity.
    all: rewrite supervisor_interrupt_store_state_frame by discriminate.
    all: unfold sampled, s_irq; now rewrite sample_retirement_lookup_other,
      ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  assert (Hsoftware_final : scalar_mip_software_frame (hart_csr next) final).
  { destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) Hrel HS Hdev Hsoftware)
      as (tr & Hirq & Hirq_rel & Hmip & Hmask).
    eapply scalar_software_mip_frame_congr with (cs := hart_csr h) (s := s_irq).
    - unfold next, apply_trap, take_trap. rewrite Hdeleg. reflexivity.
    - unfold next, apply_trap, take_trap. rewrite Hdeleg. reflexivity.
    - unfold sail_mip_raw, final, committed, inner.
      rewrite scalar_trap_macro_lookup_other by reflexivity.
      rewrite supervisor_interrupt_store_state_frame by discriminate.
      unfold sampled. now rewrite sample_retirement_lookup_other by reflexivity.
    - eapply scalar_software_mip_frame_of_boundary; eassumption. }
  split; [exact Hfinal|]. split; [exact Hdevices|].
  split; [exact Hcache_final|]. now split.
Qed.
