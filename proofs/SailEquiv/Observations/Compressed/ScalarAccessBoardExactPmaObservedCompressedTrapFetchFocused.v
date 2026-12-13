(** * Match a compressed fetch from an observed synchronous trap *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun ClockBridge SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv IrqEquivUpdateFull ScalarAccessSourceRamTrace
  ScalarAccessUpdateMip ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaRetiredNoInterrupt ScalarAccessBoardExactPmaObservedActive
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardInitialBare ICacheBoundary ScalarAccessBoardExactPmaFetchMatch
  ScalarAccessObservedCompressedFetchResult.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition scalar_exact_board_reachable_fetch_boundary `{FloatOps}
    initial_ram disk sectors sys h s : Prop :=
  clos_refl_trans SysState
    (fun before after => exists event,
      sys_step (sail_rva20s64_board_config 0x80000000) before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys /\
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) /\
  R_scalar_exact_board_boundary 0x80000000 sys h s.

Theorem scalar_exact_board_reachable_observed_compressed_trap_fetch_matches_focused `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace
    cause trap_address execution info :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state irq in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_reachable_fetch_boundary initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting
      (ST.Step_Execute (execution, info))) ->
  ST.instr_info_compressed info = true ->
  hart_wait h = false /\
  exists half fetch_txns tlb ic fetched t_fetch,
    ST.instr_info_instbits info = bv_zero_extend 32 half /\
    scalar_exact_board_fetch_match_witness h sampled rom ram fetch_txns
      (FetchOk 2 (zext32 half) (decode16 half) tlb ic)
      (ST.F_RVC half) tlb fetched t_fetch /\
    Forall scalar_ram_load_store_success fetch_txns.
Proof.
  intros board handle rom ram mem irq sampled initial
    (Hreach & Hcoherent & Hboundary) Hactual Hobserve Htyped Hcompressed.
  pose proof (scalar_exact_board_synchronous_trap_starts_active
    0x80000000 sys h s step_no waiting final final_mem trace cause trap_address
    Hboundary Hactual Hobserve) as Hwait.
  pose proof (scalar_exact_board_synchronous_trap_has_no_interrupt
    sys h s step_no waiting final final_mem trace cause trap_address
    Hboundary Hwait Hactual Hobserve) as Hnone.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @Operators_mwords.eq_vec 1
      (Sail._get_Misa_S (ST.register_lookup IrqEquivTimerProfile.sail_r_misa s))
      (MachineWord.N_to_word 1 1) = true).
  { rewrite Hmisa. reflexivity. }
  destruct (sail_scalar_update_mip_and_sampled_dispatch_none 0x80000000 sys
    step_no false h s mem Hhart HS
    (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary) Hnone)
    as (t_irq & t_dispatch & Hirq & Hdispatch & Hsampled).
  pose proof (R_hart_active h sampled Hsampled Hwait) as Hsample_active.
  assert (Hirq_active :
      ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt).
  { unfold sampled in Hsample_active.
    now rewrite sample_retirement_lookup_other in Hsample_active by reflexivity. }
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors
    sys h s Hreach Hboundary) as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hlegal Hcoherent Haligned)
    as (fetch_txns & source & result & tlb & fetched & t_fetch & Hsafe & Hmatch).
  destruct Hmatch as (Hsource & Hbus & Hagree & Hcanonical_fetch & Hfinal_hart
    & Hcache & Hframe).
  destruct (scalar_observed_compressed_execution_fetch_result board step_no false
    (fun _ => true) initial s mem irq waiting final final_mem trace
    execution info t_irq t_dispatch result fetched t_fetch
    Hirq Hirq_active Hdispatch Hactual Htyped Hcompressed Hcanonical_fetch)
    as (half & Hresult & Hbits).
  subst result. inversion Hagree; subst.
  split; [exact Hwait|].
  exists half, fetch_txns, tlb, ic, fetched, t_fetch.
  split; [exact Hbits|].
  split.
  - exact (conj Hsource (conj Hbus (conj Hagree
      (conj Hcanonical_fetch (conj Hfinal_hart (conj Hcache Hframe)))))).
  - exact Hsafe.
Qed.
