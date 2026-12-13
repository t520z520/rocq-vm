(** Exact board boundary following a cold-reset Machine ECALL or EBREAK. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessExactBoardResetSyncCacheBoundary
  ScalarAccessResetSyncEndpointFields ScalarAccessResetSyncBoardFrame ScalarAccessResetSyncExactRHart
  ScalarAccessExactBoardWfiForcedTrapBoundary ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPma ScalarAccessSourceBoardMacro
  ScalarAccessBoardSoftwareMip ScalarAccessBoardClockProfile ScalarAccessBoardControls
  SailBridge
  PCBridge ClockBridge PrivEquiv_MretSretMacro HartStateEquiv
  IrqEquivTrapBoundary EcallEbreakEquiv EcallEbreakEquiv_ActiveMacro
  IrqEquivUpdateFull.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_sync_boundary_after_cache
    `{FloatOps} ram disk sectors (k : MachineSyncInstruction) filled :
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let pc := sail_pc sampled in
  let body := put_sail_nextpc sampled (@add_vec_int 64 pc 4) in
  let final := scalar_reset_sync_sail_endpoint body pc k in
  let hread := set_icache (set_tlb h (hart_tlb h)) filled in
  let trapped := apply_trap hread false (sync_instruction_cause k)
    (sync_instruction_tval k (hart_pc h)) in
  let next := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys)) in
  R_scalar_exact_board_boundary 0x80000000 next trapped final.
Proof.
  intros sys h s sampled pc body final hread trapped next.
  set (sysread := scalar_source_board hread sys (sys_ram sys)).
  pose proof (scalar_exact_board_reset_sync_cache_boundary ram disk sectors filled) as Hread.
  change (R_scalar_exact_board_boundary 0x80000000 sysread hread s) in Hread.
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sysread hread s 0 false Hread)
    as (_ & Hmip & Hmask & Hsample & _ & _ & _ & _).
  assert (Hbody : R_hart hread body).
  { unfold body. now apply R_hart_put_sail_nextpc. }
  destruct (scalar_reset_sync_board_frame sysread trapped s k
    (scalar_exact_boundary_devices _ _ _ _ Hread))
    as (Hdevices & Hcontrols & Htlb & Hreservation & Hhartid & Hmip_frame).
  change (scalar_board_controls_preserved s final) in Hcontrols.
  set (committed := interrupt_try_step_state (put_sail_nextpc
    (sync_write_state body pc (Z_to_bv 6 (sync_instruction_cause k))
      (sync_instruction_tval k pc)) (Z_to_bv 64 0))).
  assert (Hfinal : final = tick_clock_state committed) by reflexivity.
  pose proof (scalar_board_clock_filters_preserved _ _ Hcontrols
    (scalar_exact_boundary_clock _ _ _ _ Hread)) as Hclear.
  assert (Hpre_cycle : ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) committed =
    Z_to_bv 64 0).
  { destruct Hclear as [Hcycle _]. rewrite Hfinal in Hcycle.
    rewrite tick_clock_lookup_other in Hcycle by reflexivity. exact Hcycle. }
  assert (Hbody_pc : sail_pc body = pc).
  { unfold body. apply sail_pc_put_nextpc. }
  assert (Hrelated : R_hart trapped final).
  { rewrite Hfinal. unfold committed. rewrite <- Hbody_pc.
    apply (scalar_reset_sync_exact_endpoint_R_hart filled body k Hbody).
    rewrite Hbody_pc. fold committed. rewrite Hpre_cycle.
    apply scalar_board_zero_counter_filter. }
  assert (Hdevices_read : SailBoardInputs.R_sail_board_devices
      (scalar_source_board_tick sysread) final).
  { destruct Hdevices as [Hclint Hsig]. constructor; [exact Hclint | exact Hsig]. }
  pose proof (scalar_exact_board_rebuild_boundary_after_scheduled_trap
    0x80000000 sysread hread s (sail_mip_before_callback s) final
    (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h)) Hread Hrelated
    Hdevices_read Hcontrols Htlb Hreservation Hhartid Hmip_frame
    (scalar_software_mip_frame_of_boundary _ _ _ _ Hmip Hmask)) as Hnext.
  cbv zeta in Hnext. fold trapped in Hnext.
  unfold sysread in Hnext.
  change (R_scalar_exact_board_boundary 0x80000000
    (scalar_source_board_tick
      (scalar_source_board trapped (scalar_source_board hread sys (sys_ram sys)) (sys_ram sys)))
    trapped final) in Hnext.
  assert (Hboard : scalar_source_board trapped (scalar_source_board hread sys (sys_ram sys)) (sys_ram sys) =
    scalar_source_board trapped sys (sys_ram sys)).
  { unfold scalar_source_board. cbn. now rewrite insert_insert. }
  rewrite Hboard in Hnext.
  exact Hnext.
Qed.
