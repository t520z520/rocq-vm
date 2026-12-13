(** * Use a replayable fetch fault in the active board schedule *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import decidable gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Sv39 Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv
  FenceEquiv LrScEquiv ClockBridge WfiBoundary
  IrqEquivTimerProfile ScalarAccessBoardBoundary
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardFaultBoundary
  ScalarAccessOrdinaryTrapHandler ScalarAccessBoardMisaProfile
  ScalarAccessBoardClockProfile ScalarAccessBoardClockSchedule
  ScalarAccessBoardClockMisaProfile ScalarAccessBoardReservationProfile
  ActualResetRHart ScalarAccessBoardInitialBare
  BoardCurrentPcAlignment ScalarMstatusModePreservation
  BoardTrapVectorModes BoardMstatusGvaPreservation BoardMstatusSdPreservation BoardHartInvariant.

Open Scope Z_scope.

Theorem scalar_sail_board_fetch_fault_clocked_from_callback `{FloatOps}
    sys h s step_no txns exc exception fva tlb' :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let code := exception_code exc in
  let ctx := scalar_address_exception_context exception fva in
  let delegated := (negb (bool_decide (priv = PrivM)) &&
    bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let htrap := apply_trap (set_tlb h tlb') false code fva in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_address_exception exc exception ->
  (forall sampled, R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchFault exc fva tlb') /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
        (sampled, mem) (ST.F_Error ctx) (fetched, mem) trace /\
      R_hart (set_tlb h tlb') fetched /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final,
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_wfi_boundary htrap final /\
    R_scalar_board_reservation_boundary sys_final htrap final.
Proof.
  intros board cfg irqs mtime ram mem bus cs priv code ctx delegated vec htrap sys_final
    [Hprofile Hreservation] Hwait Hnone Hkind Hfetch Hok Hepc Hsd Hmachine Hvec.
  pose proof (proj1 (proj1 Hprofile)) as Hboundary.
  destruct (scalar_board_reachable_profile_guards sys h s Hprofile)
    as (Hzero & _ & _ & _ & _ & _ & _ & _ & HS & _).
  destruct (scalar_sail_board_fetch_fault_macro_from_fetch_with_frames
    0x80000000 sys h s step_no txns exc exception fva tlb' Hboundary HS Hwait Hnone Hkind
    Hfetch Hok Hepc Hsd Hmachine Hvec
    (proj1 (scalar_board_clock_filter_bits_clear s _ Hzero)))
    as (final & trace & _ & _ & _ & Hround & _ & Hcontrols & Hframe).
  assert (Hclocked : scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final)
    by (now apply scalar_board_clocked_macro_from_controls).
  assert (Htrap : hart_wait htrap = false /\ hart_reservation htrap = hart_reservation h).
  { unfold htrap, apply_trap. destruct (take_trap _ _ _ _ _ _) as [[? ?] ?]. split; reflexivity. }
  exists final. split; [exact Hclocked|]. split.
  - apply R_wfi_boundary_active. exact (proj1 Htrap).
  - split.
    + eapply scalar_board_clocked_macro_preserves_reachable_profile; eassumption.
    + unfold R_sail_reservation in *. now rewrite Hframe, (proj2 Htrap).
Qed.

Theorem scalar_sail_board_reachable_fetch_fault_from_callback `{FloatOps}
    initial_ram disk sectors sys h s step_no txns exc exception fva tlb' :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let ctx := scalar_address_exception_context exception fva in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  scalar_address_exception exc exception ->
  (forall sampled, R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    fetch_instr_direct cfg h txns (FetchFault exc fva tlb') /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
        (sampled, mem) (ST.F_Error ctx) (fetched, mem) trace /\
      R_hart (set_tlb h tlb') fetched /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  exists sys' h' final,
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' final /\
    R_wfi_boundary h' final /\
    R_scalar_board_reservation_boundary sys' h' final.
Proof.
  intros board cfg irqs mtime ram mem bus ctx Hreach Hprofile Hwait Hnone Hkind Hrun Hok.
  pose proof (scalar_boundary_hart0 _ _ _ (proj1 (proj1 (proj1 Hprofile)))) as Hlookup.
  unfold scalar_board_reset_sys in Hreach.
  pose proof (reachable_board_current_pc_legal board ActualResetRHart.reset_pc
    (nil : list byte) initial_ram disk sectors sys 0%nat h eq_refl Hreach Hlookup) as Hepc.
  pose proof (reachable_system_mstatus_sd_synced board ActualResetRHart.reset_pc
    (nil : list byte) initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hsd.
  pose proof (reachable_system_scalar_mstatus_mode_legal board ActualResetRHart.reset_pc
    (nil : list byte) initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hmode.
  pose proof (reachable_board_hart_gva_clear board ActualResetRHart.reset_pc
    (nil : list byte) initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hgva.
  destruct (reachable_system_trap_vector_modes_supported board ActualResetRHart.reset_pc
    (nil : list byte) initial_ram disk sectors sys Hreach 0%nat h Hlookup) as [HM HS].
  destruct (scalar_sail_board_fetch_fault_clocked_from_callback sys h s step_no
    txns exc exception fva tlb' Hprofile Hwait Hnone Hkind Hrun Hok Hepc Hsd
    ltac:(intros _; exact (conj (proj1 Hmode) Hgva))
    ltac:(destruct (_ && _); [now apply stvec_mode_supported_values |
      now apply mtvec_mode_supported_values]))
    as [final Hround].
  eexists _, _, final. exact Hround.
Qed.
