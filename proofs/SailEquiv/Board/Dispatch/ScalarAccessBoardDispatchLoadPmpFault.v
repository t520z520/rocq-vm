(** * Reachable board dispatch for an aligned LOAD RAM PMP denial *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode Sv39 FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge LrScEquiv WfiBoundary
  ActualResetRHart ScalarAccessBoardInitialBare BoardCurrentPcAlignment BoardTrapVectorModes
  BoardMstatusGvaPreservation BoardMstatusSdPreservation ScalarMstatusModePreservation
  ScalarAccessBoardBoundary ScalarAccessBoardReservationProfile ScalarAccessBoardFetchReplay
  ScalarAccessBoardClockSchedule ScalarAccessBoardTranslationProfile ScalarAccessBoardReachableProfile
  BoardEnvcfgPmmPreservation ScalarAccessPointerMask ScalarAccessBoardAlignedLoadPmpTrap ScalarAccessLoadRawDecode.

Open Scope Z_scope.

Theorem scalar_sail_board_dispatch_reachable_aligned_ram_load_pmp_fault `{FloatOps}
    initial_ram disk sectors sys h s step_no txns raw w signed rd rs delta tlb ic pa tlb_data walk :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let va := bv_add (read_xreg h rs) delta in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
  decode32 raw = Some (I_Load w signed rd rs delta) ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb_data) ->
  bus_txns_step bus walk ram ram ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = false ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board cfg cs priv eff ram bus va Hreach Hprofile Hwait Hnone Hop Hdecode Hfetch
    Hpmm_m Halign Htranslate Hwalk Hdeny Hrange.
  pose proof (proj1 (proj1 (proj1 Hprofile))) as Hboundary.
  pose proof (scalar_boundary_hart0 _ _ _ Hboundary) as Hlookup.
  unfold scalar_board_reset_sys in Hreach.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys h Hreach Hlookup) as (_ & Hpaging & Hsatp & Hstatus & Hlegal).
  pose proof (reachable_board_hart_envcfg_pmm_clear board ActualResetRHart.reset_pc nil
    initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Henvcfg.
  destruct (sail_envcfg_pmm_disabled_from_hart h s (scalar_boundary_hart_related _ _ _ Hboundary)
    Henvcfg) as [Hpmm_s Hpmm_u].
  assert (Hpmm : scalar_pmm_disabled s eff).
  { destruct eff; [exact Hpmm_u | exact Hpmm_s | exact (Hpmm_m eq_refl)]. }
  pose proof (reachable_board_current_pc_legal board ActualResetRHart.reset_pc nil
    initial_ram disk sectors sys 0%nat h eq_refl Hreach Hlookup) as Hepc.
  pose proof (reachable_system_mstatus_sd_synced board ActualResetRHart.reset_pc nil
    initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hsd.
  pose proof (reachable_board_hart_gva_clear board ActualResetRHart.reset_pc nil
    initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hgva.
  destruct (reachable_system_trap_vector_modes_supported board ActualResetRHart.reset_pc nil
    initial_ram disk sectors sys Hreach 0%nat h Hlookup) as [HM HS].
  destruct (scalar_load_raw_decode raw w signed rd rs delta Hop Hdecode)
    as (imm & Hraw & Hdelta & Hwidth).
  subst raw delta.
  destruct (scalar_sail_board_aligned_ram_load_pmp_trap_from_fetch sys h s step_no
    w signed imm rs rd tlb ic pa tlb_data txns walk Hwidth Hprofile Hwait Hnone Hfetch
    Hpaging Hsatp Hstatus Hlegal Hpmm Halign Htranslate Hwalk Hdeny Hrange Hepc Hsd
    ltac:(intros _; exact (conj (proj1 Hstatus) Hgva))
    ltac:(destruct (_ && _); [now apply stvec_mode_supported_values |
      now apply mtvec_mode_supported_values]))
    as (final & trace & _ & _ & _ & _ & Hround & Hsaved & Hreservation & _).
  eexists _, _, final. exact (conj Hround (conj Hsaved Hreservation)).
Qed.
