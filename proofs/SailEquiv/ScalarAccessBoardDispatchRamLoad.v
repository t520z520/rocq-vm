(** * Dispatch the aligned RAM branch of a raw base LOAD *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge LrScEquiv WfiBoundary
  ScalarAccessBoardFetchReplay ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  Sv39EquivPmpScan ScalarAccessPointerMask ScalarAccessLoadRawDecode ScalarAccessBoardAlignedLoadReplay.

Open Scope Z_scope.

Theorem scalar_sail_board_dispatch_raw_aligned_ram_load `{FloatOps}
    sys h s step_no raw w signed rd rs delta tlb1 ic pa tlb2 fetch_bus walk :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let va := bv_add (read_xreg h rs) delta in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
  decode32 raw = Some (I_Load w signed rd rs delta) ->
  scalar_board_fetch_replay sys h fetch_bus (FetchOk 4 raw (decode32 raw) tlb1 ic)
    (ST.F_Base raw) tlb1 ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal cs.(csr_mstatus) ->
  sv39_pmp_addresses_legal cs.(csr_pmp) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb1 priv AccLoad va walk (TransOk pa tlb2) ->
  bus_txns_step bus walk ram ram ->
  pmp_check cs.(csr_pmp) eff pa w AccLoad = true ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board cfg irqs mtime cs priv eff ram bus va Hprofile Hwait Hnone Hop Hdecode Hfetch
    Hpaging Hsatp Hstatus Hpmp_legal Hpmm Halign Htranslate Hwalk Hpmp Hrange.
  destruct (scalar_load_raw_decode raw w signed rd rs delta Hop Hdecode)
    as (imm & Hraw & Hdelta & Hwidth).
  subst raw delta.
  destruct (scalar_sail_board_aligned_ram_load_from_fetch_replay sys h s step_no w signed imm
    rs rd tlb1 ic pa tlb2 fetch_bus walk Hwidth Hprofile Hwait Hnone Hfetch
    Hpaging Hsatp Hstatus Hpmp_legal Hpmm Halign Htranslate Hwalk Hpmp Hrange)
    as (s' & trace & _ & _ & _ & Hround & Hwaiting & Hreservation).
  eexists _, _, s'. exact (conj Hround (conj Hwaiting Hreservation)).
Qed.
