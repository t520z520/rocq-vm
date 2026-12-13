(** * Fixed-board base dispatch after integer, fence, WFI and aligned RAM cases *)
From Stdlib Require Import ZArith Relations.Relation_Operators Classical_Prop.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge LrScEquiv WfiBoundary WfiEquiv_ActiveBody
  ActualResetRHart BoardEnvcfgPmmPreservation ScalarAccessBoardInitialBare ScalarAccessBoardBoundary
  ScalarAccessBoardReachableProfile ScalarAccessBoardClockSchedule
  ScalarAccessBoardReservationProfile ScalarAccessPointerMask
  ScalarAccessBoardFetchReplay ScalarAccessBoardDispatchCoverage
  ScalarAccessBoardDispatchInteger ScalarAccessBoardDispatchFence ScalarAccessBoardDispatchWfi
  ScalarAccessBoardDispatchRamLoad ScalarAccessBoardDispatchRamStore.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.

Definition scalar_base_aligned_ram_access sys h s tlb atype va w : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv atype in
  let cfg := board_to_platform_cfg board 0 in
  let ram := sys_ram sys in
  (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
  is_aligned va w = true /\
  exists pa tlb' walk,
    translate_addr_direct cfg cs tlb priv atype va walk (TransOk pa tlb') /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram /\
    pmp_check cs.(csr_pmp) eff pa w atype = true /\
    range_contains (vb_ram_base board) (vb_ram_size board) pa w = true.

Inductive scalar_base_aligned_ram_encoding sys h s tlb (raw : word32) : Prop :=
| ScalarBaseAlignedRamLoad w signed rd rs delta :
    bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
    decode32 raw = Some (I_Load w signed rd rs delta) ->
    scalar_base_aligned_ram_access sys h s tlb AccLoad (bv_add (read_xreg h rs) delta) w ->
    scalar_base_aligned_ram_encoding sys h s tlb raw
| ScalarBaseAlignedRamStore w rs1 rs2 delta :
    bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
    decode32 raw = Some (I_Store w rs1 rs2 delta) ->
    scalar_base_aligned_ram_access sys h s tlb AccStore (bv_add (read_xreg h rs1) delta) w ->
    scalar_base_aligned_ram_encoding sys h s tlb raw.

Theorem scalar_sail_board_dispatch_reachable_aligned_ram `{FloatOps}
    initial_ram disk sectors sys h s step_no txns raw tlb ic :
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  scalar_base_aligned_ram_encoding sys h s tlb raw ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros Hreach Hprofile Hwait Hnone Hencoding Hfetch.
  pose proof (proj1 (proj1 (proj1 Hprofile))) as Hboundary.
  pose proof (scalar_boundary_hart0 _ _ _ Hboundary) as Hlookup.
  unfold scalar_board_reset_sys in Hreach.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    nil initial_ram disk sectors sys h Hreach Hlookup) as (_ & Hpaging & Hsatp & Hstatus & Hlegal).
  pose proof (reachable_board_hart_envcfg_pmm_clear board ActualResetRHart.reset_pc nil
    initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Henvcfg.
  destruct (sail_envcfg_pmm_disabled_from_hart h s (scalar_boundary_hart_related _ _ _ Hboundary)
    Henvcfg) as [Hpmm_s Hpmm_u].
  assert (Hpmm : forall eff, (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
    scalar_pmm_disabled s eff).
  { intros [] Hmachine; [exact Hpmm_u | exact Hpmm_s | exact (Hmachine eq_refl)]. }
  destruct Hencoding as
    [w signed rd rs delta Hop Hdecode (Hmachine & Halign & pa & tlb' & walk & Htrans & Hwalk & Hpmp & Hrange)
    |w rs1 rs2 delta Hop Hdecode (Hmachine & Halign & pa & tlb' & walk & Htrans & Hwalk & Hpmp & Hrange)].
  - exact (scalar_sail_board_dispatch_raw_aligned_ram_load sys h s step_no raw w signed rd rs delta
      tlb ic pa tlb' txns walk Hprofile Hwait Hnone Hop Hdecode Hfetch Hpaging Hsatp Hstatus
      Hlegal (Hpmm _ Hmachine) Halign Htrans Hwalk Hpmp Hrange).
  - exact (scalar_sail_board_dispatch_raw_aligned_ram_store sys h s step_no raw w rs1 rs2 delta
      tlb ic pa tlb' txns walk Hprofile Hwait Hnone Hop Hdecode Hfetch Hpaging Hsatp Hstatus
      Hlegal (Hpmm _ Hmachine) Halign Htrans Hwalk Hpmp Hrange).
Qed.

Theorem scalar_base_fetch_coverage_after_integer_fence_wfi_ram `{FloatOps}
    (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z) :
  (forall step_no sys h s txns raw tlb ic,
    clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
      (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
    R_scalar_board_reservation_boundary sys h s ->
    hart_wait h = false ->
    select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) = None ->
    ~ scalar_base_integer_encoding raw ->
    ~ scalar_base_fence_encoding raw ->
    ~ (raw = wfi_base_word /\ (hart_priv h = PrivM \/ hart_priv h = PrivS)) ->
    ~ scalar_base_aligned_ram_encoding sys h s tlb raw ->
    scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
      (ST.F_Base raw) tlb ->
    exists sys' h' s',
      scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
      R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s') ->
  scalar_board_base_fetch_coverage initial_ram disk sectors.
Proof.
  intro Hremaining.
  apply scalar_base_fetch_coverage_after_integer.
  intros step_no sys h s txns raw tlb ic Hreach Hprofile Hwait Hnone Hnotint Hfetch.
  destruct (classic (scalar_base_fence_encoding raw)) as [Hfence|Hnotfence].
  - exact (scalar_sail_board_dispatch_base_fence sys h s step_no txns raw tlb ic
      Hprofile Hwait Hnone Hfence Hfetch).
  - destruct (classic (raw = wfi_base_word /\ (hart_priv h = PrivM \/ hart_priv h = PrivS)))
      as [[Hraw Hpriv]|Hnotwfi].
    + exact (scalar_sail_board_dispatch_wfi_entry sys h s step_no txns raw tlb ic
        Hprofile Hwait Hnone Hraw Hpriv Hfetch).
    + destruct (classic (scalar_base_aligned_ram_encoding sys h s tlb raw)) as [Hram|Hnotram].
      * exact (scalar_sail_board_dispatch_reachable_aligned_ram initial_ram disk sectors
          sys h s step_no txns raw tlb ic Hreach Hprofile Hwait Hnone Hram Hfetch).
      * exact (Hremaining step_no sys h s txns raw tlb ic Hreach Hprofile Hwait Hnone
          Hnotint Hnotfence Hnotwfi Hnotram Hfetch).
Qed.
