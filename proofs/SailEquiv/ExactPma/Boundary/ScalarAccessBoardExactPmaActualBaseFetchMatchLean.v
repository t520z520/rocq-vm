(** Focused extraction of the actual generated-fetch matcher.  Keep reachable
    profile facts in ScalarAccessBoardExactPmaReachableDataProfile. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailRunDeterminism.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import IrqEquivUpdateFull.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarPagingProfilePreservation.
From RocqVMProofs.SailEquiv Require Import SatpModePreservation.
From RocqVMProofs.SailEquiv Require Import Sv39EquivPmpScan.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchTotal.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchReplay.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchCoherence.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

(** From the concrete Sail fetch, recover its matching source fetch, direct
    TLB, coherent instruction cache, and frame. *)
Theorem scalar_exact_board_actual_base_fetch_match_lean `{FloatOps}
    sys h s raw fetched t_fetch :
  let ram := sys_ram sys in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  sail_run handle (Sail.fetch tt)
    (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  exists txns tlb ic,
    scalar_exact_board_fetch_match h sampled (sys_rom sys) ram txns
      (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch /\
    Forall scalar_ram_load_store_success txns /\
    icache_byte_matches_ram ram ic.
Proof.
  intros ram sampled mem Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual.
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hlegal Hcoherent Haligned)
    as (txns & source & result & tlb & expected & canonical & Htrace & Hmatch).
  destruct Hmatch as (Hsource & Hbus & Hagree & Hfetch & Hhart & Hcache & Hframe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hfetch Hactual)
    as (Hresult & Hregisters & Htrace_eq).
  pose proof (f_equal fst Hregisters) as Hfetched. cbn in Hfetched.
  subst expected canonical.
  rewrite Hresult in Hagree, Hfetch.
  inversion Hagree; subst.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram txns 4
    raw (decode32 raw) tlb ic ram ltac:(lia) Hcoherent Hsource Hbus) as [Hicache _].
  exists txns, tlb, ic. split.
  - exact (conj Hsource (conj Hbus (conj Hagree
      (conj Hfetch (conj Hhart (conj Hcache Hframe)))))).
  - exact (conj Htrace Hicache).
Qed.
