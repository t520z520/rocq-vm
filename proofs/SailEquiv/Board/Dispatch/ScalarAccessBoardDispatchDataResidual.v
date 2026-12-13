(** * Add aligned LOAD translation faults and FMIN/FMAX to base dispatch *)
From Stdlib Require Import ZArith Relations.Relation_Operators Classical_Prop.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge LrScEquiv WfiBoundary
  WfiEquiv_ActiveBody ScalarAccessBoardInitialBare ScalarAccessBoardClockSchedule
  ScalarAccessBoardReservationProfile ScalarAccessBoardFetchReplay
  ScalarAccessBoardDispatchCoverage ScalarAccessBoardDispatchInteger
  ScalarAccessBoardDispatchFence ScalarAccessBoardDispatchBaseResidual
  ScalarAccessBoardDispatchExtendedBase ScalarAccessBoardDispatchLoadTranslationFault
  ScalarAccessFpMinMaxEncoding ScalarAccessBoardDispatchFpMinMax.

Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.
Local Definition board := sail_rva20s64_board_config 0x80000000.

Inductive scalar_base_load_translation_fault_encoding sys h tlb raw : Prop :=
| ScalarBaseAlignedLoadTranslationFault w signed rd rs delta walk exc :
    bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
    decode32 raw = Some (I_Load w signed rd rs delta) ->
    is_aligned (bv_add (read_xreg h rs) delta) w = true ->
    translate_addr_direct (board_to_platform_cfg board 0) (hart_csr h) tlb (hart_priv h)
      AccLoad (bv_add (read_xreg h rs) delta) walk (TransFault exc) ->
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk
      (sys_ram sys) (sys_ram sys) ->
    scalar_base_load_translation_fault_encoding sys h tlb raw.

Inductive scalar_base_fp_minmax_encoding h (raw : word32) : Prop :=
| ScalarBaseFpMinMax fmt op :
    fp_enabled (hart_csr h) = true ->
    bv_extract 0 7 raw = Z_to_bv 7 0x53 ->
    bv_extract 25 7 raw = fp_minmax_funct7 fmt ->
    bv_extract 12 3 raw = fp_minmax_funct3 op ->
    scalar_base_fp_minmax_encoding h raw.

Theorem scalar_base_fetch_coverage_after_load_translation_fault_and_fp_minmax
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
    ~ scalar_base_return_flush_lrsc_encoding h s raw ->
    ~ scalar_base_load_translation_fault_encoding sys h tlb raw ->
    ~ scalar_base_fp_minmax_encoding h raw ->
    scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
      (ST.F_Base raw) tlb ->
    exists sys' h' s',
      scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
      R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s') ->
  scalar_board_base_fetch_coverage initial_ram disk sectors.
Proof.
  intro Hremaining.
  apply scalar_base_fetch_coverage_after_return_flush_lrsc.
  intros step_no sys h s txns raw tlb ic Hreach Hprofile Hwait Hnone Hinteger Hfence Hwfi Hram Hsystem Hfetch.
  destruct (classic (scalar_base_load_translation_fault_encoding sys h tlb raw)) as [Hfault|Hnotfault].
  - destruct Hfault as [w signed rd rs delta walk exc Hop Hdecode Halign Htranslate Hwalk].
    exact (scalar_sail_board_dispatch_reachable_aligned_load_translation_fault initial_ram disk sectors
      sys h s step_no txns raw w signed rd rs delta tlb ic walk exc
      Hreach Hprofile Hwait Hnone Hop Hdecode Hfetch Halign Htranslate Hwalk).
  - destruct (classic (scalar_base_fp_minmax_encoding h raw)) as [Hfp|Hnotfp].
    + destruct Hfp as [fmt op Hfs Hop Hfmt Hfunct].
      exact (scalar_sail_board_dispatch_raw_fp_minmax sys h s step_no txns raw tlb ic fmt op
        Hprofile Hwait Hnone Hfs Hop Hfmt Hfunct Hfetch).
    + exact (Hremaining step_no sys h s txns raw tlb ic Hreach Hprofile Hwait Hnone
        Hinteger Hfence Hwfi Hram Hsystem Hnotfault Hnotfp Hfetch).
Qed.
