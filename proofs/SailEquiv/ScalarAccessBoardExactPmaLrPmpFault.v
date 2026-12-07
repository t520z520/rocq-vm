(** * Exact-PMA PMP denial of a physical load-reserved from RAM *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed PmpEquiv HartStateEquiv ScalarAccessPmpScan Sv39EquivPmpScan
  LrScEquiv ScalarAccessPmaRangeComposition SailCheckedRamRead ScalarAccessBoardClintCheckedRead
  ScalarAccessBoardAtomicGeometry ScalarAccessBoardAtomicRamPolicy ScalarAccessBoardLrPma
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAtomicRam.

Import ListNotations.
Open Scope Z_scope.

(** The aligned reserved read has one chunk. PMP denial returns before its
    MMIO dispatch or RAM read, preserving the input state. *)
Theorem sail_aligned_lr_checked_read_pmp_denied_from_runs {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    aw pa priv pbmt (state : S) (info : ST.Phys_Mem_Access_Info) (aq rl : bool) tpma tpmp :
  let bytes := width_bytes_Z (atomic_width_to_access aw) in
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.LoadReserved (aq, rl, ST.Data))
      pbmt priv (ST.Physaddr pa) bytes true)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) bytes
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, bytes) ->
  sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) bytes (ST.LoadReserved (aq, rl, ST.Data)) priv)
    state (Some (ST.E_Load_Access_Fault tt)) state tpmp ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.LoadReserved (aq, rl, ST.Data)) pbmt priv
      (ST.Physaddr pa) bytes aq (aq && rl) true false)
    state (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) state trace.
Proof.
  intros bytes Hpma Hsplit Hpmp.
  destruct aw; unfold bytes in *; cbn [atomic_width_to_access width_bytes_Z width_bytes] in *.
  all: eexists; unfold Sail.checked_mem_read.
  all: eapply run_lift_then_catch; [exact no_extra | exact Hpma |].
  all: cbn beta iota zeta; rewrite mr_bind_return.
  all: rewrite Hsplit, mr_lift_return, mr_bind_return; cbn beta iota zeta.
  all: rewrite LrScEquiv.sail_lr_read_kind_exact.
  all: try rewrite mr_lift_return; try rewrite mr_bind_return; try rewrite mr_bind_returnm.
  all: cbn beta iota zeta;
    cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing].
  all: try rewrite mr_lift_return; try rewrite mr_bind_return; try rewrite mr_bind_returnm.
  all: cbn beta iota zeta;
    cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  all: rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_assert_true,
    mr_lift_return, mr_bind_return.
  all: cbn [Sail.bits_of_physaddr].
  - change (0 * 4) with 0.
    rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
    eapply run_lift_then_catch3; [exact no_extra | exact Hpmp |].
    cbn beta iota zeta. unfold ST.Defs.bind0.
    cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind].
    constructor.
  - change (0 * 8) with 0.
    rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
    eapply run_lift_then_catch3; [exact no_extra | exact Hpmp |].
    cbn beta iota zeta. unfold ST.Defs.bind0.
    cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind].
    constructor.
Qed.

Theorem sail_exact_board_lr_pmp_denied_read
    ram_size cs s rom ram pa priv aq rl aw :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let w := atomic_width_to_access aw in
  let bytes := width_bytes_Z w in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  is_aligned pa w = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccLoad = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  exists trace, sail_run handle
    (Sail.mem_read (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA
      (pmp_sail_priv priv) (ST.Physaddr pa) bytes aq (aq && rl) true)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros board mem handle w bytes Hsize Hrange Halign Hrelated Hlegal Hdeny Htable.
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\
      bv_unsigned pa + bytes <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Hwidth : 0 < bytes <= 8).
  { destruct aw; [change (0 < 4 <= 8) | change (0 < 8 <= 8)]; lia. }
  destruct (sail_aligned_atomic_virtual_geometry pa aw Halign) as [Halign_virt _].
  assert (Halign_phys : Sail.is_aligned_paddr (ST.Physaddr pa) bytes = true) by exact Halign_virt.
  destruct (sail_exact_board_matching_ram_region ram_size s pa bytes Hsize
    (proj1 Hwidth) Hlo Hhi Htable) as (region & Hregion & Hattrs).
  destruct (sail_lr_pma_check_selected s pa bytes aq rl region Hregion Halign_phys
    ltac:(rewrite Hattrs; reflexivity) ltac:(rewrite Hattrs; reflexivity)) as (tpma & Hpma).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma'.
  destruct (sail_lr_pma_priority_success handle _ _ (pmp_sail_priv priv) _ _ _ _ _ Hpma')
    as (tcheck & Hcheck).
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa bytes priv AccLoad
    Hrelated Hlegal ltac:(change (0 <= bytes < 18446744073709551616); lia)) as (tpmp & Hpmp).
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) bytes (ST.Load ST.Data) (pmp_sail_priv priv))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) priv pa w AccLoad))
    (s, mem) tpmp) in Hpmp.
  rewrite Hdeny in Hpmp.
  assert (Hpmp' : sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) bytes (ST.LoadReserved (aq, rl, ST.Data))
      (pmp_sail_priv priv)) (s, mem) (Some (ST.E_Load_Access_Fault tt)) (s, mem) tpmp).
  { now rewrite sail_lr_pmp_check_is_load. }
  assert (Hrem : Z.rem (bv_unsigned pa) bytes = 0).
  { unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
    rewrite Z.rem_mod_nonneg; [exact Halign | |lia]. apply bv_unsigned_in_range. }
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) bytes 0 ST.CannotSplit =
    ST.returnM (1, bytes)).
  { destruct aw; [apply sail_split_misaligned_aligned4 |
      apply ScalarAccessBoardClintCheckedRead.scalar_clint_split_aligned8]; exact Hrem. }
  destruct (sail_aligned_lr_checked_read_pmp_denied_from_runs handle
    ltac:(intros T err [regs memory]; reflexivity) aw pa (pmp_sail_priv priv) ST.PBMT_PMA (s, mem)
    (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) aq rl tcheck tpmp
    Hcheck Hsplit Hpmp') as (trace & Hread).
  assert (Hmeta : sail_run handle
    (Sail.mem_read_priv_meta (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA
      (pmp_sail_priv priv) (ST.Physaddr pa) bytes aq (aq && rl) true false)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) (trace ++ [])).
  { unfold Sail.mem_read_priv_meta.
    destruct aq; cbn [andb] in *.
    all: eapply sail_run_bind with (tr1 := trace) (tr2 := []); [exact Hread |].
    all: cbn beta iota zeta; apply SailRunRet. }
  exists ((trace ++ []) ++ []).
  unfold Sail.mem_read.
  eapply sail_run_bind; [exact Hmeta |].
  cbn beta iota zeta. apply SailRunRet.
Qed.
