(** * Actual aligned W4 LR RAM checked-read run from the source profile *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart PMP FloatOps Ast.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailScalarPhysicalBus SailPhysicalBus SailByteAssembly MemComposition LrScEquiv
  HartStateEquiv PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan
  ScalarAccessBoardLrRead ScalarAccessBoardLrPma ScalarAccessBoardAtomicRamPolicy
  ScalarAccessBoardAtomicGeometry ScalarAccessBoardClintCheckedRead
  ScalarAccessPmaRangeComposition SailScalarPhysicalBusEmbed SailCheckedRamRead ScalarAccessBootPma.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_sail_lr_ram_read_value_w4 (ram : RamState) (pa : paddr) : word32 :=
  Z_to_bv 32 (little_endian_to_bv 8 (mem_read_bytes ram pa 4)).

(** Reuse the generic typed reserved-read event, specialized to W4. *)
Theorem scalar_sail_board_lr_read_ram_w4 `{FloatOps} bcfg s mem aq rl pa :
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) pa W4 = true ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.read_ram (sail_lr_read_kind_value aq rl)
      (ST.LoadReserved (aq, rl, ST.Data)) (ST.Physaddr pa) 4 false)
    (s, mem)
    (scalar_sail_lr_ram_read_value_w4 (sail_main_ram mem) pa, Sail.default_meta)
    (s, mem) tr.
Proof.
  intro Hrange.
  destruct (@scalar_sail_board_lr_mem_read_ram FloatOps H bcfg s mem aq rl pa W4
    eq_refl Hrange) as [tread Hread].
  destruct aq, rl; cbn [sail_lr_read_kind_value sail_lr_access
    lr_mem_read_request width_bytes_Z width_bytes].
  all: unfold lr_mem_read_request in Hread; cbn beta iota zeta in Hread;
    try rewrite autocast_refl in Hread.
  all: exists (tread ++ []); unfold Sail.read_ram;
    cbn beta iota zeta delta [ST.Defs.bind ST.Interface.iMon_bind ST.returnM
      ST.Defs.returnm];
    eapply sail_run_bind with (tr1 := tread) (tr2 := []);
    [exact Hread |];
    cbn beta iota zeta; rewrite sail_from_bytes_le4_roundtrip;
    exact (@SailRunRet _ _ _ _ _).
Qed.

(** Generated one-fragment W4 loop when its access-info, PMP, MMIO, and
    read_ram runs succeed. *)
Theorem sail_checked_mem_read_lr_w4_from_runs {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    (pa : paddr) (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (state : S) (info : ST.Phys_Mem_Access_Info) (aq rl : bool)
    (value : word32) tpma tpmp tmmio tread :
  Sail.is_aligned_paddr (ST.Physaddr pa) 4 = true ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.LoadReserved (aq, rl, ST.Data))
      pbmt priv (ST.Physaddr pa) 4 true)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 4
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 4) ->
  sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) 4
      (ST.LoadReserved (aq, rl, ST.Data)) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) 4)
    state false state tmmio ->
  sail_run handle
    (Sail.read_ram (sail_lr_read_kind_value aq rl)
      (ST.LoadReserved (aq, rl, ST.Data)) (ST.Physaddr pa) 4 false)
    state (value, Sail.default_meta) state tread ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.LoadReserved (aq, rl, ST.Data)) pbmt priv
      (ST.Physaddr pa) 4 aq (aq && rl) true false)
    state (Values.Ok (value, tt)) state trace.
Proof.
  intros Haligned Hpma Hsplit Hpmp Hmmio Hread.
  eexists. unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [exact no_extra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  rewrite LrScEquiv.sail_lr_read_kind_exact.
  try rewrite mr_lift_return; try rewrite mr_bind_return; try rewrite mr_bind_returnm.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing].
  try rewrite mr_lift_return; try rewrite mr_bind_return; try rewrite mr_bind_returnm.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_assert_true,
    mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr]. change (0 * 4) with 0.
  rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  eapply run_lift_then_catch3;
    [exact no_extra | exact Hpmp |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply run_lift_then_catch3;
    [exact no_extra | exact Hmmio |].
  cbn beta iota zeta.
  eapply ScalarAccessBoardClintCheckedRead.scalar_clint_run_lift_then_catch4;
    [exact no_extra | exact Hread |].
  cbn beta iota zeta. rewrite mr_bind_return.
  cbn [ST.Defs.bind ST.Defs.returnR ST.Defs.returnm ST.Interface.iMon_bind].
  rewrite sail_update_full32. constructor.
Qed.

(** Concrete profile instance for a source-proved aligned W4 RAM address.
    PMA, PMP priority, the MMIO aperture, and the generated read_ram event
    are all derived from the source profile and board RAM range. *)
Theorem sail_board_lr_checked_read_w4_from_profile `{FloatOps}
    ram_size cs s rom ram pa priv aq rl :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W4 = true ->
  is_aligned pa W4 = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa W4 AccLoad = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA
      (pmp_sail_priv priv) (ST.Physaddr pa) 4 aq (aq && rl) true false)
    (s, mem) (Values.Ok (scalar_sail_lr_ram_read_value_w4 ram pa, tt)) (s, mem) trace.
Proof.
  intros board mem handle Hsize Hrange Halign Hrelated Hlegal Hallow Htable Hhtif.
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\
      bv_unsigned pa + 4 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  destruct (sail_aligned_atomic_virtual_geometry pa AW4 Halign) as [Halign_virt _].
  assert (Halign_phys : Sail.is_aligned_paddr (ST.Physaddr pa) 4 = true) by exact Halign_virt.
  destruct (sail_board_atomic_matching_ram_region s pa 4 ltac:(lia) Hlo ltac:(lia) Htable)
    as (region & Hregion & Hreadable & _ & Hreservable).
  destruct (sail_lr_pma_check_selected s pa 4 aq rl region
      Hregion Halign_phys Hreadable Hreservable) as [tpma Hpma].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma'.
  destruct (sail_lr_pma_priority_success handle _ _ (pmp_sail_priv priv)
    _ _ _ _ _ Hpma') as [tcheck Hcheck].
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa 4 priv AccLoad
      Hrelated Hlegal ltac:(change (0 <= 4 < 18446744073709551616); lia))
    as [tpmp Hpmp].
  change (sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) 4 (ST.Load ST.Data) (pmp_sail_priv priv))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) priv pa W4 AccLoad))
    (s, mem) tpmp) in Hpmp.
  rewrite Hallow in Hpmp.
  assert (Hpmp' : sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) 4 (ST.LoadReserved (aq, rl, ST.Data))
      (pmp_sail_priv priv)) (s, mem) None (s, mem) tpmp).
  { now rewrite sail_lr_pmp_check_is_load. }
  destruct (sail_within_mmio_readable_non_mmio_width (vb_ram_base board)
    (vb_ram_size board) s ram pa 4 ltac:(lia) Hhtif
    ltac:(change (34340864 < bv_unsigned pa + 4); lia)
    ltac:(change (201326624 < bv_unsigned pa + 4); lia)) as [tmmio Hmmio].
  assert (Hmmio' : sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) 4)
      (s, mem) false (s, mem) tmmio).
  { eapply ram_read_run_embeds_into_scalar_board with
      (sr := (s, ram)) (sr' := (s, ram)). exact Hmmio. }
  assert (Hrem : Z.rem (bv_unsigned pa) 4 = 0).
  { unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
    rewrite Z.rem_mod_nonneg; [exact Halign | | lia]. apply bv_unsigned_in_range. }
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 4 0 ST.CannotSplit =
      ST.returnM (1, 4)).
  { apply sail_split_misaligned_aligned4. exact Hrem. }
  destruct (scalar_sail_board_lr_read_ram_w4 board s mem aq rl pa Hrange)
    as [tread Hread].
  exact (sail_checked_mem_read_lr_w4_from_runs handle
    ltac:(intros T e [regs memory]; reflexivity) pa (pmp_sail_priv priv)
    ST.PBMT_PMA (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)
    aq rl (scalar_sail_lr_ram_read_value_w4 ram pa) tcheck tpmp tmmio tread
    Halign_phys Hcheck Hsplit Hpmp' Hmmio' Hread).
Qed.
