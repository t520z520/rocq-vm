(** * One generated aligned checked RAM read for LR.W/LR.D *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailScalarPhysicalBus ScalarAccessBoardLrRead ScalarAccessBoardLrPma
  SailPhysicalBus SailByteAssembly ScalarAccessBoardClintCheckedRead LrScEquiv.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_sail_lr_ram_read_value (ram : RamState) (pa : paddr)
    : mword (8 * Z.of_nat 8) :=
  Z_to_bv _ (little_endian_to_bv 8 (mem_read_bytes ram pa 8)).

(** Turning the actual generated reserved-read event into Sail's read_ram
    computation. The access kind carries aq/rl, and the same value is later
    passed into checked_mem_read's chunk loop. *)
Theorem scalar_sail_board_lr_read_ram_w8 `{FloatOps} bcfg s mem aq rl pa :
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) pa W8 = true ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.read_ram (sail_lr_read_kind_value aq rl)
      (ST.LoadReserved (aq, rl, ST.Data)) (ST.Physaddr pa) 8 false)
    (s, mem)
    (scalar_sail_lr_ram_read_value (sail_main_ram mem) pa, Sail.default_meta)
    (s, mem) tr.
Proof.
  intro Hrange.
  destruct (@scalar_sail_board_lr_mem_read_ram FloatOps H bcfg s mem aq rl pa W8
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
    cbn beta iota zeta; rewrite sail_from_bytes_le8_roundtrip;
    exact (@SailRunRet _ _ _ _ _).
Qed.

(** The generated one-chunk loop for an aligned W8 LR. [Hread] is the
    actual read_ram run above; PMA, global and per-chunk PMP, and the RAM
    aperture test remain separate generated runs.  The LR's aq/rl flags are
    preserved both in its access type and in read_kind_of_flags. *)
Theorem sail_checked_mem_read_lr_w8_from_runs {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    (pa : paddr) (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (state : S) (info : ST.Phys_Mem_Access_Info) (aq rl : bool)
    (value : word64) tpma tpmp tmmio tread :
  Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.LoadReserved (aq, rl, ST.Data))
      pbmt priv (ST.Physaddr pa) 8 true)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 8
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 8) ->
  sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) 8
      (ST.LoadReserved (aq, rl, ST.Data)) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) 8)
    state false state tmmio ->
  sail_run handle
    (Sail.read_ram (sail_lr_read_kind_value aq rl)
      (ST.LoadReserved (aq, rl, ST.Data)) (ST.Physaddr pa) 8 false)
    state (value, Sail.default_meta) state tread ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.LoadReserved (aq, rl, ST.Data)) pbmt priv
      (ST.Physaddr pa) 8 aq (aq && rl) true false)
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
  cbn [Sail.bits_of_physaddr]. change (0 * 8) with 0.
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
  rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_update_full.
  constructor.
Qed.
