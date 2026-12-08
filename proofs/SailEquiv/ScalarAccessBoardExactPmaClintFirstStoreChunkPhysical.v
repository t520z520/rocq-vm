(** * Generated checked MMIO writes stop at rejection of the first physical chunk *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  HartStateEquiv PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardExactPmaClintNarrowCheckedRead
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessPmaRangeComposition
  ScalarAccessExecuteStore ScalarAccessGeometry ScalarAccessSourceGeometry
  ScalarAccessMmioStoreWidth ScalarAccessWriteLoop ScalarAccessWriteAnnounce MemMisalignedMacro
  ScalarAccessBoardExactPmaClintWordOddOffsetStoreFault
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowWindowPhysical
  ScalarAccessBoardExactPmaClintSplitWindowSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Lemma sail_clint_checked_first_write_fault addr sys s priv width count chunk info
    (data : mword (8 * width)) tpma tpmp tmmio twrite :
  let pa := ST.Physaddr addr in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  1 <= count <= 8 ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA priv pa width false)
    (s, mem) (Values.Ok info) (s, mem) tpma ->
  Sail.split_misaligned pa width (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (count, chunk) ->
  sail_run handle (Sail.pmpCheck pa chunk (ST.Store ST.Data) priv)
    (s, mem) None (s, mem) tpmp ->
  sail_run handle (Sail.within_mmio_writable pa chunk) (s, mem) true (s, mem) tmmio ->
  sail_run handle (Sail.mmio_write pa chunk (@scalar_write_chunk width chunk data 0))
    (s, mem) (Values.Err (pa, ST.E_SAMO_Access_Fault tt)) (s, mem) twrite ->
  exists trace, sail_run handle
    (Sail.checked_mem_write pa width data (ST.Store ST.Data) ST.PBMT_PMA priv tt false false false)
    (s, mem) (Values.Err (pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros pa mem Hcount Hpma Hsplit Hpmp Hmmio Hwrite.
  assert (Hcases : count = 1 \/ count = 2 \/ count = 3 \/ count = 4 \/
    count = 5 \/ count = 6 \/ count = 7 \/ count = 8) by lia.
  destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]].
  all: eexists; unfold Sail.checked_mem_write.
  all: eapply run_lift_then_catch; [intros T e [regs physical]; reflexivity | exact Hpma |].
  all: cbn beta iota zeta; rewrite mr_bind_return.
  all: rewrite Hsplit, mr_lift_return, mr_bind_return; cbn beta iota zeta.
  all: cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.write_kind_of_flags].
  all: rewrite mr_lift_return, mr_bind_return; cbn beta iota zeta.
  all: unfold ST.Defs.untilMT; cbn [ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  all: rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
  all: cbn [Sail.bits_of_physaddr]; change (0 * chunk) with 0.
  all: rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  all: eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hpmp |].
  all: cbn beta iota zeta; rewrite mr_seq_return.
  all: eapply run_lift_then_catch3; [intros T e [regs physical]; reflexivity | exact Hmmio |].
  all: cbn beta iota zeta.
  all: eapply ScalarAccessMmioStoreWidth.scalar_mmio_run_lift_then_catch4;
    [intros T e [regs physical]; reflexivity | exact Hwrite |].
  all: cbn beta iota zeta.
  all: cbn [ST.Defs.bind0 ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind].
  all: constructor.
Qed.
