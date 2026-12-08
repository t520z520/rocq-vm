(** * Generated checked read of a packed boot ROM byte range *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessReadRam ScalarAccessReadBootRom
  ScalarAccessCheckedPhysicalReadRange.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Theorem sail_exact_board_checked_boot_rom_read_range s mem
    (pa : paddr) (len more chunk : nat) priv pbmt info tpma :
  let count := Z.of_nat (S more) in
  let size := Z.of_nat chunk in
  let state := (s, mem) in
  (len = S more * chunk)%nat ->
  (1 <= chunk)%nat ->
  (len <= 8)%nat ->
  sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa len = true ->
  bv_unsigned pa + Z.of_nat len < bv_modulus 64 ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) pbmt priv
      (ST.Physaddr pa) (Z.of_nat len) false) state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat len)
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (count, size) ->
  (forall i, 0 <= i < count ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * size)) in
    exists tp tm,
      sail_run handle (Sail.pmpCheck addr size (ST.Load ST.Data) priv) state None state tp /\
      sail_run handle (Sail.within_mmio_readable addr size) state false state tm) ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) (Z.of_nat len)
      false false false false)
    state (Values.Ok (scalar_ram_read_payload (sail_boot_rom mem) pa len, tt))
    state trace.
Proof.
  intros count size state Hlen Hmin Hmax Hrange Hnowrap Hpma Hsplit Hguard.
  refine (sail_checked_scalar_physical_read_range board s mem (sail_boot_rom mem)
    (vb_rom_base board) (vb_rom_size board) pa len more chunk priv pbmt info tpma
    Hlen Hmin Hmax Hrange _ Hnowrap Hpma Hsplit Hguard).
  intros addr n Hn Hrom.
  apply sail_read_scalar_boot_rom_from_bytes; [exact Hn|exact Hrom|].
  unfold sail_physical_byte_range in Hrom |- *.
  change (bool_decide (0x1000 <= bv_unsigned addr /\
    bv_unsigned addr + Z.of_nat n <= 0x2000) = true) in Hrom.
  apply bool_decide_eq_true_1 in Hrom as [_ Hend].
  apply bool_decide_eq_false_2.
  intros [Hram _].
  change (0x80000000 <= bv_unsigned addr) in Hram.
  clear - Hram Hend. lia.
Qed.
