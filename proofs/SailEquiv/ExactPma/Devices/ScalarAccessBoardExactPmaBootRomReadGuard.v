(** * Generated MMIO detection rejects addresses below boot ROM's end *)
From Stdlib Require Import ZArith Bool Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailScalarPhysicalBus PmpEquivTorRun.

Open Scope Z_scope.

Lemma sail_exact_board_boot_rom_read_non_mmio s mem (pa : mword 64) width0 :
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  bv_unsigned pa < 0x2000 ->
  exists tr,
    sail_run (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
      (Sail.within_mmio_readable (ST.Physaddr pa) width0)
      (s, mem) false (s, mem) tr.
Proof.
  intros Hhtif Hrom.
  unfold Sail.within_mmio_readable.
  change (Sail.get_config_rvfi tt) with false.
  unfold Sail.within_clint, Sail.within_sig, Sail.within_htif_readable,
    Sail.within_htif_writable, ST.Defs.or_boolM, ST.Defs.and_boolM.
  change (ST.not Sail.plat_have_clint) with false.
  change (ST.not Sail.plat_have_sig) with false.
  cbn beta iota.
  assert (Hclint_b : (if Operators_mwords.uint (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s) >=? 4095
                      then false
                      else (Operators_mwords.uint Sail.plat_clint_base <=? Operators_mwords.uint pa) &&
                           (Operators_mwords.uint pa + Sail.__id width0 <=?
                            Operators_mwords.uint Sail.plat_clint_base + Operators_mwords.uint Sail.plat_clint_size)) = false).
  { destruct (Operators_mwords.uint (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s) >=? 4095); [reflexivity|].
    change (if 64 =? 32 then 34 else 64) with 64.
    rewrite !PmpEquivTorRun.uint_bv_unsigned64. unfold Sail.__id.
    change (if 64 =? 32 then 34 else 64) with 64 in *.
    change (MachineWord.MachineWord.Z_idx 64) with 64%N in *.
    apply andb_false_intro1; apply Z.leb_gt.
    change (bv_unsigned pa < 0x02000000).
    exact (Z.lt_trans (bv_unsigned pa) 0x2000 0x02000000 Hrom ltac:(reflexivity)). }
  assert (Hsig_b : ((Operators_mwords.uint Sail.plat_sig_base <=? Operators_mwords.uint pa) &&
                    (Operators_mwords.uint pa + Sail.__id width0 <=?
                     Operators_mwords.uint Sail.plat_sig_base + Operators_mwords.uint Sail.plat_sig_size)) = false).
  { change (if 64 =? 32 then 34 else 64) with 64 in *.
    rewrite !PmpEquivTorRun.uint_bv_unsigned64. unfold Sail.__id.
    change (MachineWord.MachineWord.Z_idx 64) with 64%N in *.
    apply andb_false_intro1; apply Z.leb_gt.
    change (bv_unsigned pa < 0x0C000000).
    exact (Z.lt_trans (bv_unsigned pa) 0x2000 0x0C000000 Hrom ltac:(reflexivity)). }
  eexists.
  eapply sail_run_bind.
  { econstructor; [reflexivity |]. rewrite Hclint_b. constructor. }
  cbn beta iota.
  eapply sail_run_bind.
  { rewrite Hsig_b. constructor. }
  cbn beta iota.
  eapply sail_run_bind.
  { econstructor; [reflexivity |]. rewrite Hhtif. constructor. }
  cbn beta iota. constructor.
Qed.

