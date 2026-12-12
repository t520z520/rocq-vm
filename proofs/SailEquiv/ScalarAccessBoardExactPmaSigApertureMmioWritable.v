(** * Successful writable-MMIO checks for chunks inside the SIG aperture *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessGeometry.

Open Scope Z_scope.

Local Definition sig_handle :=
  sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000).

(** Chunks wholly contained in SIG pass the writable-MMIO address check.
    The hart-id premise selects hart zero's device aperture. *)
Lemma sail_sig_aperture_mmio_writable_chunk (pa : paddr) (chunk : Z)
    (s : ST.regstate) (mem : SailPhysicalMemory) :
  0 < chunk ->
  201326592 <= bv_unsigned pa ->
  bv_unsigned pa + chunk <= 201326624 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists trace,
    sail_run sig_handle (Sail.within_mmio_writable (ST.Physaddr pa) chunk)
      (s, mem) true (s, mem) trace.
Proof.
  intros Hchunk Hlo Hhi Hhart.
  assert (Hclint : (bv_unsigned pa + chunk <=? 34340864) = false).
  { apply Z.leb_gt. lia. }
  assert (Hsiglo : (201326592 <=? bv_unsigned pa) = true).
  { now apply Z.leb_le. }
  assert (Hsighi : (bv_unsigned pa + chunk <=? 201326624) = true).
  { now apply Z.leb_le. }
  eexists. unfold Sail.within_mmio_writable, ST.Defs.or_boolM.
  change (Sail.get_config_rvfi tt) with false.
  eapply sail_run_bind with (v := false).
  - unfold Sail.within_clint.
    change (ST.not Sail.plat_have_clint) with false.
    eapply SailRunNext; [reflexivity|]. cbn beta iota zeta.
    rewrite Hhart, (ScalarAccessGeometry.scalar_uint64 pa).
    match goal with
    | |- sail_run _ ?body _ _ _ _ =>
      replace body with
        (ST.returnM ((33554432 <=? bv_unsigned pa) &&
          (bv_unsigned pa + chunk <=? 34340864))) by reflexivity
    end.
    rewrite Hclint, Bool.andb_false_r. constructor.
  - cbn beta iota zeta.
    assert (Hsig : Sail.within_sig (ST.Physaddr pa) chunk = ST.returnM true).
    { unfold Sail.within_sig. rewrite (ScalarAccessGeometry.scalar_uint64 pa).
      change (ST.returnM ((201326592 <=? bv_unsigned pa) &&
        (bv_unsigned pa + chunk <=? 201326624)) = ST.returnM true).
      now rewrite Hsiglo, Hsighi. }
    now rewrite Hsig; constructor.
Qed.
