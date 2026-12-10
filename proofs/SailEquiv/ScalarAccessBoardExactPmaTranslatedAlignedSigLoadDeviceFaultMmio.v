(** * Generated SIG decoder rejects the same aligned requests as the source *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM SailInterruptGenerator.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessGeometry Sv39EquivSuperpage
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource
  ScalarAccessBoardExactPmaTranslatedSigPlatformLoadSource
  ScalarAccessBoardExactPmaTranslatedAlignedSigLoadDeviceFaultSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma scalar_sig_load_register_rejected_generated pa w :
  scalar_sig_load_register_rejected pa w ->
  Sail.sig_load (ST.Load ST.Data) (ST.Physaddr pa) (width_bytes_Z w) =
    ST.returnM (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)).
Proof.
  intro Hreject. destruct w; try reflexivity.
  destruct (Hreject eq_refl) as [Hversion Hplatform].
  assert (Hv : @eq_vec 64 pa (@add_vec_int 64 Sail.plat_sig_base Sail.SIG_VERSION_OFFSET) = false).
  { apply eq_vec_false_iff. exact Hversion. }
  assert (Hp : @eq_vec 64 pa (@add_vec_int 64 Sail.plat_sig_base Sail.SIG_PLATFORM_OFFSET) = false).
  { apply eq_vec_false_iff. exact Hplatform. }
  unfold Sail.sig_load.
  lazymatch goal with
  | |- (if ?odd then _ else _) = _ => destruct odd; [reflexivity|]
  end.
  rewrite Hv, Hp.
  destruct (@eq_vec 64 pa (@add_vec_int 64 Sail.plat_sig_base Sail.SIG_GUEST_OFFSET)); reflexivity.
Qed.

Theorem scalar_exact_board_translated_aligned_sig_load_rejected_mmio pa w sys s :
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  range_contains sail_sig_base sail_sig_size pa w = true ->
  scalar_sig_load_register_rejected pa w ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tmmio tread,
    sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) width)
      (s, mem) true (s, mem) tmmio /\
    sail_run handle (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr pa) width)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) tread.
Proof.
  intros width mem Hrange Hreject Hhart.
  unfold range_contains in Hrange. apply bool_decide_eq_true in Hrange.
  change (0x0C000000 <= bv_unsigned pa /\ bv_unsigned pa + width <= 0x0C000020)
    in Hrange.
  assert (Hwidth : 0 < width) by (destruct w; reflexivity).
  assert (Hlast : (bv_unsigned pa + width <=? 0x020C0000) = false)
    by (apply Z.leb_gt; clear - Hwidth Hrange; lia).
  assert (Hfirst : (0x0C000000 <=? bv_unsigned pa) = true) by (apply Z.leb_le; exact (proj1 Hrange)).
  assert (Hend : (bv_unsigned pa + width <=? 0x0C000020) = true) by (apply Z.leb_le; exact (proj2 Hrange)).
  assert (Hsig : Sail.within_sig (ST.Physaddr pa) width = ST.returnM true).
  { change (ST.returnM ((0x0C000000 <=? @uint 64 pa) && (@uint 64 pa + width <=? 0x0C000020))
      = ST.returnM true).
    now rewrite ScalarAccessGeometry.scalar_uint64, Hfirst, Hend. }
  assert (Hclint : exists trace,
    sail_run handle (Sail.within_clint (ST.Physaddr pa) width)
      (s, mem) false (s, mem) trace).
  { eexists. unfold Sail.within_clint.
    change (ST.not Sail.plat_have_clint) with false.
    eapply SailRunNext; [reflexivity|]. cbn beta iota zeta.
    rewrite Hhart, (ScalarAccessGeometry.scalar_uint64 pa).
    match goal with
    | |- sail_run _ ?body _ _ _ _ =>
      replace body with
        (ST.returnM ((0x02000000 <=? bv_unsigned pa) && (bv_unsigned pa + width <=? 0x020C0000)))
        by reflexivity
    end.
    rewrite Hlast, andb_false_r. constructor. }
  destruct Hclint as (tcl & Hclint).
  exists (tcl ++ ([] ++ [])), (tcl ++ ([] ++ [])).
  split.
  - unfold Sail.within_mmio_readable, ST.Defs.or_boolM.
    change (Sail.get_config_rvfi tt) with false.
    eapply sail_run_bind with (v := false); [exact Hclint|].
    cbn beta iota zeta. rewrite Hsig.
    eapply sail_run_bind with (v := true); constructor.
  - unfold Sail.mmio_read.
    eapply sail_run_bind with (v := false); [exact Hclint|].
    cbn beta iota zeta. rewrite Hsig.
    eapply sail_run_bind with (v := true) (tr1 := []) (tr2 := []); [constructor|].
    change (sail_run handle (Sail.sig_load (ST.Load ST.Data) (ST.Physaddr pa) (width_bytes_Z w))
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) []).
    rewrite (scalar_sig_load_register_rejected_generated pa w Hreject). constructor.
Qed.
