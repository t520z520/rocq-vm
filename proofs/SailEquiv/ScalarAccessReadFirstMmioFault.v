(** * A checked scalar load stops at the first device rejection *)
From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  MemMisalignedMacro ScalarAccessReadLoop.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_checked_scalar_read_first_mmio_fault {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    width count chunk (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (pa : paddr) (state : S) (info : ST.Phys_Mem_Access_Info) tpma tpmp tmmio tread :
  0 < count ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) width false)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) width
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (count, chunk) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr (@add_vec_int 64 pa 0)) chunk (ST.Load ST.Data) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_readable (ST.Physaddr (@add_vec_int 64 pa 0)) chunk)
    state true state tmmio ->
  sail_run handle (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr (@add_vec_int 64 pa 0)) chunk)
    state (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) state tread ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) width false false false false)
    state (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) state trace.
Proof.
  intros Hcount Hpma Hsplit Hpmp Hmmio Hread.
  eexists. unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [exact no_extra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags
       Sail.bits_of_physaddr].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta. unfold ST.Defs.untilMT.
  destruct (Z_ge_dec count 0) as [g|] eqn:Hge; [|lia].
  rewrite MemMisalignedMacro.untilMT'_unfold, Hge.
  unfold scalar_read_loop_body. cbn beta iota zeta.
  rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
  rewrite Z.mul_0_l.
  eapply run_lift_then_catch3; [exact no_extra | exact Hpmp |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply run_lift_then_catch3; [exact no_extra | exact Hmmio |].
  cbn beta iota zeta.
  eapply MemMisalignedMacro.run_lift_then_catch4; [exact no_extra | exact Hread | constructor].
Qed.
