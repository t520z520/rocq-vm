(** * One-chunk generated SC address announcement *)
From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  MemMisalignedMacro LrScEquiv ScalarAccessVirtualRead
  ScalarAccessBoardScRamEffects.

Import ListNotations.
Open Scope Z_scope.

(** Generated [mem_write_ea] for an aligned W8 SC emits its address announce
    after the access-info, single-fragment split, per-fragment PMP, and
    non-MMIO checks. All checks and the announce run use the supplied handler,
    so this lemma composes directly with the board-specific certificates. *)
Theorem sail_sc_mem_write_ea_w8 {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    aq rl (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (pa : paddr) (state : S) (info : ST.Phys_Mem_Access_Info)
    tpma tpmp tmmio tannounce :
  sail_run handle
    (Sail.check_pma_with_pmp_priority
      (ST.StoreConditional (aq, rl, ST.Data)) pbmt priv
      (ST.Physaddr pa) 8 true)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 8
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 8) ->
  sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) 8
      (ST.StoreConditional (aq, rl, ST.Data)) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 8)
    state false state tmmio ->
  sail_run handle
    (Sail.write_ram_ea (LrScEquiv.sail_sc_write_kind_value aq rl)
      (ST.StoreConditional (aq, rl, ST.Data)) (ST.Physaddr pa) 8)
    state tt state tannounce ->
  exists trace, sail_run handle
    (Sail.mem_write_ea (ST.Physaddr pa) 8 priv
      (ST.StoreConditional (aq, rl, ST.Data)) pbmt
      (andb aq rl) rl true)
    state (Values.Ok tt) state trace.
Proof.
  intros Hpma Hsplit Hpmp Hmmio Hannounce.
  eexists. unfold Sail.mem_write_ea.
  eapply run_lift_then_catch; [exact Hnoextra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing].
  rewrite LrScEquiv.sail_sc_write_kind_exact.
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr]. rewrite Z.mul_0_l, ScalarAccessVirtualRead.add_addr_zero.
  eapply run_lift_then_catch3; [exact Hnoextra | exact Hpmp |].
  cbn beta iota zeta. unfold ST.Defs.bind0.
  eapply MemMisalignedMacro.run_lift_then_catch4;
    [exact Hnoextra | exact Hmmio |].
  cbn beta iota zeta.
  eapply run_lift_then_catch3; [exact Hnoextra | exact Hannounce |].
  cbn beta iota zeta. repeat rewrite mr_bind_return.
  cbn beta iota zeta. constructor.
Qed.
