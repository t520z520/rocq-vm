(** * Preserve the ordinary generated one-chunk MMIO write at the selected width *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition ScalarAccessClintCompareWrite
  BoardMmioTrace ClintEquiv_Profile ClintEquiv_TimerW8 SailIrqUpdate SailEarlyReturn
  ScalarAccessWriteLoop MemMisalignedMacro MemComposition ScalarAccessBoardClintCheckedRead
  ScalarAccessBoardMtimecmpRoute.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_mmio_run_lift_then_catch4 {S A B C D R}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (m : ST.M A) (f : A -> ST.MR R B) (g : B -> ST.MR R C)
    (h : C -> ST.MR R D) (k : D -> ST.MR R R) s a sm tm r s' tk :
  sail_run handle m s a sm tm ->
  sail_run handle (ST.Defs.catch_early_return
    (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (f a) g) h) k)) sm r s' tk ->
  sail_run handle (ST.Defs.catch_early_return
    (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (ST.Defs.bind (ST.Defs.liftR m) f) g) h) k))
    s r s' (tm ++ tk)%list.
Proof.
  induction 1 as [|T oc fx st v sf result sr trace Hhandle Hrun IH]; intro Hk.
  - exact Hk.
  - destruct oc; try solve [rewrite no_extra in Hhandle; discriminate].
    all: cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
      ST.Defs.bind ST.Interface.iMon_bind].
    all: econstructor; [exact Hhandle | now apply IH].
Qed.

(** The one-chunk generated checked-write loop takes its MMIO arm when the
    writable aperture test succeeds. This adapter keeps the checks before the
    CLINT write and preserves that write's state transition. *)
Theorem sail_checked_mem_write_mmio_single {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (pa : paddr) (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (state state' : S) (info : ST.Phys_Mem_Access_Info) (w : AccessWidth)
    (data : mword (8 * width_bytes_Z w))
    tpma tpmp tmmio twrite :
  let bytes := width_bytes_Z w in
  Sail.is_aligned_paddr (ST.Physaddr pa) bytes = true ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) pbmt priv
      (ST.Physaddr pa) bytes false) state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) bytes
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, bytes) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) bytes (ST.Store ST.Data) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) bytes)
    state true state tmmio ->
  sail_run handle (Sail.mmio_write (ST.Physaddr pa) bytes data)
    state (Values.Ok true) state' twrite ->
  exists trace, sail_run handle
    (Sail.checked_mem_write (ST.Physaddr pa) bytes data (ST.Store ST.Data)
      pbmt priv tt false false false)
    state (Values.Ok true) state' trace.
Proof.
  intros bytes Haligned Hpma Hsplit Hpmp Hmmio Hwrite.
  assert (Hslice : @ScalarAccessWriteLoop.scalar_write_chunk bytes bytes data 0 = data).
  { unfold ScalarAccessWriteLoop.scalar_write_chunk, bytes.
    destruct w;
      [exact (MemComposition.sail_subrange_full_width W1 data)
      |exact (MemComposition.sail_subrange_full_width W2 data)
      |exact (MemComposition.sail_subrange_full_width W4 data)
      |exact (MemComposition.sail_subrange_full_width W8 data)]. }
  unfold ScalarAccessWriteLoop.scalar_write_chunk in Hslice.
  exists (tpma ++ tpmp ++ tmmio ++ twrite).
  unfold Sail.checked_mem_write.
  eapply run_lift_then_catch; [exact no_extra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing].
  cbn [Sail.write_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  unfold ST.Defs.untilMT.
  cbn [ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr]. change (0 * bytes) with 0.
  rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  eapply run_lift_then_catch3; [exact no_extra | exact Hpmp |].
  cbn beta iota zeta. rewrite mr_seq_return.
  eapply run_lift_then_catch3; [exact no_extra | exact Hmmio |].
  cbn beta iota zeta. rewrite Hslice.
  rewrite <- (app_nil_r twrite).
  eapply scalar_mmio_run_lift_then_catch4; [exact no_extra | exact Hwrite |].
  cbn beta iota zeta. repeat rewrite mr_bind_return.
  cbn [ST.Defs.bind ST.Defs.returnR ST.Defs.returnm ST.Interface.iMon_bind].
  constructor.
Qed.

(** The ordinary generated store value wrapper delegates to the checked
    loop and then its pure callback. *)
Theorem sail_mem_write_value_after_checked_mmio_single {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (pa : paddr) (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (state state' : S) (info : ST.Phys_Mem_Access_Info) (w : AccessWidth)
    (data : mword (8 * width_bytes_Z w))
    tpma tpmp tmmio twrite :
  let bytes := width_bytes_Z w in
  Sail.is_aligned_paddr (ST.Physaddr pa) bytes = true ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) pbmt priv
      (ST.Physaddr pa) bytes false) state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) bytes
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, bytes) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) bytes (ST.Store ST.Data) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) bytes)
    state true state tmmio ->
  sail_run handle (Sail.mmio_write (ST.Physaddr pa) bytes data)
    state (Values.Ok true) state' twrite ->
  exists trace, sail_run handle
    (Sail.mem_write_value (ST.Physaddr pa) bytes data priv (ST.Store ST.Data)
      pbmt false false false)
    state (Values.Ok true) state' trace.
Proof.
  intros bytes Haligned Hpma Hsplit Hpmp Hmmio Hwrite.
  destruct (sail_checked_mem_write_mmio_single handle no_extra pa priv pbmt state state'
    info w data tpma tpmp tmmio twrite Haligned Hpma Hsplit Hpmp Hmmio Hwrite)
    as [tchecked Hchecked].
  exists (tchecked ++ []). unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
  eapply sail_run_bind; [exact Hchecked |]. cbn beta iota zeta. constructor.
Qed.

(** The generated ordinary-store address phase does not announce a RAM write
    for a writable MMIO address; the subsequent value phase performs the CLINT
    update. *)
Theorem sail_mem_write_ea_mmio_single {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (pa : paddr) (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (state : S) (info : ST.Phys_Mem_Access_Info) (w : AccessWidth) tpma tpmp tmmio :
  let bytes := width_bytes_Z w in
  Sail.is_aligned_paddr (ST.Physaddr pa) bytes = true ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) pbmt priv
      (ST.Physaddr pa) bytes false) state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) bytes
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) =
      ST.returnM (1, bytes) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) bytes (ST.Store ST.Data) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) bytes)
    state true state tmmio ->
  exists trace, sail_run handle
    (Sail.mem_write_ea (ST.Physaddr pa) bytes priv (ST.Store ST.Data)
      pbmt false false false)
    state (Values.Ok tt) state trace.
Proof.
  intros bytes Haligned Hpma Hsplit Hpmp Hmmio.
  exists (tpma ++ tpmp ++ tmmio).
  unfold Sail.mem_write_ea.
  eapply run_lift_then_catch; [exact no_extra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.write_kind_of_flags].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  unfold ST.Defs.untilMT. cbn [ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
  cbn [Sail.bits_of_physaddr]. change (0 * bytes) with 0.
  rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  eapply run_lift_then_catch3; [exact no_extra | exact Hpmp |].
  cbn beta iota zeta. unfold ST.Defs.bind0.
  rewrite <- (app_nil_r tmmio).
  eapply scalar_mmio_run_lift_then_catch4; [exact no_extra | exact Hmmio |].
  cbn beta iota zeta. repeat rewrite mr_bind_return.
  cbn [ST.Defs.bind ST.Defs.returnR ST.Defs.returnm ST.Interface.iMon_bind].
  constructor.
Qed.
