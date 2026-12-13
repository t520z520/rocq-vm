(** * Generated scalar loads stop at the first denied PMP chunk *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From Riscv Require Import sail_riscv_types.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  MemMisalignedMacro ScalarAccessReadLoop.

Import ListNotations.
Open Scope Z_scope.

(** Run the generated checked-read loop through a real RAM-read prefix, then
    stop at the first PMP denial. The denied chunk is never read. *)
Lemma scalar_read_loop_first_pmp_denied {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    width count chunk (priv : ST.Privilege) (pa : paddr) (state : S)
    (piece : Z -> mword (8 * chunk)) denied e tp :
  0 <= denied < count ->
  sail_run handle
    (Sail.pmpCheck
      (ST.Physaddr (@add_vec_int 64 pa (denied * chunk))) chunk
      (ST.Load ST.Data) priv)
    state (Some e) state tp ->
  (forall i, 0 <= i < denied ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * chunk)) in
    exists tpmp tmmio tread,
      sail_run handle (Sail.pmpCheck addr chunk (ST.Load ST.Data) priv)
        state None state tpmp /\
      sail_run handle (Sail.within_mmio_readable addr chunk)
        state false state tmmio /\
      sail_run handle
        (Sail.read_ram ST.Read_plain (ST.Load ST.Data) addr chunk false)
        state (piece i, tt) state tread) ->
  forall dist i limit data (a : Acc (Zwf.Zwf 0) limit),
    0 <= i ->
    i + Z.of_nat dist = denied ->
    Z.of_nat dist <= limit ->
    exists trace, sail_run handle
      (ST.Defs.catch_early_return
        (ST.Defs.bind
          (ST.Defs.untilMT' limit (data, false, i)
            (fun '(_, finished, _) =>
              ST.Defs.returnR (scalar_read_result width) finished)
            (scalar_read_loop_body width count chunk priv pa (count - 1)) a)
          (fun '(final_data, _, _) =>
            ST.Defs.returnR (scalar_read_result width)
              (Values.Ok (autocast final_data, tt)))))
      state
      (Values.Err
        (ST.Physaddr (@add_vec_int 64 pa (denied * chunk)), e))
      state trace.
Proof.
  intros Hdenied Hfail Hchunk dist.
  induction dist as [|dist IH]; intros i limit data a Hstart Hlast Hlimit.
  - destruct (Z_ge_dec limit 0) as [g|] eqn:Hge; [|lia].
    assert (Hi : i = denied) by lia.
    subst i. eexists. rewrite MemMisalignedMacro.untilMT'_unfold, Hge.
    unfold scalar_read_loop_body. cbn beta iota zeta.
    rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
    eapply run_lift_then_catch3; [exact Hnoextra | exact Hfail |].
    cbn beta iota zeta. unfold ST.Defs.bind0.
    cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind
         ST.Interface.iMon_bind].
    constructor.
  - destruct (Z_ge_dec limit 0) as [g|] eqn:Hge; [|lia].
    destruct (Hchunk i ltac:(lia)) as (tpmp & tmmio & tread & Hpmp & Hmmio & Hread).
    destruct (IH (i + 1) (limit - 1) (scalar_read_insert count chunk data i (piece i))
      (ST.Defs._limit_reduces a g) ltac:(lia) ltac:(lia) ltac:(lia)) as [tail Htail].
    eexists. rewrite MemMisalignedMacro.untilMT'_unfold, Hge.
    unfold scalar_read_loop_body at 1. cbn beta iota zeta.
    rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
    eapply run_lift_then_catch3; [exact Hnoextra | exact Hpmp |].
    cbn beta iota; try rewrite mr_seq_return.
    eapply run_lift_then_catch3; [exact Hnoextra | exact Hmmio |].
    cbn beta iota.
    eapply MemMisalignedMacro.run_lift_then_catch4;
      [exact Hnoextra | exact Hread |].
    cbn beta iota zeta. try rewrite mr_bind_return.
    assert (Hdone : (i =? count - 1) = false).
    { apply Z.eqb_neq. lia. }
    rewrite Hdone.
    cbn [ST.Defs.bind ST.Defs.returnR ST.Defs.returnm ST.Interface.iMon_bind].
    exact Htail.
Qed.

(** Top-level checked_mem_read wrapper: PMA succeeds, every earlier generated
    chunk performs its RAM read, then PMP denies at the exact physical address. *)
Theorem sail_checked_scalar_ram_read_first_pmp_fault {S}
    (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    width (more : nat) chunk (priv : ST.Privilege)
    (pbmt : ST.page_based_mem_type) (pa : paddr) (state : S)
    (info : ST.Phys_Mem_Access_Info) tpma denied e tp
    (piece : Z -> mword (8 * chunk)) :
  let count := Z.of_nat (Datatypes.S more) in
  0 <= denied < count ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) pbmt priv
      (ST.Physaddr pa) width false)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) width
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) =
      ST.returnM (count, chunk) ->
  sail_run handle
    (Sail.pmpCheck (ST.Physaddr (@add_vec_int 64 pa (denied * chunk)))
      chunk (ST.Load ST.Data) priv)
    state (Some e) state tp ->
  (forall i, 0 <= i < denied ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * chunk)) in
    exists tpmp tmmio tread,
      sail_run handle (Sail.pmpCheck addr chunk (ST.Load ST.Data) priv)
        state None state tpmp /\
      sail_run handle (Sail.within_mmio_readable addr chunk)
        state false state tmmio /\
      sail_run handle
        (Sail.read_ram ST.Read_plain (ST.Load ST.Data) addr chunk false)
        state (piece i, tt) state tread) ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.Load ST.Data) pbmt priv
      (ST.Physaddr pa) width false false false false)
    state
    (Values.Err
      (ST.Physaddr (@add_vec_int 64 pa (denied * chunk)), e))
    state trace.
Proof.
  intros count Hdenied Hpma Hsplit Hfail Hchunk.
  destruct (scalar_read_loop_first_pmp_denied handle Hnoextra width count chunk
    priv pa state piece denied e tp Hdenied Hfail Hchunk
    (Z.to_nat denied) 0 count (Sail.zeros' (8 * count * chunk))
    (ST.Defs.Zwf_guarded count) ltac:(lia)
    ltac:(rewrite Z2Nat.id by lia; lia)
    ltac:(rewrite Z2Nat.id by lia; lia)) as [tr Hloop].
  eexists. unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [exact Hnoextra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing
       Sail.read_kind_of_flags Sail.bits_of_physaddr].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta. unfold ST.Defs.untilMT.
  exact Hloop.
Qed.
