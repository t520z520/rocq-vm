(** * Successful RAM iterations of Sail's generated checked scalar read *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From Riscv Require Import sail_riscv_types.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  MemMisalignedMacro.

Import ListNotations.
Open Scope Z_scope.
Local Open Scope string_scope.

Section GeneratedLoop.
  Import ST.Defs.
  Import ST.
  Import Sail.

  Definition scalar_read_loop_body width N split_width (priv : Privilege)
      (paddr_bits : mword 64) (last : Z) :=
    let access := ST.Load ST.Data in
    let rk := ST.Read_plain in
    let meta := false in
    let step := 1 in
    (fun '(data, finished, i) =>
         (liftR (assert_exp' true "loop dummy assert") >>= fun _ =>
          let offset := i in
          let paddr := Physaddr ((add_vec_int (paddr_bits) ((Z.mul (offset) (split_width))))) in
          liftR ((pmpCheck (paddr) (split_width) (access) (priv))) >>= fun (w__2 : option ExceptionType) =>
          match w__2 with
          | Some e =>
             (early_return ((Err ((paddr, e)))
              : result ((mword (8 * width) * unit)) ((physaddr * ExceptionType))) :
               MR (result ((mword (8 * width) * unit)) ((physaddr * ExceptionType))) unit)
              : MR (result ((mword (8 * width) * unit)) ((physaddr * ExceptionType))) (unit)
          | None => returnR (result ((mword (8 * width) * unit)) ((physaddr * ExceptionType))) (tt)
          end >>
          liftR ((within_mmio_readable (paddr) (split_width))) >>= fun (w__3 : bool) =>
          (if w__3
             return
             MR (result ((mword (8 * width) * unit)) ((physaddr * ExceptionType))) (mword (8 * split_width))
           then
             liftR ((mmio_read (access) (paddr) (split_width))) >>= fun (w__4 : result (mword (8 * split_width)) ((physaddr * ExceptionType))) =>
             match w__4 with
             | Err e =>
                (early_return ((Err (e))
                 : result ((mword (8 * width) * unit)) ((physaddr * ExceptionType))) :
                  MR (result ((mword (8 * width) * unit)) ((physaddr * ExceptionType))) (mword (8 * split_width)))
                 : MR (result ((mword (8 * width) * unit)) ((physaddr * ExceptionType))) (mword (8 * split_width))
             | Ok mmio_data =>
                returnR (result ((mword (8 * width) * unit)) ((physaddr * ExceptionType))) (mmio_data)
             end
              : MR (result ((mword (8 * width) * unit)) ((physaddr * ExceptionType))) (mword (8 * split_width))
           else
             liftR ((read_ram (rk) (access) (paddr) (split_width) (meta))) >>= fun '((ram_data, _meta)) =>
             returnR (result ((mword (8 * width) * unit)) ((physaddr * ExceptionType))) (ram_data)) >>= fun split_data =>
          let data : mword (8 * N * split_width) :=
            update_subrange_vec_dec (data)
              ((Z.sub ((Z.mul ((Z.mul (8) ((Z.add (offset) (1))))) (split_width))) (1)))
              ((Z.mul ((Z.mul (8) (offset))) (split_width))) ((autocast (T := mword)  split_data)) in
          let '((finished, i)) :=
            (if Z.eqb (offset) (last) then
               let finished : bool := true in
               (finished, i)
             else
               let i : Z := Z.add (offset) (step) in
               (finished, i))
             : (bool * Z) in
          returnR (result ((mword (8 * width) * unit)) ((physaddr * ExceptionType))) ((data, finished, i)))
          : MR (result ((mword (8 * width) * unit)) ((physaddr * ExceptionType))) ((mword (8 * N * split_width) * bool * Z))).
End GeneratedLoop.
Local Close Scope string_scope.

Definition scalar_read_insert count chunk (data : mword (8 * count * chunk))
    (i : Z) (value : mword (8 * chunk)) : mword (8 * count * chunk) :=
  update_subrange_vec_dec data (8 * (i + 1) * chunk - 1) (8 * i * chunk)
    (autocast value).

Fixpoint scalar_read_accumulate count chunk (more : nat)
    (piece : Z -> mword (8 * chunk)) (i : Z) (data : mword (8 * count * chunk))
    : mword (8 * count * chunk) :=
  let data' := scalar_read_insert count chunk data i (piece i) in
  match more with
  | O => data'
  | S remaining => scalar_read_accumulate count chunk remaining piece (i + 1) data'
  end.

Definition scalar_read_result width :=
  Values.result (mword (8 * width) * unit) (ST.physaddr * ST.ExceptionType).

Lemma scalar_read_loop_success {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    width count chunk priv (pa : paddr) (state : S)
    (piece : Z -> mword (8 * chunk)) :
  (forall i, 0 <= i < count ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * chunk)) in
    exists tp tm td,
      sail_run handle (Sail.pmpCheck addr chunk (ST.Load ST.Data) priv)
        state None state tp /\
      sail_run handle (Sail.within_mmio_readable addr chunk)
        state false state tm /\
      sail_run handle (Sail.read_ram ST.Read_plain (ST.Load ST.Data) addr chunk false)
        state (piece i, tt) state td) ->
  forall more i limit data (a : Acc (Zwf.Zwf 0) limit),
    0 <= i ->
    i + Z.of_nat more = count - 1 ->
    Z.of_nat more <= limit ->
    exists trace, sail_run handle
      (ST.Defs.catch_early_return
        (ST.Defs.bind
          (ST.Defs.untilMT' limit (data, false, i)
            (fun '(_, finished, _) => ST.Defs.returnR (scalar_read_result width) finished)
            (scalar_read_loop_body width count chunk priv pa (count - 1)) a)
          (fun '(final_data, _, _) =>
            ST.Defs.returnR (scalar_read_result width)
              (Values.Ok (autocast final_data, tt)))))
      state (Values.Ok (autocast (scalar_read_accumulate count chunk more piece i data), tt))
      state trace.
Proof.
  intros Hpiece more.
  induction more as [|more IH]; intros i limit data a Hnonneg Hlast Hlimit.
  all: destruct (Hpiece i ltac:(lia)) as (tp & tm & td & Hp & Hm & Hd).
  all: destruct (Z_ge_dec limit 0) as [g|] eqn:Hge; [|lia].
  2: destruct (IH (i + 1) (limit - 1)
      (scalar_read_insert count chunk data i (piece i)) (ST.Defs._limit_reduces a g)
      ltac:(lia) ltac:(lia) ltac:(lia)) as [trace Hrun].
  all: eexists; rewrite MemMisalignedMacro.untilMT'_unfold, Hge.
  all: unfold scalar_read_loop_body at 1; cbn beta iota zeta.
  all: rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
  all: eapply run_lift_then_catch3; [exact Hnoextra | exact Hp |].
  all: cbn beta iota; try rewrite mr_seq_return.
  all: eapply run_lift_then_catch3; [exact Hnoextra | exact Hm |].
  all: cbn beta iota.
  all: eapply MemMisalignedMacro.run_lift_then_catch4; [exact Hnoextra | exact Hd |].
  all: cbn beta iota zeta; try rewrite mr_bind_return.
  - assert (Hdone : (i =? count - 1) = true) by (apply Z.eqb_eq; lia).
    rewrite Hdone. cbn beta iota.
    repeat rewrite mr_bind_return.
    constructor.
  - assert (Hdone : (i =? count - 1) = false) by (apply Z.eqb_neq; lia).
    rewrite Hdone.
    cbn [ST.Defs.bind ST.Defs.returnR ST.Defs.returnm ST.Interface.iMon_bind].
    exact Hrun.
Qed.

Theorem sail_checked_scalar_ram_read_from_chunks {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    width (more : nat) chunk (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (pa : paddr) (state : S) (info : ST.Phys_Mem_Access_Info) tpma
    (piece : Z -> mword (8 * chunk)) :
  let count := Z.of_nat (Datatypes.S more) in
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) width false)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) width
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (count, chunk) ->
  (forall i, 0 <= i < count ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * chunk)) in
    exists tp tm td,
      sail_run handle (Sail.pmpCheck addr chunk (ST.Load ST.Data) priv)
        state None state tp /\
      sail_run handle (Sail.within_mmio_readable addr chunk)
        state false state tm /\
      sail_run handle (Sail.read_ram ST.Read_plain (ST.Load ST.Data) addr chunk false)
        state (piece i, tt) state td) ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) width
      false false false false)
    state
    (Values.Ok (autocast (scalar_read_accumulate count chunk more piece 0
      (Sail.zeros' (8 * count * chunk))), tt))
    state trace.
Proof.
  intros count Hpma Hsplit Hpiece.
  destruct (scalar_read_loop_success handle Hnoextra width count chunk priv pa state piece
    Hpiece more 0 count (Sail.zeros' (8 * count * chunk)) (ST.Defs.Zwf_guarded count)
    ltac:(lia) ltac:(unfold count; lia) ltac:(unfold count; lia)) as [trace Hrun].
  eexists. unfold Sail.checked_mem_read.
  eapply run_lift_then_catch; [exact Hnoextra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags
       Sail.bits_of_physaddr].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta. unfold ST.Defs.untilMT.
  exact Hrun.
Qed.
