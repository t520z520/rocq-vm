(** * Sail checks and announces all ordinary RAM write chunks before data writes *)
From Stdlib Require Import ZArith Lia String.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  MemMisalignedMacro.

Open Scope Z_scope.
Local Open Scope string_scope.

Section GeneratedLoop.
  Import ST.Defs ST Sail.

  Definition scalar_announce_body chunk (priv : Privilege) (base : mword 64) last :
      (bool * Z) -> MR (result unit (physaddr * ExceptionType)) (bool * Z) :=
    let access := Store Data in
    fun '(finished, i) =>
      (liftR (assert_exp' true "loop dummy assert") >>= fun _ =>
       let addr := Physaddr (add_vec_int base (i * chunk)) in
       liftR (pmpCheck addr chunk access priv) >>= fun error =>
       match error with
       | Some e => early_return (Err (addr, e))
       | None =>
           liftR (within_mmio_writable addr chunk) >>= fun mmio =>
           if not mmio then liftR (write_ram_ea Write_plain access addr chunk)
           else returnR (result unit (physaddr * ExceptionType)) tt
       end >>
       let '(finished, i) := if Z.eqb i last then (true, i) else (finished, i + 1) in
       returnR (result unit (physaddr * ExceptionType)) (finished, i)).
End GeneratedLoop.

Local Close Scope string_scope.
Definition scalar_announce_result := Values.result unit (ST.physaddr * ST.ExceptionType).

Lemma scalar_announce_loop_success {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    count chunk (priv : ST.Privilege) (pa : paddr) (state : S) :
  (forall i, 0 <= i < count ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * chunk)) in
    exists tp tm ta,
      sail_run handle (Sail.pmpCheck addr chunk (ST.Store ST.Data) priv)
        state None state tp /\
      sail_run handle (Sail.within_mmio_writable addr chunk) state false state tm /\
      sail_run handle (Sail.write_ram_ea ST.Write_plain (ST.Store ST.Data) addr chunk)
        state tt state ta) ->
  forall more i limit (a : Acc (Zwf.Zwf 0) limit),
    0 <= i ->
    i + Z.of_nat more = count - 1 ->
    Z.of_nat more <= limit ->
    exists trace, sail_run handle
      (ST.Defs.catch_early_return
        (ST.Defs.bind
          (ST.Defs.untilMT' limit (false, i)
            (fun '(finished, _) => ST.Defs.returnR scalar_announce_result finished)
            (scalar_announce_body chunk priv pa (count - 1)) a)
          (fun '(_, _) => ST.Defs.returnR scalar_announce_result (Values.Ok tt))))
      state (Values.Ok tt) state trace.
Proof.
  intros Hchunk more.
  induction more as [|more IH]; intros i limit a Hstart Hlast Hlimit.
  all: destruct (Hchunk i ltac:(lia)) as (tp & tm & ta & Hp & Hm & Ha).
  all: destruct (Z_ge_dec limit 0) as [g|] eqn:Hge; [|lia].
  2: destruct (IH (i + 1) (limit - 1) (ST.Defs._limit_reduces a g)
      ltac:(lia) ltac:(lia) ltac:(lia)) as [trace Hrun].
  all: eexists; rewrite MemMisalignedMacro.untilMT'_unfold, Hge.
  all: unfold scalar_announce_body at 1; cbn beta iota zeta.
  all: rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
  all: eapply run_lift_then_catch3; [exact Hnoextra | exact Hp |].
  all: cbn beta iota zeta; unfold ST.Defs.bind0.
  all: eapply MemMisalignedMacro.run_lift_then_catch4; [exact Hnoextra | exact Hm |].
  all: cbn beta iota zeta.
  all: eapply run_lift_then_catch3; [exact Hnoextra | exact Ha |].
  all: cbn beta iota zeta; try rewrite mr_bind_return.
  - assert (Hdone : (i =? count - 1) = true) by (apply Z.eqb_eq; lia).
    rewrite Hdone. cbn beta iota.
    repeat rewrite mr_bind_return. try rewrite mr_bind_returnm. constructor.
  - assert (Hdone : (i =? count - 1) = false) by (apply Z.eqb_neq; lia).
    rewrite Hdone.
    cbn [ST.Defs.bind ST.Defs.returnR ST.Defs.returnm ST.Interface.iMon_bind].
    exact Hrun.
Qed.

Theorem sail_scalar_ram_announce_from_chunks {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    width (more : nat) chunk (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (pa : paddr) (state : S) (info : ST.Phys_Mem_Access_Info) tpma :
  let count := Z.of_nat (Datatypes.S more) in
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) pbmt priv (ST.Physaddr pa) width false)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) width
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (count, chunk) ->
  (forall i, 0 <= i < count ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * chunk)) in
    exists tp tm ta,
      sail_run handle (Sail.pmpCheck addr chunk (ST.Store ST.Data) priv)
        state None state tp /\
      sail_run handle (Sail.within_mmio_writable addr chunk) state false state tm /\
      sail_run handle (Sail.write_ram_ea ST.Write_plain (ST.Store ST.Data) addr chunk)
        state tt state ta) ->
  exists trace, sail_run handle
    (Sail.mem_write_ea (ST.Physaddr pa) width priv (ST.Store ST.Data) pbmt false false false)
    state (Values.Ok tt) state trace.
Proof.
  intros count Hpma Hsplit Hchunk.
  destruct (scalar_announce_loop_success handle Hnoextra count chunk priv pa state Hchunk
    more 0 count (ST.Defs.Zwf_guarded count)
    ltac:(lia) ltac:(unfold count; lia) ltac:(unfold count; lia)) as [trace Hrun].
  eexists. unfold Sail.mem_write_ea.
  eapply run_lift_then_catch; [exact Hnoextra | exact Hpma |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite Hsplit, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.write_kind_of_flags
       Sail.bits_of_physaddr].
  rewrite mr_lift_return, mr_bind_return.
  cbn beta iota zeta. unfold ST.Defs.untilMT.
  exact Hrun.
Qed.
