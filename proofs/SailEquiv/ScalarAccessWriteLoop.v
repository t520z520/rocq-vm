(** * Successful iterations of Sail's generated checked scalar write *)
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

  Definition scalar_write_loop_body width chunk (wk : write_kind)
      (access : MemoryAccessType mem_payload) (priv : Privilege)
      (paddr_bits : mword 64) (last : Z) (meta : unit)
      (data : mword (8 * width)) :=
    (fun '(finished, i, write_success) =>
         (liftR (assert_exp' true "loop dummy assert") >>= fun _ =>
          let offset := i in
          let paddr := Physaddr (add_vec_int paddr_bits (Z.mul offset chunk)) in
          liftR (pmpCheck paddr chunk access priv) >>= fun pmp_result =>
          match pmp_result with
          | Some e => early_return (Err (paddr, e))
          | None => returnR (result bool (physaddr * ExceptionType)) tt
          end >>
          let write_value :=
            subrange_vec_dec data (8 * (offset + 1) * chunk - 1) (8 * offset * chunk) in
          liftR (within_mmio_writable paddr chunk) >>= fun is_mmio =>
          (if is_mmio then
             liftR (mmio_write paddr chunk (autocast write_value)) >>= fun write_result =>
             match write_result with
             | Ok value => returnR (result bool (physaddr * ExceptionType))
                 (andb write_success value)
             | Err e => early_return (Err e) >>
                 returnR (result bool (physaddr * ExceptionType)) write_success
             end
           else
             liftR (write_ram wk access paddr chunk (autocast write_value) meta) >>=
               fun value => returnR (result bool (physaddr * ExceptionType))
                 (andb write_success value)) >>= fun write_success' =>
          let '(finished', i') :=
            if Z.eqb offset last then (true, i)
            else (finished, Z.add offset 1) in
          returnR (result bool (physaddr * ExceptionType))
            (finished', i', write_success')))
      : (bool * Z * bool) -> MR (result bool (physaddr * ExceptionType))
          (bool * Z * bool).
End GeneratedLoop.
Local Close Scope string_scope.

Definition scalar_write_chunk {width chunk : Z} (data : mword (8 * width))
    (offset : Z) : mword (8 * chunk) :=
  autocast (subrange_vec_dec data (8 * (offset + 1) * chunk - 1) (8 * offset * chunk)).

Definition scalar_write_result := Values.result bool (ST.physaddr * ST.ExceptionType).

(** Run the write loop when every chunk is authorized by PMP, is ordinary RAM,
    and its RAM write succeeds. The state sequence records the writes in
    memory order; no chunk write is issued before its own PMP check. *)
Theorem scalar_write_loop_success {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    width (more : nat) chunk (wk : ST.write_kind) (access : ST.MemoryAccessType ST.mem_payload)
    (priv : ST.Privilege) (pa : paddr) (initial : S)
    (state_at : Z -> S) (data : mword (8 * width)) (meta : unit) :
  forall start last limit (a : Acc (Zwf.Zwf 0) limit),
  state_at start = initial ->
  (forall i, 0 <= i <= last ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * chunk)) in
    exists tp tm td,
      sail_run handle (Sail.pmpCheck addr chunk access priv)
        (state_at i) None (state_at i) tp /\
      sail_run handle (Sail.within_mmio_writable addr chunk)
        (state_at i) false (state_at i) tm /\
      sail_run handle
        (Sail.write_ram wk access addr chunk
          (@scalar_write_chunk width chunk data i) meta)
        (state_at i) true (state_at (i + 1)) td) ->
    0 <= start ->
    start + Z.of_nat more = last ->
    Z.of_nat more <= limit ->
    exists trace, sail_run handle
      (ST.Defs.catch_early_return
        (ST.Defs.bind
          (ST.Defs.untilMT' limit (false, start, true)
            (fun '(finished, _, _) => ST.Defs.returnR scalar_write_result finished)
            (scalar_write_loop_body width chunk wk access priv
              pa last meta data) a)
          (fun '(_, _, success) => ST.Defs.returnR scalar_write_result (Values.Ok success))))
      initial (Values.Ok true) (state_at (start + Z.of_nat (Datatypes.S more))) trace.
Proof.
  intros start last limit a Hinitial Hchunks Hstart Hlast Hlimit.
  revert initial start limit a Hinitial Hstart Hlast Hlimit.
  induction more as [|more IH]; intros initial start limit a Hinitial Hstart Hlast Hlimit.
  - destruct (Z_ge_dec limit 0) as [g|] eqn:Hge; [|lia].
    assert (Hstartlast : start = last) by lia.
    destruct (Hchunks start ltac:(lia)) as (tp & tm & td & Hpmp & Hmmio & Hwrite).
    rewrite Hinitial in Hpmp, Hmmio, Hwrite.
    eexists. rewrite MemMisalignedMacro.untilMT'_unfold, Hge.
    unfold scalar_write_loop_body. cbn beta iota zeta.
    rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
    eapply run_lift_then_catch3; [exact Hnoextra | exact Hpmp |].
    cbn beta iota zeta. unfold ST.Defs.bind0.
    eapply run_lift_then_catch3; [exact Hnoextra | exact Hmmio |].
    cbn beta iota zeta.
    eapply MemMisalignedMacro.run_lift_then_catch4;
      [exact Hnoextra | exact Hwrite |].
    cbn beta iota zeta. try rewrite mr_bind_return.
    assert (Hdone : (start =? last) = true) by (apply Z.eqb_eq; lia).
    rewrite Hdone. cbn beta iota zeta.
    repeat rewrite mr_bind_return. try rewrite mr_bind_returnm.
    replace (start + Z.of_nat 1) with (start + 1) by lia.
    constructor.
  - destruct (Z_ge_dec limit 0) as [g|] eqn:Hge; [|lia].
    destruct (Hchunks start ltac:(lia)) as (tp & tm & td & Hpmp & Hmmio & Hwrite).
    rewrite Hinitial in Hpmp, Hmmio, Hwrite.
    destruct (IH (state_at (start + 1)) (start + 1) (limit - 1) (ST.Defs._limit_reduces a g)
      ltac:(reflexivity) ltac:(lia) ltac:(lia) ltac:(lia))
      as [tail_trace Htail].
    eexists.
    rewrite MemMisalignedMacro.untilMT'_unfold, Hge.
    unfold scalar_write_loop_body at 1. cbn beta iota zeta.
    rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
    eapply run_lift_then_catch3; [exact Hnoextra | exact Hpmp |].
    cbn beta iota zeta. unfold ST.Defs.bind0.
    eapply run_lift_then_catch3; [exact Hnoextra | exact Hmmio |].
    cbn beta iota zeta.
    eapply MemMisalignedMacro.run_lift_then_catch4;
      [exact Hnoextra | exact Hwrite |].
    cbn beta iota zeta. try rewrite mr_bind_return.
    assert (Hdone : (start =? last) = false).
    { apply Z.eqb_neq. lia. }
    rewrite Hdone.
    cbn [ST.Defs.bind ST.Defs.returnR ST.Defs.returnm ST.Interface.iMon_bind].
    replace (start + Z.of_nat (Datatypes.S (Datatypes.S more)))
      with (start + 1 + Z.of_nat (Datatypes.S more)) by (rewrite Nat2Z.inj_succ; lia).
    exact Htail.
Qed.

Theorem sail_checked_scalar_ram_write_from_chunks {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    width (more : nat) chunk (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (pa : paddr) (state : S) (info : ST.Phys_Mem_Access_Info) tpma
    (state_at : Z -> S) (data : mword (8 * width)) :
  let count := Z.of_nat (Datatypes.S more) in
  state_at 0 = state ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) pbmt priv (ST.Physaddr pa) width false)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) width
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (count, chunk) ->
  (forall i, 0 <= i < count ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * chunk)) in
    exists tp tm td,
      sail_run handle (Sail.pmpCheck addr chunk (ST.Store ST.Data) priv)
        (state_at i) None (state_at i) tp /\
      sail_run handle (Sail.within_mmio_writable addr chunk)
        (state_at i) false (state_at i) tm /\
      sail_run handle
        (Sail.write_ram ST.Write_plain (ST.Store ST.Data) addr chunk
          (scalar_write_chunk data i) tt)
        (state_at i) true (state_at (i + 1)) td) ->
  exists trace, sail_run handle
    (Sail.checked_mem_write (ST.Physaddr pa) width data (ST.Store ST.Data) pbmt priv
      tt false false false)
    state (Values.Ok true) (state_at count) trace.
Proof.
  intros count Hinitial Hpma Hsplit Hchunks.
  destruct (scalar_write_loop_success handle Hnoextra width more chunk ST.Write_plain
    (ST.Store ST.Data) priv pa state state_at data tt 0 (count - 1) count
    (ST.Defs.Zwf_guarded count) Hinitial ltac:(intros i Hi; apply Hchunks; lia)
    ltac:(lia) ltac:(unfold count; lia) ltac:(unfold count; lia)) as [trace Hrun].
  rewrite Z.add_0_l in Hrun.
  eexists. unfold Sail.checked_mem_write.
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
