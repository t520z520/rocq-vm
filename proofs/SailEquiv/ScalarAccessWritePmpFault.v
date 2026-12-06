(** * Exact first-denied PMP chunk for ordinary scalar stores *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  MemMisalignedMacro ScalarAccessWriteAnnounce ScalarAccessVirtualRead.

Import ListNotations.
Open Scope Z_scope.

(** [scalar_first_denied] identifies the earliest denied physical chunk.  The
    successful prefix is explicit, so the generated store address-announcement
    loop can be shown to finish that prefix before returning at the denied
    chunk. *)
Lemma scalar_first_denied_prefix checks fault :
  scalar_first_denied checks = Some fault ->
  exists prefix width suffix,
    checks = prefix ++ (fault, width, false) :: suffix /\
    Forall (fun '(_, _, allowed) => allowed = true) prefix.
Proof.
  induction checks as [|[[pa width] allowed] suffix IH]; cbn.
  - discriminate.
  - destruct allowed eqn:Hallowed.
    + intro Hdenied. destruct (IH Hdenied) as (prefix & found_width & tail & Hshape & Hprefix).
      exists ((pa, width, true) :: prefix), found_width, tail. split.
      * cbn. now rewrite Hshape.
      * constructor; [reflexivity | exact Hprefix].
    + intro Hdenied. inversion Hdenied; subst fault.
      exists [], width, suffix. split; [reflexivity | constructor].
Qed.

(** The denied element is at a concrete index; every earlier generated chunk
    has the successful PMP result. *)
Lemma scalar_first_denied_index checks fault :
  scalar_first_denied checks = Some fault ->
  exists index width,
    nth_error checks index = Some (fault, width, false) /\
    forall earlier entry,
      (earlier < index)%nat -> nth_error checks earlier = Some entry ->
      let '(_, _, allowed) := entry in allowed = true.
Proof.
  intros Hdenied.
  destruct (scalar_first_denied_prefix _ _ Hdenied)
    as (prefix & width & suffix & Hshape & Hprefix).
  exists (length prefix), width. split.
  - rewrite Hshape, nth_error_app2 by lia.
    replace (length prefix - length prefix)%nat with 0%nat by lia.
    reflexivity.
  - intros earlier entry Hlt Hnth.
    rewrite Hshape, nth_error_app1 in Hnth by lia.
    apply nth_error_In in Hnth.
    destruct entry as [[addr w] allowed].
    change (allowed = true).
    exact (proj1 (Forall_forall _ _) Hprefix (addr, w, allowed) Hnth).
Qed.

(** For ordinary MainMemory stores, a false generated chunk decision is a
    denied PMP check (including the scalar nonstandard-width policy, whose
    byte-addressed PMA condition is true for MainMemory). *)
Lemma scalar_store_first_denied_is_pmp cs eff pa len attrs fault :
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccStore pa len attrs) = Some fault ->
  exists width,
    In (fault, width, false)
      (scalar_physical_checks cs eff AccStore pa len attrs).
Proof.
  intros Hmain Hdenied.
  destruct (scalar_first_denied_prefix _ _ Hdenied)
    as (prefix & width & suffix & Hshape & _).
  exists width. rewrite Hshape. apply in_or_app. right. now left.
Qed.

(** In MainMemory the planner's false store decision is a failed PMP check.
    For native-width plans it is the chunk PMP check; for byte-addressed
    odd-width plans the planner checks the whole range in one PMP scan. *)
Lemma scalar_store_denied_chunk_is_pmp cs eff pa len attrs fault width :
  pma_mem_type attrs = MainMemory ->
  In (fault, width, false)
    (scalar_physical_checks cs eff AccStore pa len attrs) ->
  exists index,
    fault = bv_add_Z pa (Z.of_nat (index * width_bytes (scalar_uniform_width pa len))) /\
    (if scalar_aligned_odd_range pa len then
       pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) (Z.of_nat len)
         AccStore all_pmp_indices = false
     else
       pmp_check (csr_pmp cs) eff fault (scalar_uniform_width pa len) AccStore = false).
Proof.
  intros Hmain Hin.
  unfold scalar_physical_checks in Hin.
  apply in_map_iff in Hin as [index [Heq Hindex]].
  assert (Haddr : bv_add_Z pa (Z.of_nat (index * width_bytes (scalar_uniform_width pa len))) = fault).
  { pose proof (f_equal (fun x => fst (fst x)) Heq) as H. exact H. }
  assert (Hdecision :
    (if scalar_aligned_odd_range pa len
     then (match pma_mem_type attrs with MainMemory => true
           | IOMemory => negb (pma_writable attrs) end) &&
       pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa) (Z.of_nat len) AccStore all_pmp_indices
     else pmp_check (csr_pmp cs)
       eff (bv_add_Z pa
         (Z.of_nat (index * width_bytes (scalar_uniform_width pa len))))
       (scalar_uniform_width pa len) AccStore) = false).
  { pose proof (f_equal snd Heq) as H. exact H. }
  exists index. split; [symmetry; exact Haddr |].
  destruct (scalar_aligned_odd_range pa len) eqn:Hodd.
  - rewrite Hmain in Hdecision. cbn in Hdecision. exact Hdecision.
  - rewrite <- Haddr. exact Hdecision.
Qed.

(** At the first chunk, Sail's generated write-address loop returns the
    physical PMP fault directly.  It has no RAM-data-write event on this path. *)
Lemma sail_scalar_announce_first_pmp_denied {S}
    (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    chunk (priv : ST.Privilege) (pa : paddr) (state : S) e tp :
  sail_run handle
    (Sail.pmpCheck (ST.Physaddr pa) chunk (ST.Store ST.Data) priv)
    state (Some e) state tp ->
  exists trace, sail_run handle
    (ST.Defs.catch_early_return
      (ST.Defs.bind
        (ST.Defs.untilMT' 1 (false, 0)
          (fun '(finished, _) => ST.Defs.returnR scalar_announce_result finished)
          (scalar_announce_body chunk priv pa 0)
          (ST.Defs.Zwf_guarded 1))
        (fun '(_, _) => ST.Defs.returnR scalar_announce_result (Values.Ok tt))))
    state (Values.Err (ST.Physaddr pa, e)) state trace.
Proof.
  intros Hpmp.
  destruct (Z_ge_dec 1 0) as [Hge|Hlt] eqn:Hdec; [|lia].
  eexists. rewrite MemMisalignedMacro.untilMT'_unfold.
  rewrite Hdec.
  unfold scalar_announce_body. cbn beta iota zeta.
  rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
  rewrite Z.mul_0_l, ScalarAccessVirtualRead.add_addr_zero.
  eapply run_lift_then_catch3; [exact Hnoextra | exact Hpmp |].
  cbn beta iota zeta. unfold ST.Defs.bind0.
  cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind
       ST.Interface.iMon_bind].
  constructor.
Qed.

Lemma scalar_announce_loop_first_denied {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    count chunk (priv : ST.Privilege) (pa : paddr) (state : S) denied e tp :
  0 <= denied < count ->
  sail_run handle
    (Sail.pmpCheck (ST.Physaddr (@SailStdpp.Operators_mwords.add_vec_int 64 pa (denied * chunk)))
      chunk (ST.Store ST.Data) priv)
    state (Some e) state tp ->
  (forall i, 0 <= i < denied ->
    let addr := ST.Physaddr (@SailStdpp.Operators_mwords.add_vec_int 64 pa (i * chunk)) in
    exists tcheck tmmio tannounce,
      sail_run handle (Sail.pmpCheck addr chunk (ST.Store ST.Data) priv)
        state None state tcheck /\
      sail_run handle (Sail.within_mmio_writable addr chunk) state false state tmmio /\
      sail_run handle (Sail.write_ram_ea ST.Write_plain (ST.Store ST.Data) addr chunk)
        state tt state tannounce) ->
  forall dist i limit (a : Acc (Zwf.Zwf 0) limit),
    0 <= i ->
    i + Z.of_nat dist = denied ->
    Z.of_nat dist <= limit ->
    exists trace, sail_run handle
      (ST.Defs.catch_early_return
        (ST.Defs.bind
          (ST.Defs.untilMT' limit (false, i)
            (fun '(finished, _) => ST.Defs.returnR scalar_announce_result finished)
            (scalar_announce_body chunk priv pa (count - 1)) a)
          (fun '(_, _) => ST.Defs.returnR scalar_announce_result (Values.Ok tt))))
      state (Values.Err (ST.Physaddr (@SailStdpp.Operators_mwords.add_vec_int 64 pa (denied * chunk)), e))
      state trace.
Proof.
  intros Hdenied Hfail Hchunk dist.
  induction dist as [|dist IH]; intros i limit a Hstart Hlast Hlimit.
  all: destruct (Z_ge_dec limit 0) as [g|] eqn:Hge; [|lia].
  2: destruct (Hchunk i ltac:(lia)) as (ta & tm & te & Hp & Hm & He).
  2: destruct (IH (i + 1) (limit - 1) (ST.Defs._limit_reduces a g)
      ltac:(lia) ltac:(lia) ltac:(lia)) as [trace Hrun].
  all: eexists; rewrite MemMisalignedMacro.untilMT'_unfold, Hge.
  all: unfold scalar_announce_body at 1; cbn beta iota zeta.
  all: rewrite MemMisalignedMacro.assert_true_returns, mr_lift_return, mr_bind_return.
  - replace i with denied by lia.
    eapply run_lift_then_catch3; [exact Hnoextra | exact Hfail |].
    cbn beta iota zeta. unfold ST.Defs.bind0.
    cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind].
    constructor.
  - eapply run_lift_then_catch3; [exact Hnoextra | exact Hp |].
    cbn beta iota zeta. unfold ST.Defs.bind0.
    eapply MemMisalignedMacro.run_lift_then_catch4; [exact Hnoextra | exact Hm |].
    cbn beta iota zeta.
    eapply run_lift_then_catch3; [exact Hnoextra | exact He |].
    cbn beta iota zeta. try rewrite mr_bind_return.
    assert (Hdone : (i =? count - 1) = false) by (apply Z.eqb_neq; lia).
    rewrite Hdone.
    cbn [ST.Defs.bind ST.Defs.returnR ST.Defs.returnm ST.Interface.iMon_bind].
    exact Hrun.
Qed.

Theorem sail_scalar_ram_announce_first_pmp_fault {S} (handle : effect_handler_on S)
    (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    width (more : nat) chunk (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (pa : paddr) (state : S) (info : ST.Phys_Mem_Access_Info) tpma denied e tp :
  let count := Z.of_nat (Datatypes.S more) in
  let address := fun i => ST.Physaddr (@SailStdpp.Operators_mwords.add_vec_int 64 pa (i * chunk)) in
  0 <= denied < count ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) pbmt priv (ST.Physaddr pa) width false)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) width
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (count, chunk) ->
  sail_run handle (Sail.pmpCheck (address denied) chunk (ST.Store ST.Data) priv)
    state (Some e) state tp ->
  (forall i, 0 <= i < denied ->
    exists tcheck tmmio tannounce,
      sail_run handle (Sail.pmpCheck (address i) chunk (ST.Store ST.Data) priv)
        state None state tcheck /\
      sail_run handle (Sail.within_mmio_writable (address i) chunk) state false state tmmio /\
      sail_run handle (Sail.write_ram_ea ST.Write_plain (ST.Store ST.Data) (address i) chunk)
        state tt state tannounce) ->
  exists trace, sail_run handle
    (Sail.mem_write_ea (ST.Physaddr pa) width priv (ST.Store ST.Data) pbmt false false false)
    state (Values.Err (address denied, e)) state trace.
Proof.
  intros count address Hidx Hpma Hsplit Hfail Hchunk.
  destruct (scalar_announce_loop_first_denied handle Hnoextra count chunk priv pa state
    denied e tp Hidx Hfail Hchunk (Z.to_nat denied) 0 count (ST.Defs.Zwf_guarded count)
    ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia) ltac:(rewrite Z2Nat.id by lia; lia)) as [trace Hrun].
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
