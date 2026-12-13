(** * Generated virtual address reported for a scalar physical access denial *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun MemComposition.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_scalar_fault_address_paged {S} (handle : effect_handler_on S)
    ai (va : vaddr) (pa fault : paddr) state paging_trace :
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    state true state paging_trace ->
  sail_run handle (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr fault))
    state (scalar_fault_address va pa fault) state paging_trace.
Proof.
  intro Hpaging. unfold Sail.exception_vaddr.
  replace paging_trace with (paging_trace ++ []) by now rewrite app_nil_r.
  eapply sail_run_bind; [exact Hpaging |].
  cbn beta iota zeta.
  change (Sail.xlen - 1) with (8 * 1 * width_bytes_Z W8 - 1).
  pose proof (MemComposition.sail_subrange_full_width W8 (@sub_vec 64 fault pa)) as Hfull.
  rewrite autocast_refl in Hfull.
  lazymatch goal with |- context[subrange_vec_dec ?word ?hi ?lo] =>
    replace (subrange_vec_dec word hi lo) with (@sub_vec 64 fault pa)
      by (symmetry; exact Hfull)
  end.
  assert (Haddr : @add_vec 64 va (@sub_vec 64 fault pa) = scalar_fault_address va pa fault).
  { unfold scalar_fault_address. change (bv_add va (bv_sub fault pa) =
      bv_add_Z va (bv_unsigned fault - bv_unsigned pa)).
    apply bv_eq. rewrite bv_add_unsigned, bv_sub_unsigned, bv_add_Z_unsigned.
    unfold bv_wrap. rewrite Z.add_mod_idemp_r by (apply Z.pow_nonzero; lia).
    reflexivity. }
  rewrite Haddr. constructor.
Qed.

Theorem sail_translate_and_write_scalar_announce_fault {S} (handle : effect_handler_on S)
    (va : vaddr) (pa fault : paddr) width (value : mword (8 * width)) ai pbmt meta e target outcome
    state translated checked addressed final translate_trace announce_trace address_trace trap_trace :
  let priv := ST.AccessInfo_eff_privilege ai in
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) priv)
    state (Values.Ok (ST.Physaddr pa, pbmt, meta)) translated translate_trace ->
  sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width priv (ST.Store ST.Data) pbmt
      false false false)
    translated (Values.Err (ST.Physaddr fault, e)) checked announce_trace ->
  sail_run handle (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr fault))
    checked target addressed address_trace ->
  sail_run handle (Sail.memory_exception e target ai) addressed outcome final trap_trace ->
  sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) width value (ST.Store ST.Data) ai
      false false false)
    state (Values.Err outcome) final (translate_trace ++ announce_trace ++ address_trace ++ trap_trace).
Proof.
  intros priv Htranslate Hannounce Haddress Htrap.
  unfold Sail.translate_and_write_value.
  eapply sail_run_bind; [exact Htranslate |].
  cbn beta iota zeta.
  assert (Hand : forall m : ST.M bool,
    ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false) by reflexivity.
  assert (Hbind : forall {A B} (a : A) (k : A -> ST.M B),
    ST.Defs.bind (ST.returnM a) k = k a) by reflexivity.
  rewrite Hand, Hbind. cbn beta iota.
  eapply sail_run_bind; [exact Hannounce |].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Haddress |].
  rewrite <- (app_nil_r trap_trace).
  eapply sail_run_bind; [exact Htrap | constructor].
Qed.

Theorem sail_translate_and_read_scalar_physical_fault {S} (handle : effect_handler_on S)
    (va : vaddr) (pa fault : paddr) width ai pbmt meta e target outcome
    state translated checked addressed final translate_trace read_trace address_trace trap_trace :
  let priv := ST.AccessInfo_eff_privilege ai in
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) priv)
    state (Values.Ok (ST.Physaddr pa, pbmt, meta)) translated translate_trace ->
  sail_run handle (Sail.mem_read (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) width false false false)
    translated (Values.Err (ST.Physaddr fault, e)) checked read_trace ->
  sail_run handle (Sail.exception_vaddr ai (ST.Virtaddr va) (ST.Physaddr pa) (ST.Physaddr fault))
    checked target addressed address_trace ->
  sail_run handle (Sail.memory_exception e target ai) addressed outcome final trap_trace ->
  sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
    state (Values.Err outcome) final (translate_trace ++ read_trace ++ address_trace ++ trap_trace).
Proof.
  intros priv Htranslate Hread Haddress Htrap.
  unfold Sail.translate_and_read_value.
  eapply sail_run_bind; [exact Htranslate |].
  cbn beta iota zeta. eapply sail_run_bind; [exact Hread |].
  cbn beta iota zeta. eapply sail_run_bind; [exact Haddress |].
  rewrite <- (app_nil_r trap_trace).
  eapply sail_run_bind; [exact Htrap | constructor].
Qed.
