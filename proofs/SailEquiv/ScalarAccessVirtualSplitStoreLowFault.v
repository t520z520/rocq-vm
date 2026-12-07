(** * A generated split STORE stops when its first fragment faults *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn ClockBridge PCBridge
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement MemComposition
  ScalarAccessVirtualRead ScalarAccessVirtualWrite ScalarAccessMisalignedRam
  ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_vmem_write_addr_two_fragments_low_fault {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (va : ST.virtaddr) (w : AccessWidth) (ai : ST.AccessInfo) first
    (data : mword (8 * width_bytes_Z w)) state final priv outcome
    tpriv tpaging tlow :
  let width := width_bytes_Z w in
  let second := width - first in
  0 < first < width ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state priv state tpriv ->
  Sail.match_memory_trigger_before priv
    (ST.TriggerStore (@existT Z
      (fun fragment_width => (mword 64 * mword (8 * fragment_width) * Z)%type)
      width (Sail.bits_of_virtaddr va, data, width)))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Store ST.Data) false = None ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) width = ST.returnM (first, second) ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) state true state tpaging ->
  sail_run handle
    (Sail.translate_and_write_value va first (scalar_virtual_store_piece width data 0 first)
      (ST.Store ST.Data) ai false false false)
    state (Values.Err outcome) final tlow ->
  sail_run handle (Sail.vmem_write_addr va width data (ST.Store ST.Data) ai false false false)
    state (Values.Err outcome) final (tpriv ++ tpaging ++ tlow).
Proof.
  intros width second Hlength Hpriv Hbefore Hmisaligned Hsplit Hpaging Hlow.
  destruct va. cbn [Sail.bits_of_virtaddr] in *.
  unfold Sail.vmem_write_addr.
  replace (Bool.eqb false (Sail.is_store_conditional (ST.Store ST.Data))) with true by reflexivity.
  rewrite ScalarAccessVirtualRead.assert_exp_true_returns_defs.
  try rewrite ScalarAccessVirtualRead.mr_seq_return_defs.
  eapply run_lift_then_catch; [exact no_extra | exact Hpriv |].
  cbn beta iota zeta. cbn [Sail.bits_of_virtaddr]. fold width.
  lazymatch goal with |- context[Sail.match_memory_trigger_before ?p ?t ?g] =>
    lazymatch type of Hbefore with _ = ?response =>
      replace (Sail.match_memory_trigger_before p t g) with response
        by (symmetry; exact Hbefore)
    end
  end.
  rewrite ScalarAccessVirtualRead.mr_lift_return_defs, ScalarAccessVirtualRead.mr_bind_return_defs.
  assert (Hpure : forall A B E (a : A) (k : A -> ST.Defs.monad E B),
    ST.Defs.bind (ST.Defs.returnm (E := E) a) k = k a) by reflexivity.
  assert (Hfirst : (first >? 0) = true) by (apply Z.gtb_lt; lia).
  assert (Hsecond : (second >? 0) = true) by (apply Z.gtb_lt; unfold second; lia).
  destruct (Sail.is_aligned_vaddr (ST.Virtaddr x) width);
    try rewrite Hmisaligned;
    change (ST.not true) with false; change (ST.not false) with true;
    cbn beta iota zeta; repeat rewrite ScalarAccessVirtualRead.mr_seq_return_defs;
    rewrite Hsplit, ScalarAccessVirtualRead.mr_lift_return_defs, ScalarAccessVirtualRead.mr_bind_return_defs.
  all: cbn beta iota zeta; unfold ST.Defs.and_boolM.
  all: eapply run_lift_then_catch2; [exact no_extra | exact Hpaging |].
  all: cbn beta iota zeta; rewrite Hsecond; change (ST.not false) with true.
  all: repeat first [rewrite ScalarAccessVirtualRead.mr_bind_return_defs | rewrite Hpure |
    rewrite ScalarAccessVirtualRead.mr_lift_return_defs | progress cbn beta iota zeta delta [andb]].
  all: cbn [ST.Defs.foreach_ZM_up ST.Defs.foreach_ZM_up' Z.sub Z.abs_nat
    Pos.to_nat Pos.iter_op Nat.add Sail.sys_misaligned_order_decreasing].
  all: change (0 <=? 1) with true; change (0 =? 1) with false;
    cbn beta iota zeta; rewrite Hfirst; cbn beta iota zeta.
  all: cbn [Sail.bits_of_virtaddr]; try rewrite ScalarAccessVirtualRead.add_addr_zero.
  all: rewrite <- (app_nil_r tlow).
  all: eapply run_lift_then_catch3; [exact no_extra | exact Hlow |].
  all: cbn beta iota zeta; unfold ST.Defs.bind0;
    cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind]; constructor.
Qed.

Theorem scalar_virtual_split_store_low_translation_fault_agrees
    board cfg cs priv tlb s final rom ram va w first ai
    (data : mword (8 * width_bytes_Z w)) bytes exc ctx walk paging_trace walk_trace :
  let width := width_bytes_Z w in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg final, ctx, sail_pc final) in
  cfg_sail_scalar_access cfg = true ->
  0 < first < width ->
  translation_active cs (effective_priv cs priv AccStore) = true ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc) ->
  sail_exception_outcome ctx = HTrap false (exception_code exc) va ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) paging_trace ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (s, mem) (Values.Err (ctx, tt)) (final, mem) walk_trace ->
  exists trace,
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
      (StoreFault exc va [] tlb) /\
    sail_exception_outcome ctx = HTrap false (exception_code exc) va /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (final, mem) trace.
Proof.
  intros width handle mem outcome Hpolicy Hfirst Hactive Hsplit Hsource Houtcome Hpaging Hwalk.
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hplan).
  fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  assert (Hsecond : (0 <? width - first) = true) by (apply Z.ltb_lt; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hmisalign : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate Hplan. }
  assert (Hstore : store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes walk
    (StoreFault exc va [] tlb)).
  { apply (proj2 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv [] tlb va w
      bytes walk (StoreFault exc va [] tlb) Hpolicy Hmisalign)).
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccStore)) va w)
      bytes walk (StoreFault exc va [] tlb)).
    rewrite Hactive, Hplan. now constructor. }
  assert (Htranslate : exists tr, sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) first (scalar_virtual_store_piece width data 0 first)
      (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Err outcome) (final, mem) tr).
  { unfold Sail.translate_and_write_value. eexists.
    eapply sail_run_bind; [exact Hwalk|]. cbn beta iota zeta.
    unfold Sail.trap, outcome, sail_priv_reg, sail_pc.
    econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htranslate as [ttf Hfault].
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists tr, sail_run handle (ST.Defs.read_reg reg)
      (s, mem) current (s, mem) tr)
    by (eexists; econstructor; [reflexivity|constructor]).
  destruct Hpre as [tr Hpre].
  exists (tr ++ paging_trace ++ ttf). split; [exact Hstore|]. split; [exact Houtcome|].
  exact (sail_vmem_write_addr_two_fragments_low_fault handle ltac:(intros T e [regs memory]; reflexivity)
    (ST.Virtaddr va) w ai first data (s, mem) (final, mem) current outcome tr paging_trace ttf
    Hfirst Hpre ltac:(apply MemComposition.memory_trigger_before_disabled)
    eq_refl Hsplit Hpaging Hfault).
Qed.
