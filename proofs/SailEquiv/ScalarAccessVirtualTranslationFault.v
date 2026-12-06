(** * First-fragment translation faults through scalar virtual memory *)
From Stdlib Require Import List ZArith Bool.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge MemComposition
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement ScalarAccessAlignedSource
  ScalarAccessSourceGeometry ScalarAccessVirtualRead ScalarAccessVirtualWrite.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_load_translation_fault_source translate cfg cs priv sbuf tlb va w walk exc :
  let paged := translation_active cs (effective_priv cs priv AccLoad) in
  (is_aligned va w = true \/ cfg_sail_scalar_access cfg = true) ->
  scalar_virtual_ranges paged va w = [(va, width_bytes w)] ->
  translate cfg cs tlb priv AccLoad va walk (TransFault exc) ->
  load_scalar_using translate cfg cs priv sbuf tlb va w walk (LoadFault exc va tlb).
Proof.
  intros paged Hpolicy Hranges Htrans. unfold load_scalar_using.
  destruct (is_aligned va w) eqn:Ha.
  - rewrite andb_false_r, split_access_chunks_aligned.
    + apply LoadChunks_Fault. now apply LoadChunk_TransFault.
    + now apply ScalarAccessAlignedSource.scalar_aligned_remainder.
  - destruct Hpolicy as [Hbad|Hscalar]; [discriminate|].
    cbn [negb andb]. rewrite Hscalar. fold paged. rewrite Hranges.
    now apply ScalarReadRangesTranslationFault.
Qed.

Local Lemma scalar_store_translation_fault_source translate cfg cs priv sbuf tlb va w bytes walk exc :
  let paged := translation_active cs (effective_priv cs priv AccStore) in
  (is_aligned va w = true \/ cfg_sail_scalar_access cfg = true) ->
  scalar_virtual_ranges paged va w = [(va, width_bytes w)] ->
  translate cfg cs tlb priv AccStore va walk (TransFault exc) ->
  store_scalar_using translate cfg cs priv sbuf tlb va w bytes walk (StoreFault exc va sbuf tlb).
Proof.
  intros paged Hpolicy Hranges Htrans. unfold store_scalar_using.
  destruct (is_aligned va w) eqn:Ha.
  - rewrite andb_false_r, split_access_chunks_aligned.
    + apply StoreChunks_Fault. now apply StoreChunk_TransFault.
    + now apply ScalarAccessAlignedSource.scalar_aligned_remainder.
  - destruct Hpolicy as [Hbad|Hscalar]; [discriminate|].
    cbn [negb andb]. rewrite Hscalar. fold paged. rewrite Hranges.
    now apply ScalarWriteRangesTranslationFault.
Qed.

Local Lemma scalar_single_virtual_fragment va paged w :
  scalar_virtual_ranges paged va w = [(va, width_bytes w)] ->
  exists first second,
    @Sail.split_on_page_boundary 64 va (width_bytes_Z w) = ST.returnM (first, second) /\
    (paged && (second >? 0))%bool = false.
Proof.
  intros Hranges.
  destruct (sail_scalar_virtual_ranges_agree va paged w) as (first & second & Hsplit & Hplan).
  exists first, second. split; [exact Hsplit|].
  rewrite Z.gtb_ltb. rewrite Hranges in Hplan.
  destruct (paged && (0 <? second))%bool; [discriminate Hplan | reflexivity].
Qed.

Theorem scalar_virtual_load_translation_fault_agrees bcfg cfg translate cs priv sbuf tlb
    s initial_mem s' translated_mem (va : vaddr) w ai walk exc ctx paging_trace walk_trace :
  let handle := sail_scalar_physical_effects bcfg in
  let paged := translation_active cs (effective_priv cs priv AccLoad) in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg s', ctx, sail_pc s') in
  (is_aligned va w = true \/ cfg_sail_scalar_access cfg = true) ->
  scalar_virtual_ranges paged va w = [(va, width_bytes w)] ->
  translate cfg cs tlb priv AccLoad va walk (TransFault exc) ->
  sail_exception_outcome ctx = HTrap false (exception_code exc) va ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, initial_mem) paged (s, initial_mem) paging_trace ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (ST.AccessInfo_eff_privilege ai))
    (s, initial_mem) (Values.Err (ctx, tt)) (s', translated_mem) walk_trace ->
  exists trace,
    load_scalar_using translate cfg cs priv sbuf tlb va w walk (LoadFault exc va tlb) /\
    sail_exception_outcome ctx = HTrap false (exception_code exc) va /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (s, initial_mem) (Values.Err outcome) (s', translated_mem) trace.
Proof.
  intros handle paged outcome Hpolicy Hranges Hsource Houtcome Hpaging Hwalk.
  destruct (scalar_single_virtual_fragment va paged w Hranges) as (first & second & Hsplit & Hsingle).
  assert (Htranslate : exists tr, sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
    (s, initial_mem) (Values.Err outcome) (s', translated_mem) tr).
  { unfold Sail.translate_and_read_value. eexists.
    eapply sail_run_bind; [exact Hwalk|]. cbn beta iota zeta.
    unfold Sail.trap, outcome, sail_priv_reg, sail_pc.
    econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htranslate as [ttf Hfault].
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists tr, sail_run handle (ST.Defs.read_reg reg)
      (s, initial_mem) current (s, initial_mem) tr)
    by (eexists; econstructor; [reflexivity|constructor]).
  destruct Hpre as [tr Hpre].
  eexists. split; [now eapply scalar_load_translation_fault_source| split; [exact Houtcome|]].
  eapply sail_vmem_read_addr_single_fragment_fault; try eassumption.
  - intros T e [regs ram]. reflexivity.
  - apply MemComposition.memory_trigger_before_disabled.
  - reflexivity.
Qed.

Theorem scalar_virtual_store_translation_fault_agrees bcfg cfg translate cs priv sbuf tlb
    s initial_mem s' translated_mem (va : vaddr) w (data : mword (8 * width_bytes_Z w))
    ai bytes walk exc ctx paging_trace walk_trace :
  let handle := sail_scalar_physical_effects bcfg in
  let paged := translation_active cs (effective_priv cs priv AccStore) in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg s', ctx, sail_pc s') in
  (is_aligned va w = true \/ cfg_sail_scalar_access cfg = true) ->
  scalar_virtual_ranges paged va w = [(va, width_bytes w)] ->
  translate cfg cs tlb priv AccStore va walk (TransFault exc) ->
  sail_exception_outcome ctx = HTrap false (exception_code exc) va ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, initial_mem) paged (s, initial_mem) paging_trace ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (s, initial_mem) (Values.Err (ctx, tt)) (s', translated_mem) walk_trace ->
  exists trace,
    store_scalar_using translate cfg cs priv sbuf tlb va w bytes walk (StoreFault exc va sbuf tlb) /\
    sail_exception_outcome ctx = HTrap false (exception_code exc) va /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) data (ST.Store ST.Data) ai false false false)
      (s, initial_mem) (Values.Err outcome) (s', translated_mem) trace.
Proof.
  intros handle paged outcome Hpolicy Hranges Hsource Houtcome Hpaging Hwalk.
  destruct (scalar_single_virtual_fragment va paged w Hranges) as (first & second & Hsplit & Hsingle).
  assert (Htranslate : exists tr, sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr va) (width_bytes_Z w) data (ST.Store ST.Data) ai false false false)
    (s, initial_mem) (Values.Err outcome) (s', translated_mem) tr).
  { unfold Sail.translate_and_write_value. eexists.
    eapply sail_run_bind; [exact Hwalk|]. cbn beta iota zeta.
    unfold Sail.trap, outcome, sail_priv_reg, sail_pc.
    econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htranslate as [ttf Hfault].
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists tr, sail_run handle (ST.Defs.read_reg reg)
      (s, initial_mem) current (s, initial_mem) tr)
    by (eexists; econstructor; [reflexivity|constructor]).
  destruct Hpre as [tr Hpre].
  destruct (sail_vmem_write_addr_single_fragment handle ltac:(intros T e [regs ram]; reflexivity)
    (ST.Virtaddr va) w ai data (s, initial_mem) (s', translated_mem) current paged first second
    tr paging_trace ttf Hpre ltac:(apply MemComposition.memory_trigger_before_disabled)
    eq_refl Hsplit Hsingle Hpaging Hfault) as (trace & Hrun & _).
  exists trace. split; [now eapply scalar_store_translation_fault_source| split; assumption].
Qed.
