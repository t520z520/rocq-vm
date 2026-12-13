(** * Canonical Sv39 walk faults through the scalar virtual entry points *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge
  PmpEquiv SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed SailPhysicalBusEmbed
  Sv39EquivWalkBody Sv39EquivWalkRun Sv39EquivPteBusTrace Sv39EquivTranslateFault ScalarAccessPaging
  ScalarAccessTrapHandler BoundaryOutcomeAgreement ScalarAccessVirtualTranslationFault.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Definition scalar_sv39_is_page_fault (fault : ST.PTW_Error) : bool :=
  match fault with ST.PTW_No_Access _ => false | _ => true end.

Local Lemma scalar_sv39_walk_exception_code (is_load : bool) fault :
  exception_code (sv39_walk_exception (if is_load then AccLoad else AccStore) fault) =
  scalar_fault_code is_load (scalar_sv39_is_page_fault fault).
Proof. destruct is_load, fault; reflexivity. Qed.

(** For the four standard scalar memory faults, the cause bits determine
    the exception constructor and the address is written to xtval. *)
Lemma scalar_sv39_fault_context_outcome (is_load : bool) fault ctx (va : vaddr) :
  Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap ctx) =
    Z_to_bv 6 (exception_code
      (sv39_walk_exception (if is_load then AccLoad else AccStore) fault)) ->
  ST.ExceptionContext_excinfo ctx = va ->
  ST.ExceptionContext_trap ctx = scalar_fault_type is_load (scalar_sv39_is_page_fault fault) /\
  sail_exception_outcome ctx = HTrap false
    (exception_code (sv39_walk_exception (if is_load then AccLoad else AccStore) fault)) va.
Proof.
  intros Hbits Hva. rewrite scalar_sv39_walk_exception_code in Hbits.
  assert (Hkind : ST.ExceptionContext_trap ctx =
    scalar_fault_type is_load (scalar_sv39_is_page_fault fault)).
  { destruct (ST.ExceptionContext_trap ctx) eqn:Htrap.
    all: repeat match goal with
         | u : unit |- _ => destruct u
         | u : ST.breakpoint_cause |- _ => destruct u
         | u : ST.ext_exc_type |- _ => destruct u
         end.
    all: destruct is_load, (scalar_sv39_is_page_fault fault); try reflexivity.
    all: apply (f_equal (@bv_unsigned 6%N)) in Hbits; vm_compute in Hbits; discriminate Hbits. }
  split; [exact Hkind |].
  unfold sail_exception_outcome.
  rewrite Hkind, Hva, scalar_sv39_walk_exception_code.
  destruct is_load, (scalar_sv39_is_page_fault fault); reflexivity.
Qed.

Local Lemma scalar_sv39_built_context_exact (is_load : bool) fault ctx (va : vaddr) :
  Sail.build_exception_context (ST.Virtaddr va) (Sail.zeros' 64)
    (pmp_sail_access (if is_load then AccLoad else AccStore)) fault ST.S_Stage = ST.returnM ctx ->
  ST.ExceptionContext_trap ctx = scalar_fault_type is_load (scalar_sv39_is_page_fault fault) ->
  ctx = scalar_fault_context is_load (scalar_sv39_is_page_fault fault) va (Sail.zeros' 5).
Proof.
  intros Hbuild Htype.
  assert (Hzero : @Sail.zero_extend' 64 64 va = va).
  { change (bv_zero_extend 64 va = va). apply bv_zero_extend_idemp. }
  destruct is_load, fault;
    repeat match goal with u : unit |- _ => destruct u end;
    cbn [Sail.build_exception_context Sail.translationException pmp_sail_access
      ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm] in Hbuild;
    injection Hbuild as Hctx; subst ctx;
    cbn [ST.ExceptionContext_trap] in Htype;
    unfold scalar_fault_context; now rewrite <- Htype, Hzero.
Qed.

(** Register observations for the canonical S-stage miss. The paging
    portion is provided by the reachable-source paging profile. *)
Record scalar_sv39_fault_registers (cs : CsrState) (eff : PrivilegeMode)
    (va : vaddr) (s : ST.regstate) : Prop := {
  scalar_sv39_fault_paging : scalar_paging_registers cs eff s;
  scalar_sv39_fault_status :
    ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs;
  scalar_sv39_fault_tlb_misses :
    s_stage_tlb_misses s (satp_asid (csr_satp cs)) (Sail.zeros' 14) (va_vpn va);
  scalar_sv39_fault_ukte :
    pmp_sail_priv eff = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0;
  scalar_sv39_fault_sse :
    Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
      MachineWord.N_to_word 1 0;
  scalar_sv39_fault_pbmt :
    Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
      MachineWord.N_to_word 1 0;
}.

Theorem scalar_sv39_canonical_walk_fault_agrees (is_load : bool) bcfg cfg cs priv tlb
    s rom ram (va : vaddr) txns fault :
  let acc := if is_load then AccLoad else AccStore in
  let eff := effective_priv cs priv acc in
  let access := pmp_sail_access acc in
  let sp := pmp_sail_priv eff in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  let exc := sv39_walk_exception acc fault in
  let mem := mkSailPhysicalMemory rom ram in
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  scalar_sv39_fault_registers cs eff va s ->
  sv39_translate_fault_reads cfg cs eff acc base size va s ram access sp table txns fault ->
  translate_addr cfg cs tlb priv acc va txns (TransFault exc) /\
  exists context walk_trace,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.translateAddr (ST.Virtaddr va) access sp) (s, mem)
      (Values.Err (context, tt)) (s, mem) walk_trace /\
    ptw_read_txns base size walk_trace = txns /\
    bus_txns_step (ram_bus_step base size) txns ram ram /\
    sail_exception_outcome context = HTrap false (exception_code exc) va /\
    ST.ExceptionContext_trap context = scalar_fault_type is_load (scalar_sv39_is_page_fault fault) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false /\
    context = scalar_fault_context is_load (scalar_sv39_is_page_fault fault) va (Sail.zeros' 5).
Proof.
  intros acc eff access sp base size table exc mem Hactive Hcanonical Hregs Hreads.
  destruct Hregs as [Hpaging Hstatus Hmiss Hukte Hsse Hpbmt].
  assert (Hnonmachine : eff <> PrivM).
  { intro Hmachine. unfold translation_active in Hactive. rewrite Hmachine in Hactive.
    discriminate Hactive. }
  assert (Hperm_priv : sv39_permission_priv eff sp).
  { unfold sp. destruct eff; [constructor | constructor | contradiction]. }
  assert (Hperm_access : sv39_permission_access acc access).
  { unfold access, acc. destruct is_load; constructor. }
  destruct (Hpaging Hnonmachine) as (Hsatp & Hmisa & Hsxl & _).
  destruct (sv39_translate_canonical_fault_agrees_on_miss_with_context cfg cs tlb priv acc
    base size va s ram access sp txns fault Hactive Hcanonical Hperm_priv Hperm_access
    Hsatp Hstatus Hmiss Hmisa Hsxl Hukte Hsse Hpbmt Hreads)
    as (Hsource & walk_trace & context & Hwalk & Htrace & Hbuild & Hbits & Hva & Hgva).
  destruct (scalar_sv39_fault_context_outcome is_load fault context va Hbits Hva)
    as [Hkind Houtcome].
  assert (Hexact : context = scalar_fault_context is_load (scalar_sv39_is_page_fault fault) va (Sail.zeros' 5)).
  { eapply scalar_sv39_built_context_exact; eassumption. }
  destruct (sail_run_pte_reads_bus_trace base size _ _ _ _ _ _ Hwalk) as [Hbus _].
  rewrite Htrace in Hbus.
  split; [exact Hsource |].
  exists context, walk_trace. split.
  { exact (pte_read_run_embeds_into_scalar_board bcfg rom _ _ _ _ _ _ Hwalk). }
  repeat split; assumption.
Qed.

Theorem scalar_sv39_virtual_load_walk_fault_agrees bcfg cfg cs priv sbuf tlb
    s rom ram (va : vaddr) w ai txns fault :
  let eff := effective_priv cs priv AccLoad in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let sp := pmp_sail_priv eff in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  let exc := sv39_walk_exception AccLoad fault in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  ST.AccessInfo_eff_privilege ai = sp ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  (is_aligned va w = true \/ cfg_sail_scalar_access cfg = true) ->
  scalar_virtual_ranges true va w = [(va, width_bytes w)] ->
  scalar_sv39_fault_registers cs eff va s ->
  sv39_translate_fault_reads cfg cs eff AccLoad base size va s ram (ST.Load ST.Data) sp table txns fault ->
  exists context walk_trace trace,
    load_scalar_using translate_addr cfg cs priv sbuf tlb va w txns (LoadFault exc va tlb) /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) sp)
      (s, mem) (Values.Err (context, tt)) (s, mem) walk_trace /\
    ptw_read_txns base size walk_trace = txns /\
    bus_txns_step (ram_bus_step base size) txns ram ram /\
    sail_exception_outcome context = HTrap false (exception_code exc) va /\
    ST.ExceptionContext_trap context = scalar_fault_type true (scalar_sv39_is_page_fault fault) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false /\
    context = scalar_fault_context true (scalar_sv39_is_page_fault fault) va (Sail.zeros' 5) /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s)))
      (s, mem) trace.
Proof.
  intros eff base size sp table exc mem handle Hai Hactive Hcanonical Hpolicy Hranges Hregs Hreads.
  destruct (scalar_sv39_canonical_walk_fault_agrees true bcfg cfg cs priv tlb s rom ram va txns fault
    Hactive Hcanonical Hregs Hreads)
    as (Hsource & context & walk_trace & Hwalk & Htrace & Hbus & Houtcome & Hkind & Hva & Hgva & Hexact).
  pose proof (scalar_sv39_fault_paging _ _ _ _ Hregs) as Hprofile.
  destruct (sail_scalar_is_vmem_active_board bcfg mem cs eff s Hprofile) as [tpaging Hpaging].
  assert (Hplan : scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)])
    by now rewrite Hactive.
  pose proof Hwalk as Haiwalk.
  change (sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) sp)
    (s, mem) (Values.Err (context, tt)) (s, mem) walk_trace) in Haiwalk.
  change (sail_run handle (Sail.is_vmem_active sp) (s, mem)
    (translation_active cs eff) (s, mem) tpaging) in Hpaging.
  rewrite <- Hai in Haiwalk, Hpaging.
  destruct (scalar_virtual_load_translation_fault_agrees bcfg cfg translate_addr cs priv sbuf tlb
    s mem s mem va w ai txns exc context tpaging walk_trace
    Hpolicy Hplan Hsource Houtcome Hpaging Haiwalk) as (trace & Hload & _ & Hvirtual).
  exists context, walk_trace, trace. repeat split; assumption.
Qed.

Theorem scalar_sv39_virtual_store_walk_fault_agrees bcfg cfg cs priv sbuf tlb
    s rom ram (va : vaddr) w (data : mword (8 * width_bytes_Z w)) ai bytes txns fault :
  let eff := effective_priv cs priv AccStore in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let sp := pmp_sail_priv eff in
  let table := Sail._get_Satp64_PPN (Sail.Mk_Satp64 (csr_satp cs)) in
  let exc := sv39_walk_exception AccStore fault in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  ST.AccessInfo_eff_privilege ai = sp ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  (is_aligned va w = true \/ cfg_sail_scalar_access cfg = true) ->
  scalar_virtual_ranges true va w = [(va, width_bytes w)] ->
  scalar_sv39_fault_registers cs eff va s ->
  sv39_translate_fault_reads cfg cs eff AccStore base size va s ram (ST.Store ST.Data) sp table txns fault ->
  exists context walk_trace trace,
    store_scalar_using translate_addr cfg cs priv sbuf tlb va w bytes txns (StoreFault exc va sbuf tlb) /\
    sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) sp)
      (s, mem) (Values.Err (context, tt)) (s, mem) walk_trace /\
    ptw_read_txns base size walk_trace = txns /\
    bus_txns_step (ram_bus_step base size) txns ram ram /\
    sail_exception_outcome context = HTrap false (exception_code exc) va /\
    ST.ExceptionContext_trap context = scalar_fault_type false (scalar_sv39_is_page_fault fault) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false /\
    context = scalar_fault_context false (scalar_sv39_is_page_fault fault) va (Sail.zeros' 5) /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w) data (ST.Store ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s)))
      (s, mem) trace.
Proof.
  intros eff base size sp table exc mem handle Hai Hactive Hcanonical Hpolicy Hranges Hregs Hreads.
  destruct (scalar_sv39_canonical_walk_fault_agrees false bcfg cfg cs priv tlb s rom ram va txns fault
    Hactive Hcanonical Hregs Hreads)
    as (Hsource & context & walk_trace & Hwalk & Htrace & Hbus & Houtcome & Hkind & Hva & Hgva & Hexact).
  pose proof (scalar_sv39_fault_paging _ _ _ _ Hregs) as Hprofile.
  destruct (sail_scalar_is_vmem_active_board bcfg mem cs eff s Hprofile) as [tpaging Hpaging].
  assert (Hplan : scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)])
    by now rewrite Hactive.
  pose proof Hwalk as Haiwalk.
  change (sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) sp)
    (s, mem) (Values.Err (context, tt)) (s, mem) walk_trace) in Haiwalk.
  change (sail_run handle (Sail.is_vmem_active sp) (s, mem)
    (translation_active cs eff) (s, mem) tpaging) in Hpaging.
  rewrite <- Hai in Haiwalk, Hpaging.
  destruct (scalar_virtual_store_translation_fault_agrees bcfg cfg translate_addr cs priv sbuf tlb
    s mem s mem va w data ai bytes txns exc context tpaging walk_trace
    Hpolicy Hplan Hsource Houtcome Hpaging Haiwalk) as (trace & Hstore & _ & Hvirtual).
  exists context, walk_trace, trace. repeat split; assumption.
Qed.
