(** * Generated Sv39 noncanonical translation faults for atomic accesses *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessDirectTranslationCache Sv39EquivWalkBody Sv39EquivWalkRun
  Sv39TranslateWrapper Sv39EquivAtomicPermission Sv39EquivCanonical Sv39EquivPteRead.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.
Existing Instance ST.Decidable_eq_Privilege.

Local Lemma scalar_sail_translate_unshadowed_s_stage_fault base size va s ram vm_priv priv
    access t_mode t_ukte t_stage fault context :
  sv39_permission_priv vm_priv priv ->
  Sail.is_shadow_stack_access access = ST.returnM false ->
  sail_run (registers_and_pte_reads base size) (Sail.satp_mode priv)
    (s, ram) ST.Sv39 (s, ram) t_mode ->
  sail_run (registers_and_pte_reads base size) (Sail.is_svukte_qualified access priv ST.Sv39)
    (s, ram) false (s, ram) t_ukte ->
  sail_run (registers_and_pte_reads base size) (Sail.translate_vs_stage va access priv)
    (s, ram) (Values.Err (fault, tt)) (s, ram) t_stage ->
  Sail.build_exception_context va (Sail.zeros' 64) access fault ST.S_Stage = ST.returnM context ->
  sail_run (registers_and_pte_reads base size) (Sail.translateAddr va access priv)
    (s, ram) (Values.Err (context, tt)) (s, ram) (t_mode ++ t_ukte ++ t_stage ++ []).
Proof.
  intros Hpriv Hnotshadow Hmode Hukte Hstage Hcontext.
  unfold Sail.translateAddr. cbn beta zeta.
  rewrite (Sv39TranslateWrapper.s_stage_translate_not_virtual _ _ Hpriv).
  cbn iota.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hmode |].
  cbn beta. rewrite Hnotshadow, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. rewrite mr_seq_return.
  unfold ST.Defs.and_boolM at 1.
  eapply run_lift_then_catch2; [intros; reflexivity | exact Hukte |].
  cbn beta iota zeta. rewrite mr_bind_returnm. cbn beta iota zeta.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hstage |].
  cbn beta iota zeta. rewrite Hcontext, mr_lift_return, mr_bind_return. constructor.
Qed.

Theorem sv39_translate_atomic_noncanonical_agrees cfg cs tlb vm_priv vm_access
    base size (va : vaddr) access priv s ram t_mode t_ukte :
  sv39_va_canonical va = false ->
  translation_active cs (effective_priv cs vm_priv vm_access) = true ->
  sv39_permission_priv (effective_priv cs vm_priv vm_access) priv ->
  sv39_atomic_permission_access vm_access access ->
  sail_run (registers_and_pte_reads base size) (Sail.satp_mode priv)
    (s, ram) ST.Sv39 (s, ram) t_mode ->
  sail_run (registers_and_pte_reads base size)
    (Sail.is_svukte_qualified access priv ST.Sv39) (s, ram) false (s, ram) t_ukte ->
  translate_addr cfg cs tlb vm_priv vm_access va [] (TransFault (page_fault_exc vm_access)) /\
  exists context,
    sail_run (registers_and_pte_reads base size)
      (Sail.translateAddr (ST.Virtaddr va) access priv)
      (s, ram) (Values.Err (context, tt)) (s, ram) (t_mode ++ t_ukte ++ t_mode) /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code (page_fault_exc vm_access)) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false /\
    Sail.build_exception_context (ST.Virtaddr va) (Sail.zeros' 64) access
      (ST.PTW_Invalid_Addr tt) ST.S_Stage = ST.returnM context.
Proof.
  intros Hcanonical Hactive Hpriv Haccess Hmode Hukte.
  split; [now apply Trans_NonCanonical |].
  assert (Hcontext : exists context,
    Sail.build_exception_context (ST.Virtaddr va) (Sail.zeros' 64) access
      (ST.PTW_Invalid_Addr tt) ST.S_Stage = ST.returnM context /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code (page_fault_exc vm_access)) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false).
  { destruct Haccess; eexists; repeat split; try reflexivity;
      change (bv_zero_extend 64 va = va); apply bv_zero_extend_idemp. }
  destruct Hcontext as (context & Hbuild & Hcause & Hva & Hgva).
  exists context. split; [|exact (conj Hcause (conj Hva (conj Hgva Hbuild)))].
  replace (t_mode ++ t_ukte ++ t_mode)
    with (t_mode ++ t_ukte ++ (t_mode ++ []) ++ []) by now rewrite !app_nil_r.
  assert (Hnotshadow : Sail.is_shadow_stack_access access = ST.returnM false)
    by (destruct Haccess; reflexivity).
  eapply scalar_sail_translate_unshadowed_s_stage_fault;
    [exact Hpriv | exact Hnotshadow | exact Hmode | exact Hukte | |].
  - eapply sail_translate_vs_stage_sv39_from_stage; [exact Hpriv | exact Hmode |].
    change (Sail.bits_of_virtaddr (ST.Virtaddr va)) with va.
    now apply sail_translate_stage_sv39_noncanonical.
  - exact Hbuild.
Qed.

Theorem scalar_direct_atomic_noncanonical_translation_fault_agrees bcfg cfg cs tlb vm_priv vm_access
    (va : vaddr) s rom ram access priv :
  let eff := effective_priv cs vm_priv vm_access in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  translation_active cs eff = true ->
  sv39_va_canonical va = false ->
  sv39_permission_priv eff priv ->
  sv39_atomic_permission_access vm_access access ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) s))
    (MachineWord.N_to_word 1 1) = true ->
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 ->
  (priv = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  translate_addr_direct cfg cs tlb vm_priv vm_access va [] (TransFault (page_fault_exc vm_access)) /\
  translate_addr cfg cs tlb vm_priv vm_access va [] (TransFault (page_fault_exc vm_access)) /\
  exists tr context,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, mem)
      (Values.Err (context, tt)) (s, mem) tr /\
    ptw_read_txns base size tr = [] /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code (page_fault_exc vm_access)) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false /\
    (exists fault,
      Sail.build_exception_context (ST.Virtaddr va) (Sail.zeros' 64) access fault ST.S_Stage =
        ST.returnM context).
Proof.
  intros eff base size mem Hactive Hcanon Hpriv Haccess Hsatp Hmisa Hsxl Huser.
  destruct (sail_sv39_mode_from_registers base size s ram cs eff priv Hpriv Hactive Hsatp Hmisa Hsxl)
    as (t_mode & Hmode & Hmode_trace).
  destruct (sail_sv39_svukte_unqualified base size s ram eff priv access Hpriv Huser)
    as (t_ukte & Hukte & Hukte_trace).
  destruct (sv39_translate_atomic_noncanonical_agrees cfg cs tlb vm_priv vm_access
    base size va access priv s ram t_mode t_ukte Hcanon Hactive Hpriv Haccess Hmode Hukte)
    as (Hsource & context & Hrun & Hcode & Hva & Hgva & Hbuild).
  split; [now apply TransDirect_NonCanonical|]. split; [exact Hsource|].
  exists (t_mode ++ t_ukte ++ t_mode), context. split.
  - exact (pte_read_run_embeds_into_scalar_board bcfg rom _ _ _ _ _ _ Hrun).
  - split.
    + now rewrite !ptw_read_txns_app, Hmode_trace, Hukte_trace.
    + exact (conj Hcode (conj Hva (conj Hgva (ex_intro _ (ST.PTW_Invalid_Addr tt) Hbuild)))).
Qed.

Definition scalar_atomic_source_access (ins : Instr) aw rs1 access lrsc : Prop :=
  match ins with
  | I_LR width _ _ _ address =>
      width = aw /\ address = rs1 /\ access = AccLoad /\ lrsc = true
  | I_SC width _ _ _ address _ =>
      width = aw /\ address = rs1 /\ access = AccStore /\ lrsc = true
  | I_AMO width _ _ _ _ address _ =>
      width = aw /\ address = rs1 /\ access = AccAMO /\ lrsc = false
  | _ => False
  end.

Theorem scalar_source_atomic_noncanonical_fault `{FloatOps}
    cfg irqs mtime h ins aw rs1 access lrsc fetch_bus len raw tlb ic :
  let va := read_xreg h rs1 in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let exc := page_fault_exc access in
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  fetch_instr_direct cfg h fetch_bus (FetchOk len raw (Some ins) tlb ic) ->
  hart_sbuf h = [] ->
  scalar_atomic_source_access ins aw rs1 access lrsc ->
  is_aligned va (atomic_width_to_access aw) = true ->
  translation_active cs (effective_priv cs priv access) = true ->
  sv39_va_canonical va = false ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h
    (HTrap false (exception_code exc) va, HBus fetch_bus)
    (apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code exc) va).
Proof.
  intros va cs priv exc Hwait Hnone Hfetch Hbuffer Hshape Halign Hactive Hcanon.
  replace fetch_bus with (fetch_bus ++ []) by apply app_nil_r.
  refine (@StepUsing_AtomicTransOrProtFault H translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h fetch_bus [] len raw tlb ic
    ins aw rs1 access lrsc exc tlb Hwait Hnone Hfetch Hbuffer _ Halign _).
  - destruct ins; cbn [scalar_atomic_source_access] in Hshape; try contradiction;
      destruct Hshape as [<- [<- [<- <-]]].
    + left. now repeat eexists.
    + right. left. now repeat eexists.
    + right. right. now repeat eexists.
  - left. split; [now apply TransDirect_NonCanonical | reflexivity].
Qed.
