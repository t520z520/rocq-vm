(** * Direct Sv39 cache denial and noncanonical faults on the scalar board *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessDirectTranslationCache Sv39EquivWalkBody Sv39EquivWalkRun
  Sv39EquivTlbHitFault Sv39EquivCanonical Sv39EquivPteRead.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Theorem scalar_direct_cached_translation_fault_agrees bcfg cfg cs tlb vm_priv vm_access
    va s rom ram access priv e :
  let eff := effective_priv cs vm_priv vm_access in
  let asid := satp_asid (csr_satp cs) in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  R_scalar_direct_translation_cache tlb s ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  sv39_permission_access vm_access access ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s = csr_mstatus cs ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) s))
    (MachineWord.N_to_word 1 1) = true ->
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 ->
  (priv = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  tlb_direct_lookup tlb asid va = Some e ->
  pte_check_perm cs eff vm_access (tlb_pte e) = false ->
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
  intros eff asid base size mem Hcache Hactive Hcanon Hpriv Haccess Hsatp Hstatus
    Hmisa Hsxl Huser Hsse Hpbmt Hlookup Hdeny.
  destruct (scalar_direct_cache_hit_facts tlb s asid va e Hcache Hlookup)
    as (Hin & Hmatch & Hshape & Hleaf & sent & Hentry & Hslot).
  destruct (sv39_translate_cached_fault_agrees cfg cs tlb vm_priv vm_access base size
    va s ram access priv e sent Hactive Hcanon Hpriv Haccess Hsatp Hstatus Hmisa Hsxl
    Huser Hsse Hpbmt Hin Hentry Hslot Hmatch Hshape Hleaf Hdeny)
    as (Hsource & tr & context & Hrun & Htrace & Hcause & Hva & Hgva & Hbuild).
  split; [eapply TransDirect_TlbHitFault; eassumption|]. split; [exact Hsource|].
  exists tr, context. split; [|auto].
  exact (pte_read_run_embeds_into_scalar_board bcfg rom _ _ _ _ _ _ Hrun).
Qed.

Theorem scalar_direct_noncanonical_translation_fault_agrees bcfg cfg cs tlb vm_priv vm_access
    (va : vaddr) s rom ram access priv :
  let eff := effective_priv cs vm_priv vm_access in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  translation_active cs eff = true ->
  sv39_va_canonical va = false ->
  sv39_permission_priv eff priv ->
  sv39_permission_access vm_access access ->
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
  destruct (sv39_translate_noncanonical_agrees cfg cs tlb vm_priv vm_access
    base size va access priv s ram t_mode t_ukte Hcanon Hactive Hpriv Haccess Hmode Hukte)
    as (Hsource & context & Hrun & Hcode & Hva & Hgva & Hbuild).
  split; [now apply TransDirect_NonCanonical|]. split; [exact Hsource|].
  exists (t_mode ++ t_ukte ++ t_mode), context. split.
  - exact (pte_read_run_embeds_into_scalar_board bcfg rom _ _ _ _ _ _ Hrun).
  - split.
    + now rewrite !ptw_read_txns_app, Hmode_trace, Hukte_trace.
    + exact (conj Hcode (conj Hva (conj Hgva (ex_intro _ (ST.PTW_Invalid_Addr tt) Hbuild)))).
Qed.
