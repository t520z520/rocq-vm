(** * Preserving the exact direct Sv39 cache across translation *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap sets bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv
  ScalarAccessSv39Success ScalarAccessDirectTlbFill Sv39EquivWalkBody Sv39EquivPtw FenceEquiv Sv39EquivTlbInvariant Sv39EquivTlbQuery Sv39EquivTranslateFault Sv39EquivPteBusTrace Sv39EquivWalkRun Sv39Equiv DirectSlotsCompatibility
  SailPhysicalBus SailScalarPhysicalBus DirectTlbInvariant ScalarAccessDirectTlbLookup
  ScalarAccessSv39DirectMiss ScalarAccessSv39DirectHit Sv39EquivTlbHit Sv39EquivTlbFill Sv39EquivPteRead.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.
From RocqVMProofs.SailEquiv Require Import Sv39EquivAtomicPermission Sv39EquivAtomicTranslateHit
  ScalarAccessDirectTranslationCache ScalarAccessSv39Success MachineRegisterEquiv
  SailScalarPhysicalBusEmbed.

Import ListNotations Sv39Equiv Sv39EquivWalkRun.
Open Scope Z_scope.

Theorem scalar_sv39_cached_atomic_from_direct_translation_cache bcfg cfg h s rom ram
    vm_access va access priv e :
  let cs := hart_csr h in
  let tlb := hart_tlb h in
  let vm_priv := hart_priv h in
  let eff := effective_priv cs vm_priv vm_access in
  let asid := satp_asid (csr_satp cs) in
  let pa := pte_compose_paddr (tlb_level e) (tlb_pte e) va in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  sv39_permission_priv eff priv ->
  sv39_atomic_permission_access vm_access access ->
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
  pte_check_perm cs eff vm_access (tlb_pte e) = true ->
  translate_addr_direct cfg cs tlb vm_priv vm_access va [] (TransOk pa tlb) /\
  translate_addr cfg cs tlb vm_priv vm_access va [] (TransOk pa tlb) /\
  exists tr,
    sail_run (sail_scalar_physical_effects bcfg)
      (Sail.translateAddr (ST.Virtaddr va) access priv) (s, mem)
      (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s, mem) tr /\
    ptw_read_txns base size tr = [] /\ R_scalar_direct_translation_cache tlb s.
Proof.
  intros cs tlb vm_priv eff asid pa base size mem Hrel Hcache Hactive Hcanon Hpriv Haccess
    Hmisa Hsxl Huser Hsse Hpbmt Hdirect Hperm.
  destruct (scalar_direct_cache_hit_facts tlb s asid va e Hcache Hdirect)
    as (Hin & Hmatch & Hshape & Hleaf & sent & Hentry & Hslot).
  destruct (sv39_translate_atomic_cached_success_agrees cfg cs tlb vm_priv vm_access
    base size va s ram access priv e sent Hactive Hcanon Hpriv Haccess
    (R_hart_satp h s Hrel) (R_mc_mstatus _ _ (R_hart_machine_csrs h s Hrel))
    Hmisa Hsxl Huser Hsse Hpbmt Hin Hentry Hslot Hmatch Hshape Hleaf Hperm)
    as (Hsource & tr & Hrun & Htrace).
  split.
  { eapply TransDirect_TlbHitOk; eassumption. }
  split; [exact Hsource |].
  exists tr. split.
  - exact (pte_read_run_embeds_into_scalar_board bcfg rom _ _ (s, ram) _ (s, ram) _ Hrun).
  - exact (conj Htrace Hcache).
Qed.
