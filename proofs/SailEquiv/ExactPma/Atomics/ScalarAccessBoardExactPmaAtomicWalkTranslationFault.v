(** * Pairing a faulting atomic direct source walk with exact Sail translation *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache ScalarAccessOrdinaryTrapHandler ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessAtomicFaultWalkPartition
  ScalarAccessAtomicStructuralWalkFault ScalarAccessAtomicLeafWalkFault ScalarAccessAtomicAdWalkFault
  ScalarAccessAtomicCachedTranslationFault Sv39EquivAdFault Sv39EquivVmHitFault Sv39EquivPmpScan
  Sv39EquivWalkBody Sv39EquivWalkRun Sv39EquivAtomicPermission.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

(** The source miss uses the same successful PTE reads in Sail, and its
    architectural fault determines the generated context. The source walk
    proof and exact board controls supply its structural or leaf witness. *)
Theorem scalar_exact_board_atomic_walk_translation_fault ram_size h s rom ram
    vm_access va access txns exc :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let cs := hart_csr h in
  let tlb := hart_tlb h in
  let vm_priv := hart_priv h in
  let eff := effective_priv cs vm_priv vm_access in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  scalar_exact_board_sv39_controls ram_size s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sv39_atomic_permission_access vm_access access ->
  sv39_va_canonical va = true ->
  tlb_direct_lookup tlb (satp_asid (csr_satp cs)) va = None ->
  translate_addr_direct cfg cs tlb vm_priv vm_access va txns (TransFault exc) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  exists exception trace,
    scalar_address_exception exc exception /\
    sail_run (sail_scalar_physical_effects board)
      (Sail.translateAddr (ST.Virtaddr va) access (pmp_sail_priv eff))
      (s, mem) (Values.Err (scalar_address_exception_context exception va, tt)) (s, mem) trace /\
    ptw_read_txns base size trace = txns.
Proof.
  intros board cfg cs tlb vm_priv eff base size mem Hsize Hrel Hcache Hcontrols Hpaging Hsatp Hlegal
    Haccess Hcanon Hmiss Hsource Hbus.
  assert (Hsource_walk : translation_active cs eff = true /\
    sv39_ptw cfg cs eff vm_access va 2 (satp_ppn (csr_satp cs)) txns None (Some exc)).
  { inversion Hsource as [| effective Hactive Hnoncanon | |
      entry effective Hactive Hcanonical Hhit Hdeny | |
      walk fault effective Hactive Hcanonical Hlookup Hptw]; subst; try congruence; auto. }
  destruct Hsource_walk as [Hactive Hptw].
  pose proof (scalar_sail_board_fault_translation_trace_success ram_size 0 cs tlb vm_priv vm_access
    va txns exc ram Hsize Hsource Hbus) as Hsuccess.
  destruct (scalar_exact_board_classify_atomic_walk_fault ram_size 0 h s ram vm_access va txns exc
    Hsize Hrel Hcontrols Hlegal Hptw Hsuccess Hbus)
    as [(fault & Hwalk & Hexc)|(Hexc & leaf & Hwalk & Hdeny)].
  all: destruct Hcontrols as [_ _ Hukte Hsse Hpbmt].
  all: assert (Hnotmachine : eff <> PrivM)
    by (intro Hmachine; unfold translation_active in Hactive; now rewrite Hmachine in Hactive).
  all: assert (Hpriv : sv39_permission_priv eff (pmp_sail_priv eff))
    by (destruct eff; [constructor | constructor | contradiction]).
  all: destruct (scalar_paging_registers_from_hart h s eff Hrel Hpaging Hsatp Hnotmachine)
    as (_ & Hmisa & Hsxl & _).
  - destruct (scalar_sv39_atomic_structural_fault_from_direct_translation_cache board cfg h s rom ram
      vm_access va access (pmp_sail_priv eff) txns fault Hrel Hcache Hactive Hcanon Hpriv Haccess
      Hmisa Hsxl (fun _ => Hukte) Hsse Hpbmt Hmiss Hwalk)
      as (_ & Hkind & trace & Hrun & Htrace).
    exists (scalar_atomic_structural_walk_exception_type vm_access fault), trace.
    rewrite <- Hexc. exact (conj Hkind (conj Hrun Htrace)).
  - assert (Hleaf_fault :
      translate_addr_direct cfg cs tlb vm_priv vm_access va txns (TransFault (page_fault_exc vm_access)) /\
      scalar_address_exception (page_fault_exc vm_access) (scalar_atomic_cached_page_fault_type vm_access) /\
      exists trace, sail_run (sail_scalar_physical_effects board)
        (Sail.translateAddr (ST.Virtaddr va) access (pmp_sail_priv eff))
        (s, mem) (Values.Err (scalar_address_exception_context
          (scalar_atomic_cached_page_fault_type vm_access) va, tt)) (s, mem) trace /\
      ptw_read_txns base size trace = txns).
    { destruct (pte_check_perm cs eff vm_access (sv39_pte_with_ad leaf)) eqn:Hallow.
      - change (pte_check_perm cs eff vm_access leaf = false) in Hdeny.
        rewrite (sv39_pte_check_perm_factors_ad cs eff vm_access leaf), Hallow in Hdeny.
        cbn in Hdeny.
        exact (scalar_sv39_atomic_ad_fault_from_direct_translation_cache board cfg h s rom ram
          vm_access va access (pmp_sail_priv eff) txns leaf Hrel Hcache Hactive Hcanon Hpriv Haccess
          Hmisa Hsxl (fun _ => Hukte) Hsse Hpbmt Hmiss Hwalk Hallow Hdeny).
      - exact (scalar_sv39_atomic_permission_fault_from_direct_translation_cache board cfg h s rom ram
          vm_access va access (pmp_sail_priv eff) txns leaf Hrel Hcache Hactive Hcanon Hpriv Haccess
          Hmisa Hsxl (fun _ => Hukte) Hsse Hpbmt Hmiss Hwalk Hallow). }
    destruct Hleaf_fault as (_ & Hkind & trace & Hrun & Htrace).
    exists (scalar_atomic_cached_page_fault_type vm_access), trace.
    rewrite Hexc. exact (conj Hkind (conj Hrun Htrace)).
Qed.
