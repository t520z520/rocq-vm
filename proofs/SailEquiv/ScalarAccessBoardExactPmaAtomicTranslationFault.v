(** * All source address-translation faults for actual atomic accesses *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessAtomicNoncanonicalFault
  ScalarAccessAtomicCachedTranslationFault ScalarAccessBoardExactPmaAtomicWalkTranslationFault
  Sv39EquivCanonical Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun Sv39EquivAtomicPermission.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

(** The source translation determines the exception and walk. In all three
    failing cases the generated translation preserves its input state. *)
Theorem scalar_exact_board_atomic_translation_fault ram_size h s rom ram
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
    Haccess Hsource Hbus.
  assert (Hactive : translation_active cs eff = true) by (inversion Hsource; assumption).
  assert (Hnotmachine : eff <> PrivM)
    by (intro Hmachine; unfold translation_active in Hactive; now rewrite Hmachine in Hactive).
  assert (Hpriv : sv39_permission_priv eff (pmp_sail_priv eff))
    by (destruct eff; [constructor | constructor | contradiction]).
  destruct (scalar_paging_registers_from_hart h s eff Hrel Hpaging Hsatp Hnotmachine)
    as (Hsatp_reg & Hmisa & Hsxl & _).
  assert (Hkind : scalar_address_exception (page_fault_exc vm_access)
    (scalar_atomic_cached_page_fault_type vm_access)) by (destruct vm_access; constructor).
  pose proof Hcontrols as Hfields.
  destruct Hfields as [_ _ Hukte Hsse Hpbmte].
  inversion Hsource as [| effective _ Hnoncanon | |
    entry effective _ Hcanonical Hhit Hdeny | |
    walk fault effective _ Hcanonical Hmiss Hptw]; subst.
  - destruct (sail_sv39_mode_from_registers base size s ram cs eff (pmp_sail_priv eff)
      Hpriv Hactive Hsatp_reg Hmisa Hsxl) as (tmode & Hmode & Hmode_trace).
    destruct (sail_sv39_svukte_unqualified base size s ram eff (pmp_sail_priv eff)
      access Hpriv (fun _ => Hukte)) as (tukte & Hukte_run & Hukte_trace).
    destruct (sv39_translate_atomic_noncanonical_agrees cfg cs tlb vm_priv vm_access
      base size va access (pmp_sail_priv eff) s ram tmode tukte Hnoncanon Hactive Hpriv Haccess
      Hmode Hukte_run) as (_ & observed & Hrun & _ & _ & _ & Hbuild).
    assert (Hextend : @Sail.zero_extend' 64 64 va = va).
    { change (bv_zero_extend 64 va = va). apply bv_zero_extend_idemp. }
    assert (Hcontext : observed =
      scalar_address_exception_context (scalar_atomic_cached_page_fault_type vm_access) va).
    { destruct Haccess; try destruct aq; try destruct rl;
      lazymatch goal with
      | |- _ = scalar_address_exception_context ?kind _ =>
          change (ST.returnM (scalar_address_exception_context kind
            (@Sail.zero_extend' 64 64 va)) = ST.returnM observed) in Hbuild
      end;
      rewrite Hextend in Hbuild; now inversion Hbuild. }
    subst observed.
    exists (scalar_atomic_cached_page_fault_type vm_access), (tmode ++ tukte ++ tmode).
    split; [exact Hkind|]. split.
    + exact (pte_read_run_embeds_into_scalar_board board rom _ _ _ _ _ _ Hrun).
    + now rewrite !ptw_read_txns_app, Hmode_trace, Hukte_trace.
  - destruct (scalar_sv39_cached_atomic_fault_from_direct_translation_cache board cfg h s rom ram
      vm_access va access (pmp_sail_priv eff) entry
      Hrel Hcache Hactive Hcanonical Hpriv Haccess Hmisa Hsxl
      (fun _ => Hukte) Hsse Hpbmte Hhit Hdeny) as (_ & trace & Hrun & Htrace).
    exists (scalar_atomic_cached_page_fault_type vm_access), trace.
    exact (conj Hkind (conj Hrun Htrace)).
  - exact (scalar_exact_board_atomic_walk_translation_fault ram_size h s rom ram
      vm_access va access txns _ Hsize Hrel Hcache Hcontrols Hpaging Hsatp Hlegal Haccess
      Hcanonical Hmiss Hsource Hbus).
Qed.
