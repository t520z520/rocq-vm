(** * Constructing Sail and source translations at a related board state *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism HartStateEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus FenceEquiv
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessBoardSourceFaultDenial ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardSourceWalk ScalarAccessSourceTranslation ScalarAccessSourceTranslationTotal
  ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun.

Import Sv39EquivWalkRun.
Open Scope Z_scope.

Theorem scalar_sail_board_translation_total ram_size hid h s rom ram access va :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv access in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  let instruction := Sail.translateAddr (ST.Virtaddr va) (pmp_sail_access access) (pmp_sail_priv eff) in
  let handle := sail_scalar_physical_effects board in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sv39_permission_access access (pmp_sail_access access) ->
  scalar_pte_pma_denial_reflects_to_sail cfg ->
  exists txns result,
    translate_addr_direct cfg cs (hart_tlb h) priv access va txns result /\
    bus_txns_step (ram_bus_step base size) txns ram ram /\
    match result with
    | TransOk pa tlb' =>
        exists s' trace,
          sail_run handle instruction (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt))
            (s', mem) trace /\
          ptw_read_txns base size trace = txns /\
          R_hart (set_tlb h tlb') s' /\
          R_scalar_direct_translation_cache tlb' s' /\
          (forall r, r <> sail_tlb_reg -> ST.register_lookup r s' = ST.register_lookup r s)
    | TransFault exc =>
        exists trace context fault,
          sail_run handle instruction (s, mem) (Values.Err (context, tt)) (s, mem) trace /\
          ptw_read_txns base size trace = txns /\
          Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
            Z_to_bv 6 (exception_code exc) /\
          ST.ExceptionContext_excinfo context = va /\
          ST.ExceptionContext_excinfo_is_gva context = false /\
          sv39_walk_exception access fault = exc /\
          (exists exception, context = Sail.make_exception_context exception va false None)
    end.
Proof.
  intros board cfg cs priv eff base size mem instruction handle Hsize Hrel Hcache Hpaging Hsatp
    Hcontrols Hlegal Haccess Hreflect.
  destruct (scalar_sail_board_direct_translation_total ram_size hid cs (hart_tlb h)
    priv access va ram Hsize) as (txns & result & Hsource & Hbus & _).
  exists txns, result. split; [exact Hsource|]. split; [exact Hbus|].
  destruct result as [pa tlb'|exc].
  - destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
    exact (scalar_source_direct_translation_runs_sail_with_trace board cfg h s rom ram access va txns pa tlb'
      Hrel Hcache (scalar_paging_registers_from_hart h s eff Hrel Hpaging Hsatp)
      Haccess (fun _ => Hukte) Hsse Hpbmt
      (scalar_sail_board_ram_pte_reads_paired ram_size hid cs va s ram Hsize
        (R_hart_pmp _ _ Hrel) Hlegal Hpma Hhtif) Hsource Hbus).
  - exact (scalar_sail_board_source_translation_fault ram_size hid h s rom ram access va txns exc
      Hsize Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Haccess Hreflect Hsource Hbus).
Qed.

(** At the full board aperture, every generated translation run has the
    corresponding source outcome, bus trace and final translation cache. *)
Theorem scalar_sail_board_translation_reflects hid h s rom ram access va out final trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board hid in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv access in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_board_sv39_controls s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sv39_permission_access access (pmp_sail_access access) ->
  sail_run (sail_scalar_physical_effects board)
    (Sail.translateAddr (ST.Virtaddr va) (pmp_sail_access access) (pmp_sail_priv eff))
    (s, mem) out final trace ->
  exists txns result,
    translate_addr_direct cfg cs (hart_tlb h) priv access va txns result /\
    bus_txns_step (ram_bus_step base size) txns ram ram /\
    ptw_read_txns base size trace = txns /\
    match result with
    | TransOk pa tlb' =>
        out = Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt) /\
        snd final = mem /\
        R_hart (set_tlb h tlb') (fst final) /\
        R_scalar_direct_translation_cache tlb' (fst final) /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r (fst final) = ST.register_lookup r s)
    | TransFault exc =>
        exists context fault,
          out = Values.Err (context, tt) /\
          final = (s, mem) /\
          Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
            Z_to_bv 6 (exception_code exc) /\
          ST.ExceptionContext_excinfo context = va /\
          ST.ExceptionContext_excinfo_is_gva context = false /\
          sv39_walk_exception access fault = exc /\
          (exists exception, context = Sail.make_exception_context exception va false None)
    end.
Proof.
  intros board cfg cs priv eff base size mem Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Haccess Hrun.
  destruct (scalar_sail_board_translation_total 0x80000000 hid h s rom ram access va
    ltac:(lia) Hrel Hcache Hpaging Hsatp Hcontrols Hlegal Haccess
    (scalar_full_sail_board_pte_pma_denial_reflects hid))
    as (txns & result & Hsource & Hbus & Hpaired).
  exists txns, result. split; [exact Hsource|]. split; [exact Hbus|].
  destruct result as [pa tlb'|exc].
  - destruct Hpaired as (s' & trace' & Hcanonical & Htrace & Hrelated & Hcache' & Hframe).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hcanonical) as (-> & -> & ->).
    exact (conj Htrace (conj eq_refl (conj eq_refl (conj Hrelated (conj Hcache' Hframe))))).
  - destruct Hpaired as (trace' & context & fault & Hcanonical & Htrace & Hcause & Hva & Hvirt & Hfault & Hshape).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hcanonical) as (-> & -> & ->).
    split; [exact Htrace|]. exists context, fault. repeat split; assumption.
Qed.
