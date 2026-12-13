(** * Direct source and Sail translations under the exact board PMA table *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv FenceEquiv
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessBoardExactPma
  ScalarAccessDirectTranslationCache ScalarAccessSourceWalk ScalarAccessSourceFaultWalk
  ScalarAccessSourceTranslation ScalarAccessSourceTranslationFault ScalarAccessSourceTranslationTotal
  ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPtePma Sv39EquivPtePmp Sv39EquivPteRead Sv39EquivProtection
  Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun.

Import Sv39EquivWalkRun.
Open Scope Z_scope.

Lemma scalar_exact_board_pte_pma_regions ram_size hid s :
  0 < ram_size <= 0x80000000 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  R_pte_pma_regions (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid) s.
Proof.
  intros Hsize Htable. unfold R_pte_pma_regions. rewrite Htable.
  exact (proj2 (proj2 (scalar_exact_board_pma_tables_agree ram_size Hsize))).
Qed.

Lemma scalar_exact_board_ram_pte_reads_paired ram_size hid cs va s ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  R_pte_pma_regions cfg s ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  scalar_ram_pte_reads_paired cfg cs (vb_ram_base board) (vb_ram_size board) va s ram.
Proof.
  intros board cfg Hregions Hrel Hlegal Hhtif level table pte pa Hpmp Hpma Hram.
  inversion Hram as [addr width kind before Hrange| | |]; subst.
  assert (Hlo : 0x80000000 <= bv_unsigned pa).
  { unfold range_contains in Hrange. apply bool_decide_eq_true_1 in Hrange.
    exact (proj1 Hrange). }
  assert (Hprofile : sv39_pte_pmp_profile (csr_pmp cs) s pa).
  { apply sv39_pte_pmp_profile_from_csr; [exact Hrel|]. intros i _. exact (Hlegal i). }
  assert (Hplacement : sv39_pte_ram_placement (vb_ram_base board) (vb_ram_size board) s pa).
  { constructor; try assumption.
    - change (34340864 < bv_unsigned pa + 8). lia.
    - change (201326624 < bv_unsigned pa + 8). lia. }
  pose proof (sv39_paired_pte_read_protected cfg cs (vb_ram_base board) (vb_ram_size board)
    va s ram level table Hregions Hprofile Hplacement Hpmp Hpma) as Hread.
  rewrite pte_read_payload_eq_le in Hread. exact Hread.
Qed.

Lemma scalar_exact_board_pte_denials_paired ram_size hid cs va s ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  R_pte_pma_regions cfg s ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pte_denials_paired cfg cs (vb_ram_base board) (vb_ram_size board) va s ram.
Proof.
  intros board cfg Hregions Hrel Hlegal level table pa Hdenied.
  assert (Hprofile : sv39_pte_pmp_profile (csr_pmp cs) s pa).
  { apply sv39_pte_pmp_profile_from_csr; [exact Hrel|]. intros i _. exact (Hlegal i). }
  destruct (sail_sv39_read_pte_protection_denied cfg cs (vb_ram_base board) (vb_ram_size board)
    va s ram level table Hregions Hprofile Hdenied) as (trace & Hrun & Hempty).
  exists (ST.Physaddr pa, ST.E_Load_Access_Fault tt), trace. exact (conj Hrun Hempty).
Qed.

(** Both successful and faulting source translations run through the
    generated translator against the actual board RAM policy. *)
Theorem scalar_exact_board_translation_total ram_size hid h s rom ram access va :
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
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sv39_permission_access access (pmp_sail_access access) ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) = MachineWord.N_to_word 1 0 ->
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
    Hlegal Haccess Htable Hhtif Hukte Hsse Hpbmt.
  pose proof (scalar_exact_board_pte_pma_regions ram_size hid s Hsize Htable) as Hregions.
  pose proof (scalar_exact_board_ram_pte_reads_paired ram_size hid cs va s ram
    Hregions (R_hart_pmp _ _ Hrel) Hlegal Hhtif) as Hreads.
  pose proof (scalar_paging_registers_from_hart h s eff Hrel Hpaging Hsatp) as Hprofile.
  destruct (scalar_sail_board_direct_translation_total ram_size hid cs (hart_tlb h)
    priv access va ram Hsize) as (txns & result & Hsource & Hbus & Hsuccessful).
  exists txns, result. split; [exact Hsource|]. split; [exact Hbus|].
  destruct result as [pa tlb'|exc].
  - exact (scalar_source_direct_translation_runs_sail_with_trace board cfg h s rom ram access va txns pa tlb'
      Hrel Hcache Hprofile Haccess (fun _ => Hukte) Hsse Hpbmt Hreads Hsource Hbus).
  - pose proof (scalar_exact_board_pte_denials_paired ram_size hid cs va s ram
      Hregions (R_hart_pmp _ _ Hrel) Hlegal) as Hdenials.
    exact (scalar_source_direct_translation_fault_runs_sail board cfg h s rom ram access va txns exc
      Hrel Hcache Hprofile Haccess (fun _ => Hukte) Hsse Hpbmt Hreads Hdenials Hsource Hsuccessful Hbus).
Qed.
