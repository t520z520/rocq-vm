(** * Exact-table Sv39 controls and reflection of actual Sail translations *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro
  HartStateEquiv PmpEquiv FenceEquiv SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslation ScalarAccessBoardBoundary
  ScalarAccessBoardInitialBare ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessBoardTraceRegisterFrame ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan Sv39EquivWalkBody Sv39EquivWalkRun.

Import ListNotations Sv39EquivWalkRun.
Open Scope Z_scope.

Record scalar_exact_board_sv39_controls (ram_size : Z) (s : ST.regstate) : Prop := {
  scalar_exact_board_sv39_pma :
    ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size;
  scalar_exact_board_sv39_htif :
    ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None;
  scalar_exact_board_sv39_ukte :
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) = MachineWord.N_to_word 1 0;
  scalar_exact_board_sv39_sse :
    Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) = MachineWord.N_to_word 1 0;
  scalar_exact_board_sv39_pbmte :
    Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) = MachineWord.N_to_word 1 0
}.

Lemma scalar_install_exact_board_sv39_controls ram_size s :
  scalar_board_sv39_controls s ->
  scalar_exact_board_sv39_controls ram_size (scalar_configure_exact_board_pma ram_size s).
Proof.
  intros [_ Hhtif Hukte Hsse Hpbmt]. constructor.
  - apply scalar_configure_exact_board_pma_table.
  - rewrite scalar_configure_exact_board_pma_other by discriminate. exact Hhtif.
  - rewrite scalar_configure_exact_board_pma_other by discriminate. exact Hukte.
  - rewrite scalar_configure_exact_board_pma_other by discriminate. exact Hsse.
  - rewrite scalar_configure_exact_board_pma_other by discriminate. exact Hpbmt.
Qed.

Lemma scalar_exact_board_sv39_controls_at_reset ram_size :
  4 <= ram_size <= 0x80000000 ->
  scalar_exact_board_sv39_controls ram_size
    (scalar_configure_exact_board_pma ram_size (scalar_board_reset_sail_state ram_size)).
Proof.
  intro Hsize. apply scalar_install_exact_board_sv39_controls.
  exact (scalar_boundary_controls _ _ _
    (proj1 (scalar_board_reset_starts_at_bare_boundary ram_size ∅ ∅ 0 Hsize))).
Qed.

Definition scalar_exact_board_sv39_control_registers : list ST.register :=
  [ST.R_list_PMA_Region ST.pma_regions;
   ST.R_option_bitvector_64 ST.htif_tohost_base;
   ST.R_bitvector_64 ST.senvcfg;
   ST.R_bitvector_64 ST.menvcfg].

Lemma scalar_exact_board_sv39_controls_frame ram_size s s' :
  (forall r, In r scalar_exact_board_sv39_control_registers ->
    ST.register_lookup r s' = ST.register_lookup r s) ->
  scalar_exact_board_sv39_controls ram_size s ->
  scalar_exact_board_sv39_controls ram_size s'.
Proof.
  intros Hframe [Hpma Hhtif Hukte Hsse Hpbmt].
  constructor; rewrite Hframe by (unfold scalar_exact_board_sv39_control_registers; simpl; tauto);
    assumption.
Qed.

Lemma scalar_exact_board_sv39_controls_after_translation ram_size s s' :
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r s' = ST.register_lookup r s) ->
  scalar_exact_board_sv39_controls ram_size s ->
  scalar_exact_board_sv39_controls ram_size s'.
Proof.
  intros Hlookup Hcontrols. eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
  intros r Hr. apply Hlookup.
  unfold scalar_exact_board_sv39_control_registers in Hr. simpl in Hr.
  destruct Hr as [<-|[<-|[<-|[<-|[]]]]]; discriminate.
Qed.

Theorem scalar_exact_board_sv39_controls_after_framed_macro ram_size step_no exit_wait tick
    s mem waiting s' mem' trace :
  scalar_exact_board_sv39_controls ram_size s ->
  sail_macro_step (sail_scalar_physical_effects (sail_rva20s64_board_config ram_size))
    step_no exit_wait tick s mem waiting s' mem' trace ->
  (forall r, In r scalar_exact_board_sv39_control_registers ->
    Forall (sail_event_preserves_register r) trace) ->
  scalar_exact_board_sv39_controls ram_size s'.
Proof.
  unfold sail_macro_step. intros Hcontrols Hrun Htrace.
  eapply scalar_exact_board_sv39_controls_frame; [|exact Hcontrols].
  intros r Hreg. exact (sail_scalar_trace_preserves_register (sail_rva20s64_board_config ram_size)
    r _ _ _ _ _ _ Hrun (Htrace r Hreg)).
Qed.

(** Reflect every actual generated translation, including its endpoint and
    the complete RAM PTE prefix, into the deterministic source policy. *)
Theorem scalar_exact_board_translation_reflects ram_size hid h s rom ram access va out final trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv access in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_exact_board_sv39_controls ram_size s ->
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
  intros board cfg cs priv eff base size mem Hsize Hrel Hcache Hpaging Hsatp
    [Hpma Hhtif Hukte Hsse Hpbmt] Hlegal Haccess Hrun.
  destruct (scalar_exact_board_translation_total ram_size hid h s rom ram access va
    Hsize Hrel Hcache Hpaging Hsatp Hlegal Haccess Hpma Hhtif Hukte Hsse Hpbmt)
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
