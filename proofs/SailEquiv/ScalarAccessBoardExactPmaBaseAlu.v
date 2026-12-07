(** * Exact-PMA BaseALU retirement from the matched sampled fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv ClockBridge
  DecodedBaseALU RvcBaseHalfwordFamilies ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardTranslationProfile
  FenceEquiv ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslationReflect
  ICacheBoundary ScalarAccessBoardControls
  IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessUpdateMip ScalarAccessSourceBoardMacro ScalarAccessBoardIntWrite
  ScalarAccessSourceRamTrace ScalarAccessMacroObservation SeqMacroOutcome
  BoundaryOutcomeAgreement ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchCoherence
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan
  SailRunDeterminism ScalarAccessBoardExactPmaIntWrite SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_base_alu_from_matched_fetch_with_controls `{FloatOps}
    ram_size sys h s step_no (c : BaseALU) (rd : reg_id) raw tlb' ic txns :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let value := base_alu_value c h in
  let h_final := set_sbuf (retire_base_alu h c rd tlb' ic 4) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  raw = encode_base_alu c rd ->
  (R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_exact_board_sv39_controls ram_size sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched tr,
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
        (sampled, mem) (ST.F_Base raw) (fetched, mem) tr /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg ->
        ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary ram_size sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime ram mem bus value h_final sys_final sampled
    Hboundary Hwait Hnone Hraw Hfetch Htrace.
  destruct (encode_base_alu_decode c rd) as [Hvm Hsail].
  rewrite <- Hraw in Hvm, Hsail.
  assert (Hdecode : forall fetched,
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched (sail_base_alu c rd) fetched trace).
  { intros fetched _. rewrite Hsail. exists []. constructor. }
  assert (Hsource_step :
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb' ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h
      (HRetired, HBus txns) (retire_base_alu h c rd tlb' ic 4)).
  { intro Hsource. eapply StepUsing_IntALU; [exact Hwait|exact Hnone|exact Hsource|].
    destruct c; cbn [vm_base_alu base_alu_value].
    - left. do 3 eexists. now split.
    - right; left. do 3 eexists. now split.
    - right; right; right; left. do 3 eexists. now split.
    - left. do 3 eexists. now split.
    - right; right; left. do 3 eexists. now split.
    - right; right; left. do 3 eexists. now split. }
  exact (scalar_exact_board_int_write_from_fetch_with_controls ram_size sys h s step_no 4 raw
    (vm_base_alu c rd) (sail_base_alu c rd) (ST.F_Base raw) rd value tlb' ic txns
    Hboundary Hwait Hnone Hfetch
    (fun sampled fetched result td tf te _ Hmisa Hlanding Hdispatch Hgenerated Hexec =>
      scalar_sail_base_write_active board mem s sampled fetched result step_no raw
        (sail_base_alu c rd) td tf te Hdecode Hmisa Hlanding Hdispatch Hgenerated Hexec)
    (fun body Hregs => execute_base_alu_body reject_effects c h body rd (R_hart_xregs _ _ Hregs))
    Hsource_step Htrace).
Qed.

Theorem scalar_exact_board_base_alu_from_matched_fetch `{FloatOps}
    ram_size sys h s step_no (c : BaseALU) (rd : reg_id) raw tlb' ic txns :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let value := base_alu_value c h in
  let h_final := set_sbuf (retire_base_alu h c rd tlb' ic 4) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  R_scalar_exact_board_boundary ram_size sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  raw = encode_base_alu c rd ->
  (R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_exact_board_sv39_controls ram_size sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (vm_base_alu c rd)) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched tr,
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
        (sampled, mem) (ST.F_Base raw) (fetched, mem) tr /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg ->
        ST.register_lookup r fetched = ST.register_lookup r sampled)) ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary ram_size sys_final h_final final.
Proof.
  cbv zeta.
  intros Hboundary Hwait Hnone Hraw Hfetch Htrace.
  destruct (scalar_exact_board_base_alu_from_matched_fetch_with_controls
    ram_size sys h s step_no c rd raw tlb' ic txns Hboundary Hwait Hnone Hraw Hfetch Htrace)
    as (final & trace & Hsource & Hmacro & Houtcome & Hclocked & Hexact & _).
  exists final, trace. exact (conj Hsource (conj Hmacro (conj Houtcome (conj Hclocked Hexact)))).
Qed.

(** A generated fetch run alone can supply the callback required above. The
    exact sampled-fetch total produces a matching source fetch and run; run
    determinism identifies its Sail result, and the encoding decoder recovers
    the BaseALU source case. *)
Theorem scalar_exact_board_base_alu_actual_sampled_fetch `{FloatOps}
    sys h s step_no (c : BaseALU) (rd : reg_id) raw :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None ->
  raw = encode_base_alu c rd ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  icache_byte_matches_ram (sys_ram sys) (hart_icache h) ->
  is_aligned (hart_pc h) W2 = true ->
  (exists fetched actual_trace,
    sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
      (sampled, mem) (ST.F_Base raw) (fetched, mem) actual_trace) ->
  exists txns tlb' ic final trace,
    let h_final := set_sbuf (retire_base_alu h c rd tlb' ic 4) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
    hart_labeled_macro_step translate_addr_direct
      (board_to_platform_cfg board 0) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys))
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) h_final (sys_ram sys) /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys) ic.
Proof.
  intros board sampled mem Hboundary Hwait Hnone Hraw Hpaging Hsatp Hlegal
    Hcoherent Haligned [actual_fetched [actual_trace Hactual]].
  destruct (scalar_exact_board_sampled_fetch_total sys h s Hboundary
    Hpaging Hsatp Hlegal Hcoherent Haligned)
    as (txns & source & result & final_tlb & fetched & canonical & Htrace & Hmatch).
  unfold scalar_exact_board_fetch_match in Hmatch.
  destruct Hmatch as (Hsource & Hbus & Hagree & Hcanonical & Hfetched_hart &
    Hfetched_cache & Hframe).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hcanonical Hactual)
    as (Hresult & _ & _).
  destruct (encode_base_alu_decode c rd) as [Hvm _].
  rewrite <- Hraw in Hvm.
  rewrite Hresult in Hagree, Hcanonical.
  inversion Hagree; subst.
  rewrite Hvm in Hsource.
  pose proof (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
    (sys_ram sys) txns 4 (encode_base_alu c rd) (Some (vm_base_alu c rd))
    final_tlb ic (sys_ram sys) ltac:(lia) Hcoherent Hsource Hbus) as [Hicache _].
  destruct (scalar_exact_board_base_alu_from_matched_fetch 0x80000000 sys h s step_no
    c rd (encode_base_alu c rd) final_tlb ic txns Hboundary Hwait Hnone eq_refl
    ltac:(intros Hhart Hcache Hcontrols Hmisa;
      split; [exact Hsource|]; split; [exact Hbus|];
      exists fetched, canonical; exact (conj Hcanonical (conj Hfetched_cache Hframe)))
    Htrace) as (final & trace & Hmain & Hmacro & Houtcome & Hclocked & Hexact).
  exists txns, final_tlb, ic, final, trace. split; [exact Hmain|]. split; [exact Hmacro|].
  split; [exact Houtcome|]. split; [exact Hclocked|]. split; [exact Hexact|exact Hicache].
Qed.
