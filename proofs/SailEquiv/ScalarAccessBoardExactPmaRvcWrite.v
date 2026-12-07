(** * Exact-PMA retirement of compressed ALU instructions *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs HartStateEquiv XRegBridge
  ClockBridge PCBridge FenceEquiv LrScEquiv WfiBoundary JumpAlignment
  DecodedBaseALU RvcDecode RvcAddiComposition RvcEquiv_AluMacro ExecEquiv_Upper
  SailIrqUpdate IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessActiveRvc ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaBoundary
  ScalarAccessSourceBoardMacro
  ScalarAccessDirectTranslationCache ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaIntWrite
  ScalarAccessUpdateMip SailScalarPhysicalBusEmbed
  ScalarAccessBoardControls BoundaryOutcomeAgreement ScalarAccessMacroObservation SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_rvc_write_from_matched_fetch_with_controls `{FloatOps}
    sys h s step_no txns (half : word16) tlb ic insn body rd :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let h_final := set_sbuf (retire_rvc_body h body rd tlb ic) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  rvc_alu_encoding half insn body rd ->
  (R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_exact_board_sv39_controls 0x80000000 sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk 2 (BitOps.zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
        (sampled, mem) (ST.F_RVC half) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb fetched /\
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
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros board cfg irqs mtime ram mem bus sampled h_final sys_final
    Hboundary Hwait Hnone Hencoding Hfetch_opcode Htrace.
  destruct Hencoding as [_ Hdecode Hsail_decode Hlower].
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_value.
  assert (HCs : sail_misa_c_enabled s).
  { unfold sail_misa_c_enabled. change (Sail._get_Misa_C (ST.register_lookup sail_r_misa s) = Z_to_bv 1 1).
    rewrite Hmisa_value. apply bv_eq. vm_compute. reflexivity. }
  unfold sail_misa_c_enabled in HCs.
  assert (Hfetch_exact : R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_exact_board_sv39_controls 0x80000000 sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns
      (FetchOk 2 (BitOps.zext32 half) (Some (vm_rvc_body body rd)) tlb ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
        (sampled, mem) (ST.F_RVC half) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb fetched /\
      (forall r, r <> sail_tlb_reg ->
        ST.register_lookup r fetched = ST.register_lookup r sampled)).
  { intros Hhart Hcache Hcontrols Hmisa.
    destruct (Hfetch_opcode Hhart Hcache Hcontrols Hmisa)
      as (Hsource & Hbus & fetched & tf & Hrun & Hcache' & Hframe).
    rewrite Hdecode in Hsource.
    split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, tf. exact (conj Hrun (conj Hcache' Hframe)). }
  eapply (scalar_exact_board_int_write_from_fetch_with_controls 0x80000000 sys h s step_no 2
    (BitOps.zext32 half) (vm_rvc_body body rd) (sail_rvc_body body rd)
    (ST.F_RVC half) rd (rvc_body_value body h) tlb ic txns Hboundary Hwait Hnone
    Hfetch_exact).
  - intros sampled0 fetched result td tf te _ Hmisa Hlanding Hdispatch Hfetch Hexec.
    assert (HC : sail_misa_c_enabled fetched).
    { unfold sail_misa_c_enabled. change (Sail._get_Misa_C (ST.register_lookup sail_r_misa fetched) = Z_to_bv 1 1).
      rewrite Hmisa. exact HCs. }
    assert (Hreenter : sail_run (sail_scalar_physical_effects board)
      (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled0))
      (sampled0, mem) false (sampled0, mem) []).
    { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
    destruct (sail_scalar_run_hart_active_rvc_redirect board mem sampled0 fetched step_no half insn
      (sail_rvc_body body rd) Sail.RETIRE_SUCCESS result false td [] tf te
      HC (Hsail_decode fetched HC) Hlower Hdispatch Hreenter Hfetch Hlanding Hexec)
      as (tr & Hrun).
    exists (active_rvc_redirect_info half sampled0 insn (sail_rvc_body body rd) false), tr.
    exact Hrun.
  - intros sd Hregs. exact (execute_rvc_body reject_effects body h sd rd (R_hart_xregs _ _ Hregs)).
  - intro Hsource. destruct body as [c|imm].
    + eapply StepUsing_IntALU; [exact Hwait|exact Hnone|exact Hsource|].
      destruct c; cbn [vm_rvc_body vm_base_alu rvc_body_value base_alu_value].
      * left. do 3 eexists. now split.
      * right; left. do 3 eexists. now split.
      * right; right; right; left. do 3 eexists. now split.
      * left. do 3 eexists. now split.
      * right; right; left. do 3 eexists. now split.
      * right; right; left. do 3 eexists. now split.
    + exact (StepUsing_UpperImm _ _ _ cfg irqs mtime h txns 2 (BitOps.zext32 half) tlb ic rd
        (upper_imm imm) false Hwait Hnone Hsource).
  - exact Htrace.
Qed.

Theorem scalar_exact_board_rvc_write_from_matched_fetch `{FloatOps}
    sys h s step_no txns (half : word16) tlb ic insn body rd :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let h_final := set_sbuf (retire_rvc_body h body rd tlb ic) [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  rvc_alu_encoding half insn body rd ->
  (R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_exact_board_sv39_controls 0x80000000 sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk 2 (BitOps.zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace,
      sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
        (sampled, mem) (ST.F_RVC half) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb fetched /\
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
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final.
Proof.
  cbv zeta.
  intros Hboundary Hwait Hnone Hencoding Hfetch Htrace.
  destruct (scalar_exact_board_rvc_write_from_matched_fetch_with_controls
    sys h s step_no txns half tlb ic insn body rd Hboundary Hwait Hnone Hencoding Hfetch Htrace)
    as (final & trace & Hsource & Hmacro & Houtcome & Hclocked & Hexact & _).
  exists final, trace. exact (conj Hsource (conj Hmacro (conj Houtcome (conj Hclocked Hexact)))).
Qed.
