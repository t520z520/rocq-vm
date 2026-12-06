(** * Board retirement for integer-to-FP and precision conversion *)
From Stdlib Require Import List ZArith Lia Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge FenceEquiv SeqMacroOutcome
  BoundaryOutcomeAgreement IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessFpBinaryState ScalarAccessFpCvtToFState ScalarAccessBoardFpSqrt.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Theorem scalar_sail_board_fp_i2f_macro_from_fetch ram_size sys h s step_no
    (raw : word32) (fmt : FpWidth) (ifmt : FpIntFmt) (rm_in : ST.rounding_mode)
    (rm : RoundingMode) rd rs1 tlb' ic txns :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let raw_rm := Sail.encdec_rounding_mode_forwards rm_in in
  let source_insn := I_FCvtIToF fmt ifmt raw_rm rd rs1 in
  let sail_insn := scalar_fp_i2f_sail_instr fmt ifmt rm_in rd rs1 in
  let h_read := set_icache (set_tlb h tlb') ic in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  fp_enabled cs = true ->
  resolve_rm raw_rm (csr_fcsr cs) = Some rm ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace decode_trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace) ->
  Forall scalar_ram_load_store_success txns ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists flags value final trace,
    let h_write := scalar_fp_binary_source_body h_read rd value flags in
    let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
    eval_fp_from_int_instr h_read source_insn = Some (flags, value) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv raw_rm source_insn sail_insn
    h_read Hboundary HS Hwait Hnone Henabled Hrm Hfetch Htrace Hcy Hir.
  eapply (scalar_sail_board_fp_write_freg_macro_from_fetch
    (@eval_fp_from_int_instr SailFloatOps) ram_size sys h s step_no
    raw source_insn sail_insn rd tlb' ic txns Hboundary HS Hwait Hnone Hfetch);
    [| |exact Htrace|exact Hcy|exact Hir].
  - intros body Hrelated.
    exact (scalar_sail_fp_i2f_state_agrees reject_effects h_read body fmt ifmt rm_in rm
      rd rs1 Hrelated Hrm).
  - intros flags value Hfetch_source Hresult.
    apply (@StepUsing_FP_WriteFreg SailFloatOps translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h txns 4 raw tlb' ic
      source_insn rd flags value Hwait Hnone Hfetch_source Henabled eq_refl).
    right. exact Hresult.
Qed.

Theorem scalar_sail_board_fp_f2f_macro_from_fetch ram_size sys h s step_no
    (raw : word32) (fmt : FpWidth) (rm_in : ST.rounding_mode)
    (rm : RoundingMode) rd rs1 tlb' ic txns :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let s_irq := sail_mip_before_callback s in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let raw_rm := Sail.encdec_rounding_mode_forwards rm_in in
  let source_insn := I_FCvtFF fmt raw_rm rd rs1 in
  let sail_insn := scalar_fp_f2f_sail_instr fmt rm_in rd rs1 in
  let h_read := set_icache (set_tlb h tlb') ic in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  fp_enabled cs = true ->
  resolve_rm raw_rm (csr_fcsr cs) = Some rm ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns ram ram /\
    exists fetched trace decode_trace,
      sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
      R_scalar_direct_translation_cache tlb' fetched /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) /\
      sail_run (with_registers reject_effects) (Sail.ext_decode raw)
        fetched sail_insn fetched decode_trace) ->
  Forall scalar_ram_load_store_success txns ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  exists flags value final trace,
    let h_write := scalar_fp_binary_source_body h_read rd value flags in
    let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
    eval_fp_arith_instr h_read source_insn = Some (flags, value) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus cs priv raw_rm source_insn sail_insn
    h_read Hboundary HS Hwait Hnone Henabled Hrm Hfetch Htrace Hcy Hir.
  eapply (scalar_sail_board_fp_write_freg_macro_from_fetch
    (@eval_fp_arith_instr SailFloatOps) ram_size sys h s step_no
    raw source_insn sail_insn rd tlb' ic txns Hboundary HS Hwait Hnone Hfetch);
    [| |exact Htrace|exact Hcy|exact Hir].
  - intros body Hrelated.
    exact (scalar_sail_fp_f2f_state_agrees reject_effects h_read body fmt rm_in rm
      rd rs1 Hrelated Hrm).
  - intros flags value Hfetch_source Hresult.
    apply (@StepUsing_FP_WriteFreg SailFloatOps translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h txns 4 raw tlb' ic
      source_insn rd flags value Hwait Hnone Hfetch_source Henabled eq_refl).
    left. exact Hresult.
Qed.
