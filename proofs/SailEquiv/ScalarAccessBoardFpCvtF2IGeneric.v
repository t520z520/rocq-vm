(** * Generic S/D F2I board wrapper with execution derived from related state *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude SailMacro
  HartStateEquiv SailPhysicalBus SailScalarPhysicalBus FloatEquiv_Cvt
  IrqEquivTimerProfile IrqEquivUpdateFull ClockBridge SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessFpCompareState ScalarAccessFpCvtF2I ScalarAccessFpCvtF2IState
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardControls
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache FenceEquiv
  SailBoardInputs ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardFpCvtF2I.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

(** The caller supplies the real generated fetch/decode run; the conversion
    execution itself is obtained uniformly for S and D from R_hart and the
    architectural rounding-mode resolution. *)
Theorem scalar_sail_board_fp_f2i_macro_from_state
    ram_size sys h s step_no (raw : word32) (fmt : FpWidth) (ifmt : FpIntFmt)
    rm_in (rm : RoundingMode) (rd : reg_id) (rs1 : freg_id) tlb' ic txns :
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
  let h_read := set_icache (set_tlb h tlb') ic in
  let rm_raw := Sail.encdec_rounding_mode_forwards rm_in in
  let source_insn := I_FCvtFToI fmt ifmt rm_raw rd rs1 in
  let sail_insn := scalar_fp_f2i_sail_instr_for fmt ifmt rd rs1 rm_in in
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fp_enabled (hart_csr h) = true ->
  resolve_rm rm_raw (csr_fcsr (hart_csr h)) = Some rm ->
  (forall sampled,
    R_hart h sampled ->
    R_scalar_direct_translation_cache (hart_tlb h) sampled ->
    scalar_board_sv39_controls sampled ->
    ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some source_insn) tlb' ic) /\
    bus_txns_step bus txns (sys_ram sys) (sys_ram sys) /\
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
    let h_write := scalar_fp_compare_source_body h_read rd value flags in
    let h_final := set_sbuf (retire_to h_write (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
    eval_fp_to_int_instr h_read source_insn = Some (flags, value) /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired txns) h_final ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime rom ram s_irq handle mem bus h_read rm_raw source_insn sail_insn
    Hboundary HS Hwait Hnone Hfs Hresolve Hfetch Htrace Hcycle Hretire.
  eapply (scalar_sail_board_fp_f2i_macro_from_fetch
    ram_size sys h s step_no raw fmt ifmt rm_in rm_raw rd rs1 tlb' ic txns);
    try eassumption.
  intros body Hbody.
  destruct (scalar_sail_fp_f2i_state_agrees reject_effects h_read body fmt ifmt
    rm_in rm rd rs1 Hbody Hresolve)
    as (flags & value & body_trace & Hkernel & Hrun & Hsource & Hrelated).
  exists flags, value, body_trace.
  split; [exact Hsource|]. split; [exact Hrun|exact Hrelated].
Qed.
