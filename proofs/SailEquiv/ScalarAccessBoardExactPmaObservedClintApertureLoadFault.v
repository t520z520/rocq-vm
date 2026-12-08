(** * Observed Bare load traps at the CLINT aperture edges *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule MemComposition
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessRawLoadStoreEncoding ScalarAccessActiveFetchInstructionBits
  ScalarAccessBoardExactPmaReachableBareMisalignedLoadProtection
  ScalarAccessBoardExactPmaReachableBareMisalignedLoadProtectionControls.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

From Stdlib Require Import Lia.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintApertureEdges
  ScalarAccessBoardExactPmaRawBareMisalignedLoadTrap
  ScalarAccessBoardExactPmaRawCompressedBareSingletonLoadFaultFromActualSchedule
  ScalarAccessBoardExactPmaMmioTraceReplay ScalarAccessSourceBoardMacro
  ScalarAccessRvcOrdinaryLoadDecode ScalarAccessBoardMachinePmmFramedChain.

Section ClintApertureLoadTrap.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_clint_edge_bare_load_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists fault_priv context fault_pc info,
      let raw := ST.instr_info_instbits info in
      let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
      let imm := bv_extract 20 12 raw in
      let rs := bv_extract 15 5 raw in
      let rd := bv_extract 7 5 raw in
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccLoad in
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      waiting = false /\
      ST.instr_info_compressed info = false /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting
          (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))) /\
      bv_extract 0 7 raw = Z_to_bv 7 0x03 /\ bv_unsigned (bv_extract 12 3 raw) <> 7 /\
      translation_active cs eff = false /\
      sail_exception_outcome context = HTrap false (exception_code ExcLoadAccessFault) va /\
      forall w signed,
        decode32 raw = Some (I_Load w signed rd rs (sext64 imm)) ->
        scalar_clint_aperture_edge_crossing va (width_bytes_Z w).


Lemma scalar_exact_board_observed_bare_clint_aperture_edge_load_trap_uses_bare_denial i s mem :
  scalar_exact_board_observed_clint_edge_bare_load_fault_input i s mem ->
  scalar_exact_board_observed_bare_misaligned_load_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hroute). split; [exact Hexit|]. split; [exact Htick|].
  intros sys h waiting final final_mem trace Hmem Hboundary Hrun.
  destruct (Hroute sys h waiting final final_mem trace Hmem Hboundary Hrun)
    as (fault_priv & context & fault_pc & info & Hwait & Hcompressed & Hobserve &
      Hop & Hsupported & Hbare & Htrap & Hedge).
  exists fault_priv, context, fault_pc, info. cbn zeta.
  refine (conj Hwait (conj Hcompressed (conj Hobserve
    (conj Hop (conj Hsupported (conj Hbare (conj Htrap _))))))).
  intros w signed Hdecode.
  specialize (Hedge w signed Hdecode).
  split.
  - now apply scalar_clint_aperture_edge_crossing_unaligned.
  - apply scalar_clint_aperture_edge_pma_denied; [|exact Hedge].
    destruct w; cbv [width_bytes_Z width_bytes]; lia.
Qed.

Theorem scalar_exact_board_observed_bare_clint_aperture_edge_load_trap_is_framed i s mem :
  scalar_exact_board_observed_clint_edge_bare_load_fault_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intro Hinput.
  apply scalar_exact_board_observed_bare_misaligned_load_trap_is_framed.
  now apply scalar_exact_board_observed_bare_clint_aperture_edge_load_trap_uses_bare_denial.
Qed.

Definition scalar_exact_board_compressed_clint_edge_bare_load_fault_policy h (half : word16) : Prop :=
  let encoding := rvc_ordinary_load_encoding half in
  let w := rvc_load_width encoding in
  let va := bv_add (read_xreg h (rvc_load_base encoding)) (sext64 (rvc_load_offset encoding)) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  (exists w' signed rd rs offset, decode16 half = Some (I_Load w' signed rd rs offset)) /\
  translation_active cs (effective_priv cs priv AccLoad) = false /\
  scalar_clint_aperture_edge_crossing va (width_bytes_Z w).

Definition scalar_exact_board_observed_compressed_clint_edge_bare_load_fault_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists cause address execution info,
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address) /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting (ST.Step_Execute (execution, info))) /\
      ST.instr_info_compressed info = true /\
      forall half fetch_txns tlb ic,
        ST.instr_info_instbits info = bv_zero_extend 32 half ->
        fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
        bus_txns_step bus fetch_txns (sys_ram sys) (sys_ram sys) ->
        scalar_exact_board_compressed_clint_edge_bare_load_fault_policy h half.


Lemma scalar_exact_board_observed_compressed_clint_edge_bare_load_fault_uses_bare_denial i s mem :
  scalar_exact_board_observed_compressed_clint_edge_bare_load_fault_input i s mem ->
  scalar_exact_board_observed_compressed_bare_load_fault_ram_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hroute). split; [exact Hexit|]. split; [exact Htick|].
  intros sys h waiting final final_mem trace Hmem Hboundary Hrun.
  destruct (Hroute sys h waiting final final_mem trace Hmem Hboundary Hrun)
    as (cause & address & execution & info & Hobserve & Htyped & Hcompressed & Hpolicy).
  exists cause, address, execution, info.
  refine (conj Hobserve (conj Htyped (conj Hcompressed _))).
  intros half fetch_txns tlb ic Hbits Hfetch Hbus.
  destruct (Hpolicy half fetch_txns tlb ic Hbits Hfetch Hbus) as (Hdecode & Hbare & Hedge).
  refine (conj Hdecode (conj Hbare (or_introl _))).
  apply scalar_clint_aperture_edge_pma_denied; [|exact Hedge].
  destruct (rvc_load_width (rvc_ordinary_load_encoding half)); cbv [width_bytes_Z width_bytes]; lia.
Qed.

Theorem scalar_exact_board_observed_clint_edge_bare_load_fault_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_clint_edge_bare_load_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  apply (scalar_exact_board_raw_ram_outcome_schedule_matcher initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
  right. now apply scalar_exact_board_observed_bare_clint_aperture_edge_load_trap_is_framed.
Qed.

Theorem scalar_exact_board_observed_compressed_clint_edge_bare_load_fault_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_compressed_clint_edge_bare_load_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  apply (scalar_exact_board_observed_compressed_bare_load_fault_ram_matcher initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
  now apply scalar_exact_board_observed_compressed_clint_edge_bare_load_fault_uses_bare_denial.
Qed.

Theorem scalar_exact_board_observed_clint_edge_bare_load_fault_mmio_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors scalar_exact_board_observed_clint_edge_bare_load_fault_input.
Proof.
  apply scalar_exact_board_mmio_trace_matcher_from_data.
  intros i sys h s waiting final final_mem trace (Hinvariant & Hpmm) Hadmit Hrun.
  destruct (scalar_exact_board_observed_clint_edge_bare_load_fault_matcher
    i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun)
    as (sys' & h' & observation & Hmemory & Hround).
  exists sys', h', observation, None.
  split; [exact Hmemory|]. split; [|now constructor].
  destruct Hround as [_ _ _ Hnext Hcontrols].
  exact (conj Hnext (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)).
Qed.

Theorem scalar_exact_board_observed_compressed_clint_edge_bare_load_fault_mmio_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors scalar_exact_board_observed_compressed_clint_edge_bare_load_fault_input.
Proof.
  apply scalar_exact_board_mmio_trace_matcher_from_data.
  intros i sys h s waiting final final_mem trace (Hinvariant & Hpmm) Hadmit Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_edge_bare_load_fault_matcher
    i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun)
    as (sys' & h' & observation & Hmemory & Hround).
  exists sys', h', observation, None.
  split; [exact Hmemory|]. split; [|now constructor].
  destruct Hround as [_ _ _ Hnext Hcontrols].
  exact (conj Hnext (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)).
Qed.

End ClintApertureLoadTrap.
