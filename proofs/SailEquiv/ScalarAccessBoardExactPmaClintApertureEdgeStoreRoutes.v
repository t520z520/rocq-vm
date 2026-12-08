(** * Bare store replay routes for a span crossing a CLINT edge *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode FloatOps Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome BoundaryOutcomeAgreement
  SailRun SeqMacroOutcome SailPhysicalBus SailScalarPhysicalBus MacroSchedule MemComposition ScalarAccessStoreRawDecode
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessBoardExactPmaDataOutcomeSchedule ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaRawSingletonStoreRouteTrapOutcomeSchedule
  ScalarAccessRvcOrdinaryStoreDecode
  ScalarAccessBoardExactPmaClintApertureEdges
  ScalarAccessBoardExactPmaRawCompressedBareStoreFaultSchedule.

From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).


Theorem scalar_exact_board_clint_edge_bare_store_range va w cs priv tlb ram :
  let eff := effective_priv cs priv AccStore in
  translation_active cs eff = false ->
  scalar_clint_aperture_edge_crossing va (width_bytes_Z w) ->
  is_aligned va w = false /\
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] /\
  pma_check_range cfg va (width_bytes_Z w) AccStore false false = None /\
  translate_addr_direct cfg cs tlb priv AccStore va [] (TransOk va tlb) /\
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) [] ram ram.
Proof.
  intros eff Hbare Hedge.
  split; [now apply scalar_clint_aperture_edge_crossing_unaligned|].
  split; [now rewrite Hbare|].
  split.
  - apply scalar_clint_aperture_edge_pma_denied; [|exact Hedge].
    destruct w; cbv [width_bytes_Z width_bytes]; lia.
  - split; [now apply TransDirect_Bare|constructor].
Qed.

Theorem scalar_exact_board_compressed_clint_edge_bare_store_route h (half : word16) :
  let encoding := rvc_ordinary_store_encoding half in
  let w := rvc_store_width encoding in
  let va := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding)) in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  (exists width rs1 rs2 offset, decode16 half = Some (I_Store width rs1 rs2 offset)) ->
  translation_active cs eff = false ->
  scalar_clint_aperture_edge_crossing va (width_bytes_Z w) ->
  scalar_exact_board_compressed_bare_store_fault_route h half.
Proof.
  intros encoding w va cs eff Hdecode Hbare Hedge.
  unfold scalar_exact_board_compressed_bare_store_fault_route.
  change ((exists width rs1 rs2 offset, decode16 half = Some (I_Store width rs1 rs2 offset)) /\
    translation_active cs eff = false /\
    if is_aligned va w then
      (pmp_check (csr_pmp cs) eff va w AccStore = false \/
       pma_check_access cfg va w AccStore false false = None)
    else
      (pma_check_range cfg va (width_bytes_Z w) AccStore false false = None \/
       sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) va (width_bytes w) = true)).
  split; [exact Hdecode|]. split; [exact Hbare|].
  rewrite (scalar_clint_aperture_edge_crossing_unaligned va w Hedge).
  left. apply scalar_clint_aperture_edge_pma_denied; [|exact Hedge].
  destruct w; cbv [width_bytes_Z width_bytes]; lia.
Qed.
Local Lemma scalar_clint_bare_store_translation_identity cs tlb priv va txns result :
  translation_active cs (effective_priv cs priv AccStore) = false ->
  translate_addr_direct cfg cs tlb priv AccStore va txns result ->
  txns = [] /\ result = TransOk va tlb.
Proof.
  intros Hbare Htranslate.
  inversion Htranslate; subst; try solve [unfold eff in *; congruence].
  now split.
Qed.

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_compressed_clint_edge_bare_store_fault_input i s mem : Prop :=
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
        let encoding := rvc_ordinary_store_encoding half in
        let w := rvc_store_width encoding in
        let va := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding)) in
        let cs := hart_csr h in
        let eff := effective_priv cs (hart_priv h) AccStore in
        (exists width rs1 rs2 offset, decode16 half = Some (I_Store width rs1 rs2 offset)) /\
        translation_active cs eff = false /\
        scalar_clint_aperture_edge_crossing va (width_bytes_Z w).

Theorem scalar_exact_board_compressed_clint_edge_bare_store_admits i s mem :
  scalar_exact_board_observed_compressed_clint_edge_bare_store_fault_input i s mem ->
  scalar_exact_board_observed_compressed_bare_store_fault_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  refine (conj Hexit (conj Htick _)).
  intros sys h waiting final final_mem trace Hmem Hinvariant Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (cause & address & execution & info & Hobserve & Htyped & Hcompressed & Hroute).
  exists cause, address, execution, info.
  refine (conj Hobserve (conj Htyped (conj Hcompressed _))).
  intros half fetch_txns tlb ic Hbits Hfetch Hbus.
  destruct (Hroute half fetch_txns tlb ic Hbits Hfetch Hbus) as (Hdecode & Hbare & Hedge).
  exact (scalar_exact_board_compressed_clint_edge_bare_store_route h half Hdecode Hbare Hedge).
Qed.

Definition scalar_exact_board_observed_clint_edge_bare_store_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists w (imm : bv 12) rs1 rs2 tlb ic fetch_txns cause address,
      let raw := encode_store w imm rs1 rs2 in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let va := bv_add (read_xreg h rs1) (sext64 imm) in
      let ram := sys_ram sys in
      hart_wait h = false /\
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step bus fetch_txns ram ram /\
      translation_active cs (effective_priv cs priv AccStore) = false /\
      scalar_clint_aperture_edge_crossing va (width_bytes_Z w) /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address).

Theorem scalar_exact_board_clint_edge_bare_store_admits i s mem :
  scalar_exact_board_observed_clint_edge_bare_store_fault_input i s mem ->
  scalar_exact_board_observed_singleton_store_route_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  refine (conj Hexit (conj Htick _)).
  intros sys h waiting final final_mem trace Hmem Hinvariant Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (w & imm & rs1 & rs2 & tlb & ic & fetch_txns & cause & address &
      Hwait & Hfetch & Hfetch_bus & Hbare & Hedge & Hobserve).
  exists w, imm, rs1, rs2, tlb, ic, fetch_txns, cause, address.
  refine (conj Hwait (conj Hfetch (conj Hfetch_bus (conj _ (conj _ Hobserve))))).
  - now rewrite Hbare.
  - intros pa walk retained_tlb Htranslate _.
    destruct (scalar_clint_bare_store_translation_identity _ _ _ _ _ _ Hbare Htranslate)
      as (_ & Hresult).
    inversion Hresult; subst pa.
    left. apply scalar_clint_aperture_edge_pma_denied; [|exact Hedge].
    destruct w; cbv [width_bytes_Z width_bytes]; lia.
Qed.

Theorem scalar_exact_board_observed_clint_edge_bare_store_fault_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_clint_edge_bare_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  apply (scalar_exact_board_raw_ram_outcome_schedule_matcher initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
  right. apply scalar_exact_board_observed_singleton_store_route_trap_is_framed.
  now apply scalar_exact_board_clint_edge_bare_store_admits.
Qed.

Theorem scalar_exact_board_observed_compressed_clint_edge_bare_store_fault_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_compressed_clint_edge_bare_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  apply (scalar_exact_board_observed_compressed_bare_store_fault_matcher initial_ram disk sectors
    i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
  now apply scalar_exact_board_compressed_clint_edge_bare_store_admits.
Qed.

Theorem scalar_exact_board_observed_clint_edge_bare_store_fault_mmio_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors scalar_exact_board_observed_clint_edge_bare_store_fault_input.
Proof.
  apply scalar_exact_board_mmio_trace_matcher_from_data.
  intros i sys h s waiting final final_mem trace (Hinvariant & Hpmm) Hadmit Hrun.
  destruct (scalar_exact_board_observed_clint_edge_bare_store_fault_matcher
    i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun)
    as (sys' & h' & observation & Hmemory & Hround).
  exists sys', h', observation, None.
  split; [exact Hmemory|]. split; [|now constructor].
  destruct Hround as [_ _ _ Hnext Hcontrols].
  exact (conj Hnext (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)).
Qed.

Theorem scalar_exact_board_observed_compressed_clint_edge_bare_store_fault_mmio_matcher :
  scalar_exact_board_mmio_trace_matcher initial_ram disk sectors scalar_exact_board_observed_compressed_clint_edge_bare_store_fault_input.
Proof.
  apply scalar_exact_board_mmio_trace_matcher_from_data.
  intros i sys h s waiting final final_mem trace (Hinvariant & Hpmm) Hadmit Hrun.
  destruct (scalar_exact_board_observed_compressed_clint_edge_bare_store_fault_matcher
    i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun)
    as (sys' & h' & observation & Hmemory & Hround).
  exists sys', h', observation, None.
  split; [exact Hmemory|]. split; [|now constructor].
  destruct Hround as [_ _ _ Hnext Hcontrols].
  exact (conj Hnext (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)).
Qed.

End Replay.
