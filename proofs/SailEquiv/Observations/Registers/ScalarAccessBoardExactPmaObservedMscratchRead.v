(** * Read mscratch using the actual typed zero-source CSR retirement *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import base decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull
  ICacheBoundary ScalarAccessBoardControls
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaMscratchRead ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaRetiredBaseFetch.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_reachable_observed_mscratch_zero_read_retires `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace
    info (imm clear : bool) (rd : reg_id) :
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  sail_macro_observation handle step_no false initial s mem waiting trace
    (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) ->
  ST.instr_info_compressed info = false ->
  ST.instr_info_instbits info = ScalarAccessBoardExactPmaMscratchRead.mscratch_zero_read_word imm clear rd ->
  hart_priv h = PrivM ->
  exists fetch_txns tlb ic,
    let raw := ScalarAccessBoardExactPmaMscratchRead.mscratch_zero_read_word imm clear rd in
    let writeback := write_xreg (set_icache (set_tlb h tlb) ic) rd (csr_mscratch (hart_csr h)) in
    let retired := set_sbuf (retire_to writeback (bv_add_Z (hart_pc h) 4)) [] in
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation HRetired fetch_txns) retired ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final retired final /\
    waiting = false /\ final_mem = mem /\ scalar_board_controls_preserved s final.
Proof.
  intros ram mem initial Hinvariant Hactual Hretired Htyped Hcompressed Hbits Hmachine.
  destruct (scalar_exact_board_reachable_observed_base_retirement_fetch_matches
    initial_ram disk sectors sys h s step_no waiting final final_mem trace info
    (ScalarAccessBoardExactPmaMscratchRead.mscratch_zero_read_word imm clear rd) Hinvariant Hactual Hretired Htyped Hcompressed Hbits)
    as (Hactive & fetch_txns & tlb & ic & fetched & t_fetch & Hmatch & Hsafe).
  destruct Hinvariant as (Hreach & Hcoherent & Hboundary).
  pose proof (scalar_exact_board_retired_has_no_interrupt sys h s step_no waiting final
    final_mem trace Hboundary Hactive Hactual Hretired) as Hno_irq.
  destruct (scalar_exact_board_mscratch_zero_read_from_matched_fetch_with_controls
    sys h s step_no imm clear rd tlb ic fetch_txns fetched t_fetch
    Hboundary Hactive Hno_irq Hmachine Hmatch Hsafe)
    as (paired & paired_trace & Hlabel & Hpaired & _ & Hclocked & Hexact & Hcontrols).
  destruct Hmatch as (Hsource & Hbus & _).
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hpaired)
    as (Hwaiting & Hend & Hmemory & _).
  subst paired.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    fetch_txns 4 (ScalarAccessBoardExactPmaMscratchRead.mscratch_zero_read_word imm clear rd) (decode32 (ScalarAccessBoardExactPmaMscratchRead.mscratch_zero_read_word imm clear rd)) tlb ic ram
    Hsize Hcoherent Hsource Hbus)) as Hcoherent_fetch.
  exists fetch_txns, tlb, ic.
  refine (conj Hsource (conj Hlabel (conj Hclocked (conj _ (conj Hwaiting
    (conj Hmemory Hcontrols)))))).
  split.
  - eapply rt_trans; [exact Hreach|].
    destruct Hclocked as [[Hschedule _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
  - split; [|exact Hexact].
    change (icache_byte_matches_ram ram
      (hart_icache (write_xreg (set_icache (set_tlb h tlb) ic) rd (csr_mscratch (hart_csr h))))).
    unfold write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hcoherent_fetch.
Qed.
