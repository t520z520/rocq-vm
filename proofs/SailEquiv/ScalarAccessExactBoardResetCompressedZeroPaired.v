(** * Cold-reset agreement on the compressed zero trap label *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailRunDeterminism SailPhysicalBus
  SailScalarPhysicalBus SailBoardInputs SeqMacroOutcome BoundaryOutcomeAgreement BareFetch PCBridge
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace EcallEbreakEquiv
  ScalarAccessExactBoardResetCompressedZeroSourceFetch
  ScalarAccessExactBoardResetCompressedZeroSlot16.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_compressed_zero_paired_label ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let handle := sail_scalar_physical_effects board in
  let label := HTrap false (exception_code ExcIllegalInstr) (Z_to_bv 64 0) in
  ram_half ram (hart_pc scalar_board_reset_hart) = Z_to_bv 16 0 ->
  exists h' txns final trace,
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      scalar_board_reset_hart ram (mkHartMacroObservation label txns) h' ram /\
    sail_macro_step handle 0 false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle 0 false s mem false trace label /\
    hart_pc h' = sail_pc final /\
    csr_mepc (hart_csr h') = ST.register_lookup sail_mepc_reg final /\
    csr_mcause (hart_csr h') = ST.register_lookup sail_mcause_reg final /\
    csr_mtval (hart_csr h') = ST.register_lookup sail_mtval_reg final /\
    Forall scalar_pmp_slot16_event_safe trace /\
    scalar_pmp_slot16_not_tor_locked final /\
    forall actual_wait actual_final actual_mem actual_trace,
      sail_macro_step handle 0 false (fun _ => true) s mem
        actual_wait actual_final actual_mem actual_trace ->
      actual_wait = false /\ actual_final = final /\
      actual_mem = mem /\ actual_trace = trace.
Proof.
  intros board cfg sys s mem handle label Hzero.
  destruct (scalar_exact_board_reset_compressed_zero_source_round ram disk sectors Hzero)
    as (h' & txns & Hsource & Hsource_pc & Hsource_epc & Hsource_cause & Hsource_tval).
  destruct (scalar_exact_board_reset_compressed_zero_certified_illegal_round ram disk sectors Hzero)
    as (_ & final & trace & Hsail & Hlabel & Hsail_pc & Hsail_epc & Hsail_cause & Hsail_tval).
  exists h', txns, final, trace.
  split; [exact Hsource |].
  split; [exact Hsail |].
  split; [exact Hlabel |].
  split; [now rewrite Hsource_pc, Hsail_pc |].
  split; [now rewrite Hsource_epc, Hsail_epc |].
  split; [now rewrite Hsource_cause, Hsail_cause |].
  split; [now rewrite Hsource_tval, Hsail_tval |].
  destruct (scalar_exact_board_reset_compressed_zero_actual_slot16_safe ram disk sectors
    false final mem trace Hzero Hsail) as [Hsafe Hguard].
  split; [exact Hsafe |].
  split; [exact Hguard |].
  intros actual_wait actual_final actual_mem actual_trace Hactual.
  exact (sail_macro_step_deterministic handle 0 false (fun _ => true) s mem
    actual_wait actual_final actual_mem actual_trace false final mem trace Hactual Hsail).
Qed.
