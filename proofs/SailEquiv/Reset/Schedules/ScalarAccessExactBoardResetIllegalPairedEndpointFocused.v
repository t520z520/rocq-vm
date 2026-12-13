(** Generic cold-reset illegal-instruction pairing with both architectural
    endpoints exposed.  The paired witness retains its source step, safe
    trace, and terminal guard; the focused endpoint pins down the Sail state. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps Decode Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma BareFetch
  SailBridge PCBridge EcallEbreakEquiv SailMacro SailMacroOutcome SailPhysicalBus SailScalarPhysicalBus SailBoardInputs
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessPmpSlot16CertifiedRound
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessExactBoardResetIllegalPairedFocused
  ScalarAccessExactBoardResetIllegalSourceFetch
  ScalarAccessExactBoardResetIllegalSourceEndpoint
  ScalarAccessExactBoardResetIllegalEndpointFocused
  SailRunDeterminism BoundaryOutcomeAgreement.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_illegal_paired_focused_endpoint
    `{FloatOps} ram disk sectors raw
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) = raw)
    (Hraw_bits : bv_extract 0 2 raw = Z_to_bv 2 3)
    (Hdecode : decode32 raw = None)
    (Hsail_decode : Sail.ext_decode raw = ST.returnM (ST.ILLEGAL raw)) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let i := sail_board_macro_input 0x80000000 sys 0 false in
  let code := exception_code ExcIllegalInstr in
  let tval := zext64 raw in
  scalar_pmp_slot16_round_safe 0x80000000 i s mem /\
  exists filled final trace,
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h
      (HTrap false code tval, HBus (fetch32_txns ram (hart_pc h)))
      (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled) false code tval) /\
    hart_pc (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled)
      false code tval) = Z_to_bv 64 0 /\
    csr_mepc (hart_csr (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled)
      false code tval)) = hart_pc h /\
    csr_mcause (hart_csr (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled)
      false code tval)) = Z_to_bv 64 code /\
    csr_mtval (hart_csr (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled)
      false code tval)) = tval /\
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      0 false s mem false trace (HTrap false code tval) /\
    Forall scalar_pmp_slot16_event_safe trace /\
    scalar_pmp_slot16_not_tor_locked final /\
    sail_pc final = Z_to_bv 64 0 /\
    ST.register_lookup sail_mepc_reg final = hart_pc h /\
    ST.register_lookup sail_mcause_reg final = Z_to_bv 64 code /\
    ST.register_lookup sail_mtval_reg final = tval.
Proof.
  intros board sys h s mem i code tval.
  destruct (scalar_exact_board_reset_illegal_paired_focused
      ram disk sectors raw Hword Hraw_bits Hdecode Hsail_decode)
    as (Hsafe & filled & final & trace & Hsource & Hrun & Hlabel & Htrace & Hguard).
  destruct (scalar_exact_board_reset_illegal_focused_endpoint
      ram disk sectors raw Hword Hraw_bits Hsail_decode)
    as (_ & final' & trace' & Hrun' & _ & Hpc' & Hepc' & Hcause' & Hval').
  destruct (sail_macro_step_deterministic (sail_scalar_physical_effects board)
      0 false (fun _ => true) s mem false final mem trace
      false final' mem trace' Hrun Hrun') as (_ & Hfinal & _ & Htrace_eq).
  subst final' trace'.
  pose proof (scalar_exact_board_reset_illegal_source_endpoint filled tval)
    as (Hspc & Hsepc & Hscause & Hsval).
  split; [exact Hsafe|].
  exists filled, final, trace.
  split; [exact Hsource|].
  split; [exact Hspc|].
  split; [exact Hsepc|].
  split; [exact Hscause|].
  split; [exact Hsval|].
  split; [exact Hrun|].
  split; [exact Hlabel|].
  split; [exact Htrace|].
  split; [exact Hguard|].
  exact (conj Hpc' (conj Hepc' (conj Hcause' Hval'))).
Qed.
