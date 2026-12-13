(** Pair the focused cold-reset custom-CSR macro proof with its architectural
    endpoint.  This adapter keeps the source step, PMP trace certificate, and
    final guard from the paired theorem, and adds source/Sail endpoint fields. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma BareFetch
  SailBridge PCBridge EcallEbreakEquiv SailMacro SailMacroOutcome SailPhysicalBus SailScalarPhysicalBus SailBoardInputs
  ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessPmpSlot16CertifiedRound
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessExactBoardResetCustomCsrPairedFocused
  ScalarAccessExactBoardResetCustomCsrSourceFetch
  ScalarAccessExactBoardResetIllegalSourceEndpoint
  ScalarAccessBoardExactPmaResetUndefinedCustomCsrEndpointFocused
  SailRunDeterminism BoundaryOutcomeAgreement.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_custom_csr_paired_focused_endpoint
    `{FloatOps} ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let i := sail_board_macro_input 0x80000000 sys 0 false in
  let code := exception_code ExcIllegalInstr in
  let tval := zext64 scalar_reset_custom_csr_raw in
  ram_word32 ram (hart_pc h) = scalar_reset_custom_csr_raw ->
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
  intros board sys h s mem i code tval Hword.
  destruct (scalar_exact_board_reset_custom_csr_paired_focused
    ram disk sectors Hword)
    as (Hsafe & filled & final & trace & Hsource & Hrun & Hlabel & Htrace & Hguard).
  assert (Hfocused_word : ram_word32 ram (hart_pc h) =
      scalar_reset_undefined_custom_csr_word_focused).
  { rewrite scalar_reset_undefined_custom_csr_word_focused_bits.
    unfold scalar_reset_custom_csr_raw in Hword. exact Hword. }
  destruct (scalar_exact_board_reset_undefined_custom_csr_focused_endpoint
      ram disk sectors Hfocused_word)
    as (_ & final' & trace' & Hrun' & _ & Hpc' & Hepc' & Hcause' & Hval').
  assert (Hraw : scalar_reset_undefined_custom_csr_word_focused =
      scalar_reset_custom_csr_raw).
  { rewrite scalar_reset_undefined_custom_csr_word_focused_bits.
    unfold scalar_reset_custom_csr_raw. reflexivity. }
  rewrite Hraw in Hval'.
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
