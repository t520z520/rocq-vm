(** Paired architectural endpoints for cold-reset Machine ECALL and EBREAK. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardInitialBare SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus EcallEbreakEquiv EcallEbreakEquiv_ActiveMacro
  BareFetch ScalarAccessBoardExactPma ClockBridge IrqEquivUpdateFull IrqEquivTrapBoundary
  PCBridge BoundaryOutcomeAgreement ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessExactBoardResetSyncRound ScalarAccessResetSyncEndpointFields.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_sync_paired_endpoint_focused
    `{FloatOps} ram disk sectors (k : MachineSyncInstruction)
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) = sync_instruction_word k) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state irq in
  let pc := sail_pc sampled in
  let body := put_sail_nextpc sampled (@add_vec_int 64 pc 4) in
  let final := scalar_reset_sync_sail_endpoint body pc k in
  let txns := fetch32_txns ram (hart_pc h) in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  pc = hart_pc h /\
  exists filled trace,
    let trapped := apply_trap (set_icache (set_tlb h (hart_tlb h)) filled) false
      (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h)) in
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) (board_to_platform_cfg board 0) irqs mtime h
      (HTrap false (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h)), HBus txns)
      trapped /\
    hart_pc trapped = Z_to_bv 64 0 /\
    csr_mepc (hart_csr trapped) = hart_pc h /\
    csr_mcause (hart_csr trapped) = Z_to_bv 64 (sync_instruction_cause k) /\
    csr_mtval (hart_csr trapped) = sync_instruction_tval k (hart_pc h) /\
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      0 false s mem false trace
      (HTrap false (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h))) /\
    Forall scalar_pmp_slot16_event_safe trace /\
    scalar_pmp_slot16_not_tor_locked final /\
    sail_pc final = Z_to_bv 64 0 /\
    ST.register_lookup sail_mepc_reg final = hart_pc h /\
    ST.register_lookup sail_mcause_reg final =
      Z_to_bv 64 (sync_instruction_cause k) /\
    ST.register_lookup sail_mtval_reg final = sync_instruction_tval k (hart_pc h).
Proof.
  intros board sys h s mem irq sampled pc body final txns irqs mtime.
  pose proof (scalar_exact_board_reset_sync_round_with_handler ram disk sectors k Hword)
    as Hround.
  cbv zeta in Hround.
  destruct Hround as (filled & Hsource & trace & Hmacro & Hsafe & Hguard & Hpc & Hobs).
  change (pc = hart_pc h) in Hpc.
  pose proof (scalar_reset_sync_source_endpoint_fields filled k) as Hsrc_fields.
  cbv zeta in Hsrc_fields.
  destruct Hsrc_fields as (Hspc & Hsepc & Hscause & Hsval).
  pose proof (scalar_reset_sync_sail_endpoint_fields body pc k) as Hsail_fields.
  cbv zeta in Hsail_fields.
  destruct Hsail_fields as (Hfpc & Hfepc & Hfcause & Hfval).
  assert (Hepc : ST.register_lookup sail_mepc_reg final = hart_pc h).
  { change (ST.register_lookup sail_mepc_reg final = pc) in Hfepc.
    exact (eq_trans Hfepc Hpc). }
  assert (Hval : ST.register_lookup sail_mtval_reg final = sync_instruction_tval k (hart_pc h)).
  { change (ST.register_lookup sail_mtval_reg final = sync_instruction_tval k pc) in Hfval.
    exact (eq_trans Hfval (f_equal (sync_instruction_tval k) Hpc)). }
  split; [exact Hpc|].
  exists filled, trace.
  refine (conj Hsource (conj Hspc (conj Hsepc (conj Hscause (conj Hsval _))))).
  exact (conj Hmacro (conj Hobs (conj Hsafe (conj Hguard
    (conj Hfpc (conj Hepc (conj Hfcause Hval))))))).
Qed.
