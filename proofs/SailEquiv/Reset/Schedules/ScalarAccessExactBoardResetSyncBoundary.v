(** Exact board boundary following a cold-reset Machine ECALL or EBREAK. *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessExactBoardResetSyncRound ScalarAccessExactBoardResetSyncBoundaryAfterCache
  ScalarAccessResetSyncEndpointFields ScalarAccessBoardInitialBare BareFetch
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPma ScalarAccessSourceBoardMacro
  SailBridge SailMacro SailMacroOutcome BoundaryOutcomeAgreement SailPhysicalBus SailScalarPhysicalBus
  PCBridge ClockBridge PrivEquiv_MretSretMacro IrqEquivUpdateFull EcallEbreakEquiv_ActiveMacro
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_sync_round_boundary
    `{FloatOps} ram disk sectors (k : MachineSyncInstruction)
    (Hword : ram_word32 ram (hart_pc scalar_board_reset_hart) = sync_instruction_word k) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let pc := sail_pc sampled in
  let body := put_sail_nextpc sampled (@add_vec_int 64 pc 4) in
  let final := scalar_reset_sync_sail_endpoint body pc k in
  let outcome := HTrap false (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h)) in
  exists filled trace,
    let hread := set_icache (set_tlb h (hart_tlb h)) filled in
    let trapped := apply_trap hread false (sync_instruction_cause k) (sync_instruction_tval k (hart_pc h)) in
    let next := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys)) in
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun result event => (result, event)) (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h
      (outcome, HBus (fetch32_txns ram (hart_pc h))) trapped /\
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      0 false s mem false trace outcome /\
    R_scalar_exact_board_boundary 0x80000000 next trapped final /\
    Forall scalar_pmp_slot16_event_safe trace /\
    scalar_pmp_slot16_not_tor_locked final.
Proof.
  intros board sys h s mem sampled pc body final outcome.
  pose proof (scalar_exact_board_reset_sync_round_with_handler ram disk sectors k Hword) as Hround.
  cbv zeta in Hround.
  destruct Hround as (filled & Hsource & trace & Hmacro & Hsafe & Hguard & Hpc & Hobs).
  pose proof (scalar_exact_board_reset_sync_boundary_after_cache ram disk sectors k filled)
    as Hnext.
  exists filled, trace.
  exact (conj Hsource (conj Hmacro (conj Hobs (conj Hnext (conj Hsafe Hguard))))).
Qed.
