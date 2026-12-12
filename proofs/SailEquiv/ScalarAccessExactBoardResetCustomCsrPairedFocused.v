(** * Ground cold-reset custom CSR source/Sail pairing.

    Reuses the source fetch/CSR step and the focused actual Sail round.  The
    standalone round's certificate supplies event safety and the final slot16
    guard; source and Sail outcomes share the exact raw CSR word.
*)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaResetUndefinedCustomCsrFocused.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessExactBoardResetCustomCsrSourceFetch
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma BareFetch
  SailMacro SailMacroOutcome SailRunDeterminism SailPhysicalBus SailScalarPhysicalBus
  SailBoardInputs ScalarAccessPmpSlot16CertifiedSchedule ScalarAccessPmpSlot16CertifiedRound ScalarAccessPmpSlot16
  ScalarAccessPmpSlot16Trace BoundaryOutcomeAgreement.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_custom_csr_paired_focused `{FloatOps} ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let i := sail_board_macro_input 0x80000000 sys 0 false in
  let txns := fetch32_txns ram (hart_pc h) in
  let code := exception_code ExcIllegalInstr in
  let tval := zext64 scalar_reset_custom_csr_raw in
  ram_word32 ram (hart_pc h) = scalar_reset_custom_csr_raw ->
  scalar_pmp_slot16_round_safe 0x80000000 i s mem /\
  exists filled final trace,
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) (board_to_platform_cfg board 0)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h
      (HTrap false code tval, HBus txns)
      (apply_trap (set_icache (set_tlb h (hart_tlb h)) filled) false code tval) /\
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem false final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      0 false s mem false trace (HTrap false code tval) /\
    Forall scalar_pmp_slot16_event_safe trace /\
    scalar_pmp_slot16_not_tor_locked final.
Proof.
  intros board sys h s mem i txns code tval Hword.
  assert (Hword_focused :
      ram_word32 ram (hart_pc h) = scalar_reset_undefined_custom_csr_word_focused).
  { rewrite scalar_reset_undefined_custom_csr_word_focused_bits.
    unfold scalar_reset_custom_csr_raw in Hword. exact Hword. }
  destruct (scalar_exact_board_reset_custom_csr_source_fetch_step
      ram disk sectors Hword)
    as (filled & tf & Hsource_fetch & _Hsail_fetch & Hsource_step).
  destruct (scalar_exact_board_reset_undefined_custom_csr_focused
      ram disk sectors Hword_focused)
    as (Hcertificate & (final & trace & Hmacro & Houtcome)).
  assert (Hraw_eq : scalar_reset_undefined_custom_csr_word_focused = scalar_reset_custom_csr_raw).
  { rewrite scalar_reset_undefined_custom_csr_word_focused_bits.
    unfold scalar_reset_custom_csr_raw. reflexivity. }
  rewrite Hraw_eq in Houtcome.
  pose proof (scalar_pmp_slot16_certified_reset_round_preserves_guard
      0x80000000 i mem false final mem trace Hmacro Hcertificate)
    as (Hsafe_trace & Hfinal_guard).
  split; [exact Hcertificate|].
  exists filled, final, trace.
  exact (conj Hsource_step
    (conj Hmacro (conj Houtcome (conj Hsafe_trace Hfinal_guard)))).
Qed.

(** The focused cold-reset witness fixes the observed label for every other
    actual Sail macro run from the same reset state, allowing any exit-wait
    input and final memory in the rerun. *)
Corollary scalar_exact_board_reset_custom_csr_paired_focused_outcome_unique
    `{FloatOps} ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  ram_word32 ram (hart_pc scalar_board_reset_hart) = scalar_reset_custom_csr_raw ->
  forall waiting' final' mem' trace' outcome',
    sail_macro_step (sail_scalar_physical_effects board) 0 false (fun _ => true)
      s mem waiting' final' mem' trace' ->
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      0 false s mem waiting' trace' outcome' ->
    outcome' = HTrap false (exception_code ExcIllegalInstr)
      (zext64 scalar_reset_custom_csr_raw).
Proof.
  intros board sys s mem Hword waiting' final' mem' trace' outcome' Hother Hother_label.
  destruct (scalar_exact_board_reset_custom_csr_paired_focused ram disk sectors Hword)
    as (_ & filled & final & trace & _Hsource & Hrun & Hlabel & _Hsafe & _Hguard).
  destruct (sail_macro_step_deterministic (sail_scalar_physical_effects board)
    0 false (fun _ => true) s mem waiting' final' mem' trace'
    false final mem trace Hother Hrun) as (-> & -> & -> & ->).
  eapply sail_macro_hart_outcome_unique; eassumption.
Qed.
