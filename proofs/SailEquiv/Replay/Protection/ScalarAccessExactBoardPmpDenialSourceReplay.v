(** * Source replay and trap CSR values for an actual denied PMP instruction *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro MacroSchedule
  ClockBridge PCBridge BareFetch BoardMmioTrace SeqMacroOutcome ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaObservedFetchOnlyMatchers ScalarAccessBoardExactPmaFetchOnlyReplay
  ScalarAccessExactBoardPmpTorFetchOnlyPhases ScalarAccessExactBoardPmpDenialFullCsrs
  ScalarAccessExactBoardPmpDenialSourceCsrs ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase
  ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_replay_privilege_denied_pmp_source_csrs
    `{FloatOps} (initial_ram : RamState) (disk : gmap Z byte) sectors
    i sys h s waiting final memf trace :
  let mem := ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory sys in
  let cause := exception_code ExcIllegalInstr in
  let delegated := (negb (bool_decide (hart_priv h = PrivM)) &&
    bv_bit (csr_medeleg (hart_csr h)) (Z.to_N cause))%bool in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  scalar_pmm_disabled s PrivM ->
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  scalar_exact_board_privilege_denied_pmp_bare_round_phases i s mem ->
  sail_macro_step ScalarAccessExactBoardPmpDenialFullCsrs.handle
    (input_step_no i) (input_exit_wait i) (input_tick i) s mem waiting final memf trace ->
  exists sysf hf observation,
    memf = ScalarAccessBoardExactPmaFetchOnlyReplay.board_memory sysf /\
    scalar_exact_board_ram_outcome_round initial_ram disk sectors
      i sys h s waiting sysf hf final trace observation /\
    board_mmio_trace (sail_rva20s64_board_config 0x80000000)
      (macro_bus_trace observation) = [] /\
    Forall scalar_pmp_slot16_event_safe trace /\
    scalar_exact_board_pmp_denial_trap_csrs s mem final /\
    waiting = false /\ sys_ram sysf = sys_ram sys /\
  csr_minstret (hart_csr hf) = csr_minstret (hart_csr h) /\
  hart_pc hf = sail_pc final /\
  exists raw,
    ram_word32 (sys_ram sys) (hart_pc h) = raw /\
    (delegated = false ->
      hart_priv hf = PrivM /\ csr_mepc (hart_csr hf) = hart_pc h /\
      csr_mcause (hart_csr hf) = Z_to_bv 64 cause /\ csr_mtval (hart_csr hf) = zext64 raw) /\
    (delegated = true ->
      hart_priv hf = PrivS /\ csr_sepc (hart_csr hf) = hart_pc h /\
      csr_scause (hart_csr hf) = Z_to_bv 64 cause /\ csr_stval (hart_csr hf) = zext64 raw).
Proof.
  intros mem cause delegated Hinvariant Hpmm Hexit Htick Hphases Hrun.
  pose proof (scalar_exact_board_denied_pmp_fetch_only_input i s mem Hexit Htick Hphases)
    as Hadmit.
  destruct (scalar_exact_board_observed_illegal_priv_pmp_fetch_only_matcher
    initial_ram disk sectors i sys h s waiting final memf trace Hinvariant Hpmm Hadmit Hrun)
    as (sysf & hf & observation & Hmem & Hround & Hno_mmio).
  exists sysf, hf, observation. split; [exact Hmem|].
  split; [exact Hround|]. split; [exact Hno_mmio|].
  destruct (scalar_exact_board_privilege_denied_pmp_phases_supply_certificate
    initial_ram disk sectors i s mem Hexit Htick Hphases) as (_ & Hsafe).
  split; [exact (Hsafe waiting final memf trace Hrun)|].
  destruct (scalar_exact_board_privilege_denied_pmp_actual_trap_details
    i s mem waiting final memf trace Htick Hphases Hrun) as (_ & _ & _ & Hsail_csrs).
  split; [exact Hsail_csrs|].
  destruct Hinvariant as (_ & _ & Hboundary).
  destruct Hround as [_ _ _ (_ & _ & Hboundaryf) _].
  rewrite Hmem in Hrun.
  exact (scalar_exact_board_related_pmp_denial_trap_csrs
    i sys h s sysf hf final waiting trace Htick Hphases Hrun Hboundary Hboundaryf).
Qed.
