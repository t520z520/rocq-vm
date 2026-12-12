(** Focused RVC adapter from the checked exact matched round to the PureLean
    control-flow round contract. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast Hart CSR Decode FloatOps PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessExactBoardResetBranchComputeRoundInterface
  ScalarAccessExactBoardResetIntegerBranchComputePureLean
  ScalarAccessExactBoardBareColdAlignedRvcMatchedRound
  ScalarAccessExactBoardBareRvcRamProgram
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessSourceBoardMacro
  ScalarAccessSourceRamTrace SailBridge SailPhysicalBus SailScalarPhysicalBus
  BareFetch RamChunks RvcBaseHalfwordFamilies SailMacro SeqMacroOutcome
  ScalarAccessExactBoardResetRegisterSuccessorFetch.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_rvc_concrete_round_at `{FloatOps}
    initial_ram disk sectors sys h s n insn body rd :
  reset_branch_compute_family_round_at initial_ram disk sectors sys h s n
    (ResetComputeRvc insn body rd).
Proof.
  unfold reset_branch_compute_family_round_at.
  intros Hinv Hready Hhead.
  destruct Hready as (Hwait & Hpriv & Hmie & Hlegal).
  cbn [reset_branch_compute_head] in Hhead.
  destruct Hhead as (Hencoding & Hchecks).
  unfold ScalarAccessExactBoardResetIntegerBranchComputePureLean.reset_branch_compute_rvc_fetch_ok
    in Hchecks.
  rewrite <- Hpriv in Hchecks.
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs reset_adapter_board sys 0) (clint_mtime (sys_clint sys)) = None).
  { rewrite Hpriv. apply scalar_source_select_pending_none_mie_zero. exact Hmie. }
  assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false).
  { rewrite Hpriv. reflexivity. }
  pose proof (scalar_exact_board_rvc_matched_round_from_either_bare_fetch
      initial_ram disk sectors sys h s n insn body rd Hinv Hwait Hnone Hpriv
      Hencoding Hbare Hlegal Hchecks) as Hround.
  cbv zeta in Hround.
  destruct Hround as (final & trace & Hlabel & Hrun & Hobserved & Hclock
    & Hinv' & Hram' & Hcontrols & Hpriv').
  set (h' := reset_branch_compute_next_hart (sys_ram sys) h
      (ResetComputeRvc insn body rd)).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  assert (Hfields : hart_pc h' = bv_add_Z (hart_pc h) 2 /\
      hart_wait h' = hart_wait h /\ hart_priv h' = hart_priv h /\
      csr_pmp (hart_csr h') = csr_pmp (hart_csr h) /\
      csr_mie (hart_csr h') = csr_mie (hart_csr h)).
  { unfold h'.
    pose proof (scalar_bare_rvc_ram_next_fields (sys_ram sys) h body rd) as Hnext.
    cbv zeta in Hnext. exact Hnext. }
  destruct Hfields as (Hpc & Hwait' & Hpriv'' & Hpmp & Hmie').
  assert (Hready' : reset_branch_compute_ready h').
  { unfold reset_branch_compute_ready. repeat split.
    - rewrite Hwait'. exact Hwait.
    - rewrite Hpriv''. exact Hpriv.
    - rewrite Hmie'. exact Hmie.
    - rewrite Hpmp. exact Hlegal. }
  assert (Hmem : reset_adapter_memory sys' = reset_adapter_memory sys) by reflexivity.
  exists sys', final, trace,
    (mkHartMacroObservation HRetired [ram_read_txn (sys_ram sys) RFetch
      (hart_pc h, W2)]).
  split; [cbn [reset_branch_compute_next_pc]; exact Hpc|].
  split; [exact Hpmp|]. split; [exact Hready'|].
  split; [exact Hram'|]. split; [exact Hmem|]. split.
  - change (scalar_exact_board_ram_outcome_round initial_ram disk sectors
      (reset_adapter_input sys n) sys h s false sys' h' final trace
      (mkHartMacroObservation HRetired [ram_read_txn (sys_ram sys) RFetch
        (hart_pc h, W2)] )).
    constructor; [exact Hlabel|exact Hobserved|exact Hclock|exact Hinv'|exact Hcontrols].
  - change (sail_macro_step (sail_scalar_physical_effects reset_adapter_board) n false
      (fun _ => true) s (reset_adapter_memory sys) false final (reset_adapter_memory sys') trace).
    rewrite Hmem. exact Hrun.
Qed.
