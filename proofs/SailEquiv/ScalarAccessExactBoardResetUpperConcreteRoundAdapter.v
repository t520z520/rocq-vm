(** Concrete U-type adapter for the reset mixed-control-flow provider.
    Supports both word-aligned and split halfword fetches. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast Hart CSR Decode FloatOps PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessExactBoardResetIntegerBranchComputePureLean
  ScalarAccessExactBoardResetBranchComputeRoundInterface
  ScalarAccessExactBoardBareUpperAlignedRound
  ScalarAccessExactBoardBareUpperResidueTwoRound
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaBoundary
  ScalarAccessSourceAlignedUpperRetireFields
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessSourceBoardMacro
  ScalarAccessSourceRamTrace SailBridge SailPhysicalBus SailScalarPhysicalBus
  UpperBranchComposition DecodeEquiv_Upper ExecEquiv_Upper BareFetch RamChunks JumpAlignment
  IrqEquivTimerProfile SailMacro SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessExactBoardResetRegisterSuccessorFetch ScalarAccessBoardClockSchedule
  ScalarAccessBoardControls.
Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reset_upper_concrete_round_at `{FloatOps}
    initial_ram disk sectors sys h s n kind uimm rd :
  reset_branch_compute_family_round_at initial_ram disk sectors sys h s n
    (ResetComputeUpper kind uimm rd).
Proof.
  unfold reset_branch_compute_family_round_at.
  intros Hinv Hready Hhead.
  destruct Hready as (Hwait & Hpriv & Hmie & Hlegal).
  cbn [reset_branch_compute_head] in Hhead.
  destruct Hhead as (Hraw & Hgeometry).
  set (op := reset_compute_upper_opcode kind).
  assert (Hdecode : decode32 (ram_word32 (sys_ram sys) (hart_pc h)) =
      Some (vm_upper op rd (upper_imm uimm))).
  { unfold op. rewrite Hraw. apply vm_decode_upper. }
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs reset_adapter_board sys 0)
      (clint_mtime (sys_clint sys)) = None).
  { rewrite Hpriv. apply scalar_source_select_pending_none_mie_zero. exact Hmie. }
  assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false).
  { rewrite Hpriv. reflexivity. }
  pose proof Hinv as Hinv0.
  destruct Hinv as (_ & _ & Hboundary).
  assert (HC : sail_misa_c_enabled s).
  { unfold sail_misa_c_enabled.
    change (Sail._get_Misa_C (ST.register_lookup sail_r_misa s) = Z_to_bv 1 1).
    rewrite (scalar_exact_board_boundary_misa _ _ _ _ Hboundary).
    apply bv_eq. vm_compute. reflexivity. }
  set (h' := reset_branch_compute_next_hart (sys_ram sys) h
    (ResetComputeUpper kind uimm rd)).
  set (sys' := scalar_source_board_tick
    (scalar_source_board h' sys (sys_ram sys))).
  assert (Hupper_round :
      exists final trace,
        hart_labeled_macro_step translate_addr_direct
          (board_to_platform_cfg reset_adapter_board 0)
          (derive_irqs reset_adapter_board sys 0)
          (clint_mtime (sys_clint sys))
          (ram_bus_step (vb_ram_base reset_adapter_board)
            (vb_ram_size reset_adapter_board)) h (sys_ram sys)
          (mkHartMacroObservation HRetired
            [ram_read_txn (sys_ram sys) RFetch (hart_pc h, W2);
             ram_read_txn (sys_ram sys) RFetch (bv_add_Z (hart_pc h) 2, W2)])
          h' (sys_ram sys) /\
        sail_macro_step (sail_scalar_physical_effects reset_adapter_board) n
          false (fun _ => true) s (reset_adapter_memory sys) false final
          (reset_adapter_memory sys) trace /\
        sail_macro_observes_hart_outcome
          (sail_scalar_physical_effects reset_adapter_board) n false s
          (reset_adapter_memory sys) false trace HRetired /\
        scalar_board_clocked_macro_execution reset_adapter_board n sys h s
          sys' h' final /\
        scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final /\
        R_scalar_exact_board_boundary 0x80000000 sys' h' final /\
        sys_ram sys' = sys_ram sys /\ scalar_board_controls_preserved s final).
  { destruct Hgeometry as [Haligned | Hsplit].
    - destruct Haligned as (Hrem & Hrange & Hpmp).
      assert (Hpmp_h : pmp_check (csr_pmp (hart_csr h)) (hart_priv h)
          (hart_pc h) W4 AccFetch = true).
      { exact (eq_ind_r (fun priv => pmp_check (csr_pmp (hart_csr h))
          priv (hart_pc h) W4 AccFetch = true) Hpmp Hpriv). }
      pose proof (scalar_exact_board_bare_aligned_upper_round
        initial_ram disk sectors sys h s n op uimm rd Hinv0 Hwait Hnone Hpriv
        Hbare Hlegal Hrem Hrange Hpmp_h Hraw Hdecode) as Hround.
      cbv zeta in Hround.
      exact Hround.
    - destruct Hsplit as (Hrem & Hrange_lo & Hrange_hi & Hpmp_lo & Hpmp_hi).
      assert (Hbase : is_compressed (ram_half (sys_ram sys) (hart_pc h)) = false).
      { apply ram_word32_not_compressed. rewrite Hraw. apply encode_upper_low_two. }
      pose proof (scalar_exact_board_bare_residue_two_upper_round
        initial_ram disk sectors sys h s n op uimm rd Hinv0 Hwait Hnone Hpriv
        Hbare Hlegal Hrem Hbase Hrange_lo Hrange_hi Hpmp_lo Hpmp_hi HC
        Hraw Hdecode) as Hround.
      cbv zeta in Hround.
      exact Hround. }
  destruct Hupper_round as
    (final & trace & Hlabel & Hrun & Hobserved & Hclock & Hinv' & Hboundary' &
      Hram & Hcontrols).
  assert (Hfields : hart_pc h' = bv_add_Z (hart_pc h) 4 /\
      hart_wait h' = hart_wait h /\ hart_priv h' = hart_priv h /\
      csr_pmp (hart_csr h') = csr_pmp (hart_csr h) /\
      csr_mie (hart_csr h') = csr_mie (hart_csr h)).
  { unfold h'. cbn [reset_branch_compute_next_hart].
    eapply scalar_source_aligned_upper_retire_fields. }
  destruct Hfields as (Hpc & Hwait' & Hpriv' & Hpmp & Hmie').
  assert (Hready' : reset_branch_compute_ready h').
  { unfold reset_branch_compute_ready. repeat split.
    - rewrite Hwait'. exact Hwait.
    - rewrite Hpriv'. exact Hpriv.
    - rewrite Hmie'. exact Hmie.
    - rewrite Hpmp. exact Hlegal. }
  assert (Hmem : reset_adapter_memory sys' = reset_adapter_memory sys)
    by reflexivity.
  exists sys', final, trace,
    (mkHartMacroObservation HRetired
      [ram_read_txn (sys_ram sys) RFetch (hart_pc h, W2);
       ram_read_txn (sys_ram sys) RFetch (bv_add_Z (hart_pc h) 2, W2)]).
  split; [cbn [reset_branch_compute_next_pc]; exact Hpc|].
  split; [exact Hpmp|]. split; [exact Hready'|].
  split; [exact Hram|]. split; [exact Hmem|]. split.
  - change (scalar_exact_board_ram_outcome_round initial_ram disk sectors
      (reset_adapter_input sys n) sys h s false sys' h' final trace
      (mkHartMacroObservation HRetired
        [ram_read_txn (sys_ram sys) RFetch (hart_pc h, W2);
         ram_read_txn (sys_ram sys) RFetch (bv_add_Z (hart_pc h) 2, W2)])).
    constructor; [exact Hlabel|exact Hobserved|exact Hclock|exact Hinv'|exact Hcontrols].
  - change (sail_macro_step (sail_scalar_physical_effects reset_adapter_board)
      n false (fun _ => true) s (reset_adapter_memory sys) false final
      (reset_adapter_memory sys') trace).
    rewrite Hmem. exact Hrun.
Qed.
