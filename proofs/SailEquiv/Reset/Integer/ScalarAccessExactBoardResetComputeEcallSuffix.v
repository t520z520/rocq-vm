(** Cold-reset mixed compute prefix followed by an exact-board typed ECALL.
    The ECALL fetch match is the explicit endpoint seam; all reset-derived
    privilege, interrupt, EPC, SD, and trap-vector facts are recovered from
    the prefix invariant and the concrete compute fold. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Hart CSR FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From SailStdpp Require Import Values.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessExactBoardResetIntegerBranchComputePureLean
  ScalarAccessExactBoardResetBranchComputeRoundInterface
  ScalarAccessExactBoardResetBranchComputeClosed
  ScalarAccessExactBoardResetBranchComputeFoldStatus
  ScalarAccessExactBoardResetBranchComputeAppendTypedSuffix
  ScalarAccessExactBoardResetBranchComputeRoundDispatcher
  ScalarAccessExactBoardResetRvcConcreteRoundAdapter
  ScalarAccessExactBoardResetUpperConcreteRoundAdapter
  ScalarAccessExactBoardResetBranchComputeBaseAluAdapter
  ScalarAccessExactBoardResetBranchComputeBranchAdapter
  ScalarAccessExactBoardEcallTypedRound
  ScalarAccessExactBoardEcallMatchedCore
  ScalarAccessSourceRoutedEbreakClassifier
  ScalarAccessExactBoardResetEcallMatchedFetchProvider
  ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  ScalarAccessBoardExactPmaRamOutcomeSailSchedule
  ScalarAccessBoardExactPmaRamOutcomeRelaxedTrace
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPma
  Sv39EquivPmpScan
  ScalarAccessBoardInitialBare SailBridge SailPhysicalBus
  SailScalarPhysicalBus SailMacro RamWriteAdapter MacroSchedule
  BoardMmioTrace SeqMacroOutcome.
Import ListNotations.
Open Scope Z_scope.

Local Notation reset_sys := (scalar_board_reset_sys 0x80000000).
Local Notation reset_board := (sail_rva20s64_board_config 0x80000000).
Local Notation reset_sail_state :=
  (scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000)).
Local Definition reset_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition reset_ecall_input (sys : SysState) (n : Z) : macro_input :=
  {| input_irqs := derive_irqs reset_board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := n;
     input_exit_wait := false; input_tick := fun _ => true |}.

Definition scalar_exact_board_reset_branch_compute_concrete_rounds
    `{FO : FloatOps} (ram : RamState) (disk : gmap Z byte) (sectors : Z) :=
  @scalar_exact_board_reset_branch_compute_round_dispatcher
    FO ram disk sectors
    (scalar_exact_board_reset_rvc_concrete_round_at ram disk sectors)
    (scalar_exact_board_reset_upper_concrete_round_at ram disk sectors)
    (scalar_exact_board_reset_basealu_forward_round_at ram disk sectors)
    (scalar_exact_board_reset_branch_compute_branch_round_at ram disk sectors).

Definition scalar_exact_board_reset_compute_ecall_result
    `{FloatOps} (ram : RamState) (disk : gmap Z byte) (sectors : Z)
    (inputs : list macro_input) (boundaries : list (bool * ST.regstate * SailPhysicalMemory * list SailEvent))
    (observations : list HartMacroObservation) (sysf : SysState) (hf : HartState) : Prop :=
  scalar_exact_board_ram_outcome_schedule ram disk sectors
    (reset_sys ram disk sectors) scalar_board_reset_hart reset_sail_state
    inputs boundaries observations sysf hf /\
  sail_macro_schedule (sail_scalar_physical_effects reset_board)
    (fun _ _ _ => True) reset_sail_state
    (reset_memory (reset_sys ram disk sectors)) inputs boundaries
    (scalar_ram_outcome_last_state reset_sail_state boundaries)
    (reset_memory sysf) /\
  (forall admissible sail_boundaries sailf memf,
    sail_macro_schedule (sail_scalar_physical_effects reset_board)
      admissible reset_sail_state (reset_memory (reset_sys ram disk sectors))
      inputs sail_boundaries sailf memf ->
    sail_boundaries = boundaries /\
    sailf = scalar_ram_outcome_last_state reset_sail_state boundaries /\
    memf = reset_memory sysf /\
    scalar_exact_board_ram_relaxed_trace_schedule
      (reset_sys ram disk sectors) scalar_board_reset_hart
      (map (fun observation =>
        (observation, board_mmio_trace reset_board (macro_bus_trace observation)))
        observations) sysf hf).

Theorem scalar_exact_board_reset_concrete_compute_then_ecall
    `{FO : FloatOps} (ram : RamState) (disk : gmap Z byte) (sectors : Z)
    (steps : list reset_branch_compute_step)
    (Hcert : reset_branch_compute_encoding_certificate
      ram scalar_board_reset_hart steps)
    (Hhead : scalar_exact_board_reset_ecall_fetch_head ram
      (csr_pmp (hart_csr
        (fold_left (reset_branch_compute_next_hart ram) steps scalar_board_reset_hart)))
      (hart_pc
        (fold_left (reset_branch_compute_next_hart ram) steps scalar_board_reset_hart))) :
  exists inputs boundaries observations sysf hf,
    scalar_exact_board_reset_compute_ecall_result
      ram disk sectors inputs boundaries observations sysf hf.
Proof.
  intros.
  eapply scalar_exact_board_reset_branch_compute_append_typed_suffix.
  - exact (scalar_exact_board_reset_branch_compute_concrete_rounds
      ram disk sectors).
  - exact Hcert.
  - intros prefix_inputs prefix_boundaries prefix_observations sysmid hmid smid
      Hprefix Hlength Hlast Hinv Hmem Hfold.
    pose proof Hinv as (Hreach & _ & Hboundary).
    assert (Hready0 : reset_branch_compute_ready scalar_board_reset_hart).
    { unfold reset_branch_compute_ready.
      refine (conj eq_refl (conj eq_refl (conj eq_refl _))).
      apply sv39_pmp_addresses_legal_init. }
    pose proof (reset_branch_compute_fold_ready ram steps scalar_board_reset_hart
      Hready0) as Hready_fold.
    assert (Hready : reset_branch_compute_ready hmid).
    { rewrite Hfold. exact Hready_fold. }
    pose proof Hready as Hready_parts.
    destruct Hready_parts as (Hwait & Hpriv & Hmie & _).
    destruct (scalar_exact_board_reachable_data_profile
      ram disk sectors sysmid hmid smid Hreach Hboundary)
      as (_ & _ & _ & _ & _ & Hepc & Hsd & Hbits & Hvec & _).
    assert (Hram : sys_ram sysmid = ram).
    { pose proof (f_equal sail_main_ram Hmem) as Hram_eq.
      change (sys_ram sysmid = ram) in Hram_eq. exact Hram_eq. }
    assert (Hhead_mid : scalar_exact_board_reset_ecall_fetch_head
        (sys_ram sysmid) (csr_pmp (hart_csr hmid)) (hart_pc hmid)).
    { rewrite Hram, Hfold. exact Hhead. }
    destruct (scalar_exact_board_reset_ecall_matched_fetch_provider
      ram disk sectors sysmid hmid smid (Z.of_nat (length steps))
      Hinv Hready Hhead_mid)
      as (txns & tlb & ic & fetched & tf & Hmatch & Hsafe & Hnone).
    assert (Hmachine :
      (let delegated := (negb (bool_decide (hart_priv hmid = PrivM)) &&
        bv_bit (csr_medeleg (hart_csr hmid))
          (Z.to_N (exception_code (scalar_source_ecall_exception hmid))))%bool in
       delegated = false ->
       bv_bit (csr_mstatus (hart_csr hmid)) 39 = false /\
       bv_bit (csr_mstatus (hart_csr hmid)) 38 = false)).
    { rewrite Hpriv. cbn. intros _. exact Hbits. }
    assert (Hvec_ecall :
      (let delegated := (negb (bool_decide (hart_priv hmid = PrivM)) &&
        bv_bit (csr_medeleg (hart_csr hmid))
          (Z.to_N (exception_code (scalar_source_ecall_exception hmid))))%bool in
       let vec := if delegated then csr_stvec (hart_csr hmid)
                  else csr_mtvec (hart_csr hmid) in
       bv_extract 0 2 vec = Z_to_bv 2 0 \/
       bv_extract 0 2 vec = Z_to_bv 2 1)).
    { pose proof (Hvec (exception_code (scalar_source_ecall_exception hmid)))
        as Hvec_cause.
      rewrite Hpriv in Hvec_cause. cbn in Hvec_cause.
      rewrite Hpriv. exact Hvec_cause. }
    destruct (scalar_exact_board_ecall_typed_ram_round
      ram disk sectors sysmid hmid smid (Z.of_nat (length steps))
      txns tlb ic fetched tf Hinv Hwait Hnone Hepc Hsd Hmachine Hvec_ecall
      Hmatch Hsafe)
      as (sysf & hf & final & trace & observation & Hhart & _ & Hobservation
        & Hround & Hrun).
    set (tail_input := reset_ecall_input sysmid (Z.of_nat (length steps))).
    set (tail_boundary := (false, final, reset_memory sysf, trace)).
    set (tail_observation := mkHartMacroObservation
      (HTrap false (exception_code (scalar_source_ecall_exception hmid))
        (Z_to_bv 64 0)) txns).
    assert (Hround' : scalar_exact_board_ram_outcome_round ram disk sectors
      tail_input sysmid hmid smid false sysf hf final trace tail_observation).
    { rewrite Hobservation in Hround.
      change (scalar_exact_board_ram_outcome_round ram disk sectors
        (reset_ecall_input sysmid (Z.of_nat (length steps))) sysmid hmid smid
        false sysf hf final trace tail_observation) in Hround.
      exact Hround. }
    exists [tail_input], [tail_boundary], [tail_observation], sysf, hf.
    econstructor; [exact Hrun|exact Hround'|constructor].
Qed.
