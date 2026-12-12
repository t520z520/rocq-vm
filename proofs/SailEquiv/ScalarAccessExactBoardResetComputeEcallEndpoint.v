(** Concrete compute-prefix boundary followed by the exact ECALL round,
    including the architectural endpoint projections. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Hart CSR FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  SeqMacroOutcome ScalarAccessBoardInitialBare ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPma
  Sv39EquivPmpScan
  ScalarAccessExactBoardResetEcallMatchedFetchProvider
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessExactBoardResetIntegerBranchComputePureLean
  ScalarAccessExactBoardEcallTypedRound ScalarAccessSourceRoutedEbreakClassifier.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessExactBoardResetComputeEcallSuffix
  ScalarAccessExactBoardResetBranchComputeFoldEcall
  ScalarAccessExactBoardResetBranchComputeFoldStatus
  ScalarAccessBoardExactPmaReachableDataProfile.
Import ListNotations.

Local Notation reset_board := (sail_rva20s64_board_config 0x80000000).
Local Definition reset_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition reset_ecall_input (sys : SysState) (n : Z) : macro_input :=
  {| input_irqs := derive_irqs reset_board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := n;
     input_exit_wait := false; input_tick := fun _ => true |}.

Section EcallEndpoint.
Context `{FO : FloatOps}.

Theorem scalar_exact_board_reset_compute_ecall_suffix_endpoint
    (ram : RamState) (disk : gmap Z byte) (sectors : Z)
    (sysmid : SysState) (hmid : HartState) (smid : ST.regstate)
    (steps : list reset_branch_compute_step)
    (Hinv : scalar_exact_board_fetch_fault_invariant
      ram disk sectors sysmid hmid smid)
    (Hmem : reset_memory sysmid = reset_memory
      (scalar_board_reset_sys 0x80000000 ram disk sectors))
    (Hfold : hmid = fold_left (reset_branch_compute_next_hart ram) steps
      scalar_board_reset_hart)
    (Hhead : scalar_exact_board_reset_ecall_fetch_head
      ram (csr_pmp (hart_csr hmid)) (hart_pc hmid))
    (Hhalf : is_aligned (hart_pc hmid) W2 = true)
    (Hwait : hart_wait hmid = false)
    (Hpriv : hart_priv hmid = PrivM)
    (Hmie : csr_mie (hart_csr hmid) = Z_to_bv 64 0)
    (Hepc : legalize_epc (hart_pc hmid) = hart_pc hmid) :
  exists input boundary observation sysf hf,
    scalar_exact_board_ram_outcome_schedule ram disk sectors
      sysmid hmid smid [input] [boundary] [observation] sysf hf /\
    hart_pc hf = Z_to_bv 64 0 /\
    csr_mepc (hart_csr hf) = hart_pc hmid /\
    csr_mcause (hart_csr hf) = Z_to_bv 64 11 /\
    csr_mtval (hart_csr hf) = Z_to_bv 64 0.
Proof.
  pose proof Hinv as (Hreach & _ & Hboundary).
  pose proof (reset_branch_compute_fold_wait_priv ram steps
    scalar_board_reset_hart) as (_ & Hprivfold).
  assert (Hprivfold' : hart_priv
      (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart) = PrivM).
  { rewrite Hprivfold. reflexivity. }
  assert (Hready0 : reset_branch_compute_ready scalar_board_reset_hart).
  { unfold reset_branch_compute_ready.
    refine (conj eq_refl (conj eq_refl (conj eq_refl _))).
    apply sv39_pmp_addresses_legal_init. }
  pose proof (reset_branch_compute_fold_ready ram steps scalar_board_reset_hart
    Hready0) as Hready_fold.
  assert (Hready : reset_branch_compute_ready hmid).
  { rewrite Hfold. exact Hready_fold. }
  pose proof Hready as Hready_parts.
  destruct Hready_parts as (Hreadywait & Hreadypriv & HreadyMie & _).
  destruct (scalar_exact_board_reachable_data_profile
    ram disk sectors sysmid hmid smid Hreach Hboundary)
    as (_ & _ & _ & _ & _ & _ & HprofileSd & Hbits & _ & _).
  assert (Hram : sys_ram sysmid = ram).
  { pose proof (f_equal sail_main_ram Hmem) as Hram_eq.
    change (sys_ram sysmid = ram) in Hram_eq. exact Hram_eq. }
  assert (Hhead_mid : scalar_exact_board_reset_ecall_fetch_head
      (sys_ram sysmid) (csr_pmp (hart_csr hmid)) (hart_pc hmid)).
  { rewrite Hram. exact Hhead. }
  destruct (scalar_exact_board_reset_ecall_matched_fetch_provider
    ram disk sectors sysmid hmid smid (Z.of_nat (length steps))
    Hinv Hready Hhead_mid) as (txns & tlb & ic & fetched & tf & Hmatch
      & Hsafe & Hnone).
  assert (Hmachine :
      (let delegated := (negb (bool_decide (hart_priv hmid = PrivM)) &&
        bv_bit (csr_medeleg (hart_csr hmid))
          (Z.to_N (exception_code (scalar_source_ecall_exception hmid))))%bool in
       delegated = false ->
       bv_bit (csr_mstatus (hart_csr hmid)) 39 = false /\
       bv_bit (csr_mstatus (hart_csr hmid)) 38 = false)).
  { rewrite Hpriv. cbn. intros _. exact Hbits. }
  assert (Hvec :
      (let delegated := (negb (bool_decide (hart_priv hmid = PrivM)) &&
        bv_bit (csr_medeleg (hart_csr hmid))
          (Z.to_N (exception_code (scalar_source_ecall_exception hmid))))%bool in
       let vec := if delegated then csr_stvec (hart_csr hmid)
                  else csr_mtvec (hart_csr hmid) in
       bv_extract 0 2 vec = Z_to_bv 2 0 \/
       bv_extract 0 2 vec = Z_to_bv 2 1)).
  { pose proof (scalar_exact_board_reachable_data_profile
      ram disk sectors sysmid hmid smid Hreach Hboundary) as Hprofile.
    destruct Hprofile as (_ & _ & _ & _ & _ & _ & _ & _ & Hvec0 & _).
    pose proof (Hvec0 (exception_code (scalar_source_ecall_exception hmid)))
      as HvecCause.
    rewrite Hpriv in HvecCause. cbn in HvecCause.
    rewrite Hpriv. exact HvecCause. }
  destruct (scalar_exact_board_ecall_typed_ram_round
    ram disk sectors sysmid hmid smid (Z.of_nat (length steps))
    txns tlb ic fetched tf Hinv Hwait Hnone Hepc HprofileSd Hmachine Hvec
    Hmatch Hsafe) as (sysf & hf & final & trace & observation & Hhart
      & _ & Hobservation & Hround & Hrun).
  set (input := reset_ecall_input sysmid (Z.of_nat (length steps))).
  set (boundary := (false, final, reset_memory sysf, trace)).
  set (tail_observation := mkHartMacroObservation
    (HTrap false (exception_code (scalar_source_ecall_exception hmid))
      (Z_to_bv 64 0)) txns).
  assert (Hround' : scalar_exact_board_ram_outcome_round ram disk sectors
    input sysmid hmid smid false sysf hf final trace tail_observation).
  { rewrite Hobservation in Hround.
    change (scalar_exact_board_ram_outcome_round ram disk sectors
      (reset_ecall_input sysmid (Z.of_nat (length steps))) sysmid hmid smid
      false sysf hf final trace tail_observation) in Hround.
    unfold input. exact Hround. }
  assert (Hend :
    hart_pc hf = Z_to_bv 64 0 /\
    csr_mepc (hart_csr hf) = hart_pc hmid /\
    csr_mcause (hart_csr hf) = Z_to_bv 64 11 /\
    csr_mtval (hart_csr hf) = Z_to_bv 64 0).
  { rewrite Hhart.
    unfold scalar_source_ecall_exception. rewrite Hpriv.
    assert (Hhalf_fold : is_aligned
        (hart_pc (fold_left (reset_branch_compute_next_hart ram) steps
          scalar_board_reset_hart)) W2 = true).
    { rewrite <- Hfold. exact Hhalf. }
    pose proof (scalar_reset_branch_compute_ecall_terminal
      ram steps tlb ic Hprivfold' Hhalf_fold) as Hterminal.
    rewrite <- Hfold in Hterminal. exact Hterminal. }
  exists input, boundary, tail_observation, sysf, hf.
  split.
  - unfold input, boundary.
    econstructor; [exact Hrun|exact Hround'|constructor].
  - exact Hend.
Qed.

End EcallEndpoint.
