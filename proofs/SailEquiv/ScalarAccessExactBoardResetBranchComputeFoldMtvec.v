(** Pure compute/branch folds preserve mtvec, needed to identify the
    concrete vector selected by a later synchronous EBREAK. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions decidable gmap.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart CSR FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetIntegerBranchComputePureLean.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPma.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import RvcAddiComposition DecodedBaseALU.
From RocqVMProofs.SailEquiv Require Import TrapEquivEntry TrapEquivProjection EcallEbreakEquiv.
From RocqVMProofs.SailEquiv Require Import ExecEquiv_Jump.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetConcreteComputeEbreak.
From RocqVMProofs.SailEquiv Require Import BareFetch.
From RocqVMProofs.SailEquiv Require Import EcallEbreakEquiv_ActiveMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSailSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeScheduleAppend.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import MacroSchedule SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardResetBranchComputeFoldStatus.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
Import ListNotations.

Local Notation reset_sys := (scalar_board_reset_sys 0x80000000).
Local Notation reset_sail_state :=
  (scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000)).
Local Definition reset_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section FoldMtvec.
Context `{FloatOps}.

Local Lemma reset_branch_compute_next_mtvec ram h x :
  csr_mtvec (hart_csr (reset_branch_compute_next_hart ram h x)) =
  csr_mtvec (hart_csr h).
Proof.
  destruct x as [insn body rd | kind uimm rd | op rd | op imm12 rs1 rs2].
  all: unfold reset_branch_compute_next_hart.
  all: try unfold ScalarAccessExactBoardResetIntegerBranchComputePureLean.reset_branch_compute_rvc_next.
  all: try unfold ScalarAccessExactBoardResetIntegerBranchComputePureLean.reset_branch_compute_branch_next.
  all: try unfold retire_rvc_body.
  all: try unfold retire_base_alu.
  all: try unfold write_xreg.
  all: cbv beta iota zeta.
  all: try destruct (bool_decide (bv_unsigned rd = 0)).
  all: reflexivity.
Qed.

Lemma reset_branch_compute_fold_mtvec ram steps h :
  csr_mtvec (hart_csr (fold_left (reset_branch_compute_next_hart ram) steps h)) =
  csr_mtvec (hart_csr h).
Proof.
  revert h.
  induction steps as [|x xs IH]; intros h.
  - reflexivity.
  - cbn [fold_left].
    etransitivity.
    + apply IH.
    + apply reset_branch_compute_next_mtvec.
Qed.

Theorem scalar_reset_branch_compute_fold_mtvec_zero ram steps :
  csr_mtvec (hart_csr
    (fold_left (reset_branch_compute_next_hart ram) steps
      scalar_board_reset_hart)) = Z_to_bv 64 0.
Proof.
  rewrite reset_branch_compute_fold_mtvec.
  reflexivity.
Qed.

End FoldMtvec.

(** Terminal synchronous EBREAK entry after the checked pure fold.  The
    alignment side condition records the precise condition under which the
    architectural EPC legalization is the identity. *)
Section FoldEbreakEndpoint.
Context `{FloatOps}.

Lemma scalar_board_legalize_epc_aligned_halfword pc :
  is_aligned pc W2 = true -> legalize_epc pc = pc.
Proof.
  intro Hhalf.
  apply bv_eq.
  unfold legalize_epc.
  rewrite bv_and_unsigned, uns_not1, land_lnot1 by apply bv_unsigned_in_range.
  unfold is_aligned in Hhalf.
  apply bool_decide_eq_true_1 in Hhalf.
  change (bv_unsigned pc mod 2 = 0) in Hhalf.
  assert (Hnonneg : 0 <= bv_unsigned pc) by apply bv_unsigned_in_range.
  assert (Hdiv : bv_unsigned pc = 2 * (bv_unsigned pc / 2)).
  { pose proof (Z.div_mod (bv_unsigned pc) 2 ltac:(lia)) as Hdecomp.
    rewrite Hhalf in Hdecomp. lia. }
  symmetry. exact Hdiv.
Qed.

Theorem scalar_reset_branch_compute_ebreak_terminal ram steps tlb ic
    (Hpriv : hart_priv
      (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart) = PrivM)
    (Hhalf : is_aligned (hart_pc
      (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart)) W2 = true) :
  hart_pc (apply_trap (set_icache
      (set_tlb (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart) tlb) ic)
      false 3 (hart_pc (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart))) = Z_to_bv 64 0 /\
  csr_mepc (hart_csr (apply_trap (set_icache
      (set_tlb (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart) tlb) ic)
      false 3 (hart_pc (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart)))) = hart_pc
      (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart) /\
  csr_mcause (hart_csr (apply_trap (set_icache
      (set_tlb (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart) tlb) ic)
      false 3 (hart_pc (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart)))) = Z_to_bv 64 3 /\
  csr_mtval (hart_csr (apply_trap (set_icache
      (set_tlb (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart) tlb) ic)
      false 3 (hart_pc (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart)))) = hart_pc
      (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart).
Proof.
  set (h := fold_left (reset_branch_compute_next_hart ram) steps
    scalar_board_reset_hart).
  assert (Hepc : legalize_epc (hart_pc h) = hart_pc h).
  { apply scalar_board_legalize_epc_aligned_halfword. exact Hhalf. }
  pose proof (scalar_reset_branch_compute_fold_mtvec_zero ram steps) as Hmtvec.
  set (entry := set_icache (set_tlb h tlb) ic).
  assert (Hentrypriv : hart_priv entry = PrivM).
  { unfold entry. cbn. exact Hpriv. }
  assert (Hentrymtvec : csr_mtvec (hart_csr entry) = Z_to_bv 64 0).
  { unfold entry. cbn. exact Hmtvec. }
  change (hart_pc (apply_trap entry false 3 (hart_pc h)) = Z_to_bv 64 0 /\
    csr_mepc (hart_csr (apply_trap entry false 3 (hart_pc h))) = hart_pc h /\
    csr_mcause (hart_csr (apply_trap entry false 3 (hart_pc h))) = Z_to_bv 64 3 /\
    csr_mtval (hart_csr (apply_trap entry false 3 (hart_pc h))) = hart_pc h).
  rewrite TrapEquivEntry.apply_trap_machine_pc by exact Hentrypriv.
  rewrite Hentrymtvec.
  assert (Hpc : trap_vector_pc (Z_to_bv 64 0) false 3 = Z_to_bv 64 0).
  { apply bv_eq. unfold trap_vector_pc. cbn.
    rewrite bv_and_unsigned, Z.land_0_l. reflexivity. }
  split; [exact Hpc|].
  split.
  - rewrite EcallEbreakEquiv.ebreak_trap_entry_mepc by exact Hentrypriv.
    exact Hepc.
  - split.
    + rewrite EcallEbreakEquiv.ebreak_trap_entry_mcause by exact Hentrypriv.
      reflexivity.
    + rewrite EcallEbreakEquiv.ebreak_trap_entry_mtval by exact Hentrypriv.
      reflexivity.
Qed.

End FoldEbreakEndpoint.

(** Integrated cold-reset compute-to-EBREAK endpoint.  The returned package
    includes the concrete prefix and EBREAK schedules, their final boundary,
    and exact machine CSR projections on both sides. *)
Section ConcreteFoldEbreakEndpoint.
Context `{FloatOps}.

Theorem scalar_exact_board_reset_concrete_compute_ebreak_endpoint
    (ram : RamState) (disk : gmap Z byte) (sectors : Z)
    (steps : list reset_branch_compute_step)
    (Hcert : reset_branch_compute_encoding_certificate
      ram scalar_board_reset_hart steps)
    (Hword : ram_word32 ram (hart_pc
      (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart)) = sync_instruction_word MachineEbreak)
    (Hbase : 0x80000000 <= bv_unsigned (hart_pc
      (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart)))
    (Hbound : bv_unsigned (hart_pc
      (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart)) + 4 <= 0x100000000)
    (Hhalf : is_aligned (hart_pc
      (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart)) W2 = true) :
  exists prefix_inputs prefix_boundaries prefix_observations sysmid hmid smid
      final txns tlb ic trace sysf hf,
    scalar_exact_board_ram_outcome_schedule ram disk sectors
      (reset_sys ram disk sectors) scalar_board_reset_hart reset_sail_state
      prefix_inputs prefix_boundaries prefix_observations sysmid hmid /\
    length prefix_observations = length steps /\
    scalar_exact_board_ram_outcome_schedule ram disk sectors
      sysmid hmid smid
      [ScalarAccessExactBoardEbreakTypedRound.ebreak_input sysmid
        (Z.of_nat (length steps))]
      [(false, final, reset_memory sysf, trace)]
      [mkHartMacroObservation (HTrap false 3 (hart_pc hmid)) txns] sysf hf /\
    hf = apply_trap (set_icache (set_tlb hmid tlb) ic)
      false 3 (hart_pc hmid) /\
    hmid = fold_left (reset_branch_compute_next_hart ram) steps
      scalar_board_reset_hart /\
    scalar_exact_board_fetch_fault_invariant ram disk sectors sysf hf final /\
    scalar_exact_board_ram_outcome_schedule ram disk sectors
      (reset_sys ram disk sectors) scalar_board_reset_hart reset_sail_state
      (prefix_inputs ++
        [ScalarAccessExactBoardEbreakTypedRound.ebreak_input sysmid
          (Z.of_nat (length steps))])
      (prefix_boundaries ++ [(false, final, reset_memory sysf, trace)])
      (prefix_observations ++
        [mkHartMacroObservation (HTrap false 3 (hart_pc hmid)) txns]) sysf hf /\
    sail_macro_schedule (sail_scalar_physical_effects
      (sail_rva20s64_board_config 0x80000000))
      (fun _ _ _ => True) reset_sail_state
      (reset_memory (reset_sys ram disk sectors))
      (prefix_inputs ++
        [ScalarAccessExactBoardEbreakTypedRound.ebreak_input sysmid
          (Z.of_nat (length steps))])
      (prefix_boundaries ++ [(false, final, reset_memory sysf, trace)])
      (scalar_ram_outcome_last_state reset_sail_state
        (prefix_boundaries ++ [(false, final, reset_memory sysf, trace)]))
      (reset_memory sysf) /\
    hart_pc hf = Z_to_bv 64 0 /\
    csr_mepc (hart_csr hf) = hart_pc hmid /\
    csr_mcause (hart_csr hf) = Z_to_bv 64 3 /\
    csr_mtval (hart_csr hf) = hart_pc hmid /\
    ST.register_lookup (ST.R_bitvector_64 ST.mepc) final = hart_pc hmid /\
    ST.register_lookup (ST.R_bitvector_64 ST.mcause) final = Z_to_bv 64 3 /\
    ST.register_lookup (ST.R_bitvector_64 ST.mtval) final = hart_pc hmid.
Proof.
  pose proof (scalar_exact_board_reset_concrete_compute_then_ebreak_from_final_word
    ram disk sectors steps Hcert Hword Hbase Hbound Hhalf) as Hschedule.
  destruct Hschedule as (prefix_inputs & prefix_boundaries & prefix_observations
    & sysmid & hmid & smid & final & txns & tlb & ic & trace & sysf & hf
    & Hprefix & Hlength & Htail & Hhf & Hfold & Hboundary & Hcombined
    & Hsail & _).
  pose proof (reset_branch_compute_fold_wait_priv ram steps
    scalar_board_reset_hart) as (_ & Hpriv).
  assert (Hfoldpriv : hart_priv
      (fold_left (reset_branch_compute_next_hart ram) steps
        scalar_board_reset_hart) = PrivM).
  { rewrite Hpriv. reflexivity. }
  pose proof (scalar_reset_branch_compute_ebreak_terminal ram steps tlb ic
    Hfoldpriv Hhalf) as Hterminal.
  destruct Hterminal as (Hpc & Hepc & Hcause & Htval).
  rewrite <- Hfold in Hpc, Hepc, Hcause, Htval.
  pose proof Hboundary as Hboundary_inv.
  unfold scalar_exact_board_fetch_fault_invariant in Hboundary_inv.
  destruct Hboundary_inv as (_ & _ & Hrelated).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hrelated) as Hrhart.
  pose proof (R_hart_machine_csrs _ _ Hrhart) as Hcsrs.
  destruct Hcsrs as [_ _ _ _ _ _ Hmepc Hmcause Hmtval].
  exists prefix_inputs, prefix_boundaries, prefix_observations, sysmid, hmid,
    smid, final, txns, tlb, ic, trace, sysf, hf.
  split; [exact Hprefix|].
  split; [exact Hlength|].
  split; [exact Htail|].
  split; [exact Hhf|].
  split; [exact Hfold|].
  split; [exact Hboundary|].
  split; [exact Hcombined|].
  split; [exact Hsail|].
  split; [rewrite Hhf; exact Hpc|].
  split; [rewrite Hhf; exact Hepc|].
  split; [rewrite Hhf; exact Hcause|].
  split; [rewrite Hhf; exact Htval|].
  split; [now rewrite Hmepc, Hhf, Hepc|].
  split; [now rewrite Hmcause, Hhf, Hcause|].
  now rewrite Hmtval, Hhf, Htval.
Qed.

End ConcreteFoldEbreakEndpoint.
