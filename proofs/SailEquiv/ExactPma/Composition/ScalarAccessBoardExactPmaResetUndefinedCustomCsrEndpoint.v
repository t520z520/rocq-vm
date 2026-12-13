(** * Cold-reset forbidden custom-CSR trap CSRs on both models *)
From Stdlib Require Import ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailPhysicalBus SailScalarPhysicalBus
  ClockBridge PCBridge SeqMacroOutcome BoundaryOutcomeAgreement ICacheBoundary
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaObservedUndefinedCustomCsr
  ScalarAccessBoardExactPmaResetUndefinedCustomCsrCertified
  ScalarAccessExactBoardResetUndefinedCustomCsrRegisterReplay
  ScalarAccessBoardExactPmaResetIllegalEndpoint ScalarAccessUndefinedCsrDenied ScalarAccessSourceBoardMacro.

Open Scope Z_scope.

Section CustomCsrEndpoint.
Context `{FloatOps}.
Context (disk : gmap Z byte) (sectors : Z).

Local Notation ram := scalar_reset_undefined_custom_csr_image.
Local Notation sys := (scalar_board_reset_sys 0x80000000 ram disk sectors).
Local Notation h := scalar_board_reset_hart.
Local Notation s := (scalar_configure_exact_board_pma 0x80000000
  (scalar_board_reset_sail_state 0x80000000)).
Local Notation tval := (Z_to_bv 64 0x7ff02073).
Local Definition board_memory b := mkSailPhysicalMemory (sys_rom b) (sys_ram b).
Local Definition handle := sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000).

Theorem scalar_exact_board_reset_undefined_custom_csr_endpoint :
  exists sys' hf final trace,
    sail_macro_step handle 0 false (fun _ => true) s (board_memory sys)
      false final (board_memory sys') trace /\
    sail_macro_observes_hart_outcome handle 0 false s (board_memory sys) false trace
      (HTrap false 2 tval) /\
    R_scalar_exact_board_boundary 0x80000000 sys' hf final /\
    sys_ram sys' = ram /\
    hart_priv hf = PrivM /\ ST.register_lookup (ST.R_Privilege ST.cur_privilege) final = ST.Machine /\
    hart_pc hf = Z_to_bv 64 0 /\ sail_pc final = Z_to_bv 64 0 /\
    csr_mepc (hart_csr hf) = Z_to_bv 64 0x80000000 /\
    ST.register_lookup (ST.R_bitvector_64 ST.mepc) final = Z_to_bv 64 0x80000000 /\
    csr_mcause (hart_csr hf) = Z_to_bv 64 2 /\
    ST.register_lookup (ST.R_bitvector_64 ST.mcause) final = Z_to_bv 64 2 /\
    csr_mtval (hart_csr hf) = tval /\ ST.register_lookup (ST.R_bitvector_64 ST.mtval) final = tval /\
    csr_minstret (hart_csr hf) = csr_minstret (hart_csr h) /\
    ST.register_lookup sail_minstret_reg final = csr_minstret (hart_csr h).
Proof.
  destruct (scalar_exact_board_reset_undefined_custom_csr_certified_actual ram disk sectors
    scalar_reset_undefined_custom_csr_image_fetch)
    as (Hadmit & _ & final & trace & Hrun & Hlabel).
  destruct Hadmit as (_ & _ & Hphase).
  destruct (Hphase false final (board_memory sys) trace Hrun)
    as (info & operand & rd & imm & op & Htyped & Hcompressed & Hbits).
  assert (Hinvariant : scalar_exact_board_fetch_fault_invariant ram disk sectors sys h s).
  { split; [apply rt_refl|].
    split; [apply icache_byte_matches_ram_empty|].
    apply scalar_exact_board_boundary_from_reset. lia. }
  destruct (scalar_exact_board_reachable_observed_illegal_custom_m_csr ram disk sectors
    sys h s 0 false final (board_memory sys) trace info operand rd imm op
    Hinvariant Hrun Htyped Hbits Hcompressed)
    as (_ & _ & Htypedlabel & txns & tlb & ic & Hsource & Hclock & (_ & _ & Hfinal) & Hmem & _).
  set (raw := scalar_undefined_csr_word scalar_unimplemented_custom_m_csr operand rd imm op).
  set (hf := apply_trap (set_icache (set_tlb h tlb) ic) false (exception_code ExcIllegalInstr) (zext64 raw)).
  set (sys' := scalar_source_board_tick (scalar_source_board hf sys (sys_ram sys))).
  assert (Htval : zext64 scalar_reset_undefined_custom_csr_word = tval).
  { rewrite scalar_reset_undefined_custom_csr_word_bits. apply bv_eq. reflexivity. }
  assert (Hraw : zext64 raw = tval).
  { change (sail_macro_observes_hart_outcome handle 0 false s (board_memory sys)
      false trace (HTrap false (exception_code ExcIllegalInstr) (zext64 raw))) in Htypedlabel.
    rewrite Htval in Hlabel.
    pose proof (sail_macro_hart_outcome_unique handle 0 false (fun _ => true)
      s (board_memory sys) false final (board_memory sys) trace _ _
      Hrun Htypedlabel Hlabel) as Heq.
    exact (f_equal (fun outcome => match outcome with HTrap _ _ v => v | _ => Z_to_bv 64 0 end) Heq). }
  pose proof (scalar_exact_board_reset_illegal_endpoint sys' hf final tlb ic raw eq_refl Hfinal) as Hfields.
  rewrite Hraw in Hfields. rewrite Htval in Hlabel.
  exists sys', hf, final, trace.
  split.
  { change (board_memory sys = board_memory sys') in Hmem.
    now rewrite <- Hmem. }
  split; [exact Hlabel|]. split; [exact Hfinal|].
  exact (conj eq_refl Hfields).
Qed.
End CustomCsrEndpoint.
