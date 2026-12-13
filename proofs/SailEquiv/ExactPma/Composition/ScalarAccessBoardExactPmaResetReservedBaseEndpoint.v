(** * Exact source and Sail trap CSRs at the cold-reset reserved instruction *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement PCBridge HartStateEquiv MachineRegisterEquiv
  SeqMacroOutcome BoardMmioTrace ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaReservedBaseOpcode ScalarAccessBoardExactPmaResetReservedBase.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Local Lemma scalar_reserved_base_reset_trap_fields tlb ic :
  let before := scalar_board_reset_hart in
  let trapped := apply_trap (set_icache (set_tlb before tlb) ic) false
    (exception_code ExcIllegalInstr) (Z_to_bv 64 0x6b) in
  hart_priv trapped = PrivM /\ hart_pc trapped = Z_to_bv 64 0 /\
  csr_mepc (hart_csr trapped) = Z_to_bv 64 0x80000000 /\
  csr_mcause (hart_csr trapped) = Z_to_bv 64 2 /\
  csr_mtval (hart_csr trapped) = Z_to_bv 64 0x6b /\
  csr_minstret (hart_csr trapped) = csr_minstret (hart_csr before).
Proof.
  cbv zeta.
  split; [reflexivity|].
  repeat match goal with |- _ /\ _ => split end;
    apply bv_eq; vm_compute; reflexivity.
Qed.

Theorem scalar_exact_board_reset_reserved_base_endpoint `{FloatOps} disk sectors :
  let ram := scalar_reset_reserved_base_image in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let initial := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  exists sys' hf final trace fetch_txns,
    sail_macro_step handle 0 false (fun _ => true) initial (memory sys) false final (memory sys') trace /\
    sail_macro_observes_hart_outcome handle 0 false initial (memory sys) false trace
      (HTrap false 2 (Z_to_bv 64 0x6b)) /\
    R_scalar_exact_board_boundary 0x80000000 sys' hf final /\
    sys_ram sys' = ram /\ board_mmio_trace board fetch_txns = nil /\
    hart_priv hf = PrivM /\ ST.register_lookup (ST.R_Privilege ST.cur_privilege) final = ST.Machine /\
    hart_pc hf = Z_to_bv 64 0 /\ sail_pc final = Z_to_bv 64 0 /\
    csr_mepc (hart_csr hf) = Z_to_bv 64 0x80000000 /\
    ST.register_lookup (ST.R_bitvector_64 ST.mepc) final = Z_to_bv 64 0x80000000 /\
    csr_mcause (hart_csr hf) = Z_to_bv 64 2 /\
    ST.register_lookup (ST.R_bitvector_64 ST.mcause) final = Z_to_bv 64 2 /\
    csr_mtval (hart_csr hf) = Z_to_bv 64 0x6b /\
    ST.register_lookup (ST.R_bitvector_64 ST.mtval) final = Z_to_bv 64 0x6b /\
    csr_minstret (hart_csr hf) = csr_minstret (hart_csr scalar_board_reset_hart).
Proof.
  intros ram sys initial.
  destruct (scalar_exact_board_reset_reserved_base_trap ram disk sectors
    scalar_reset_reserved_base_image_fetch) as
    (sys' & hf & final & trace & txns & Hrun & _ & Hlabel & _ &
      (_ & _ & Hboundary) & _ & Hno_mmio & Hram & tlb & ic & Hstate).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hvalue : zext64 scalar_reserved_base_word = Z_to_bv 64 0x6b).
  { apply bv_eq. reflexivity. }
  rewrite Hvalue in Hstate, Hlabel.
  assert (Hstate' : hf =
    apply_trap (set_icache (set_tlb scalar_board_reset_hart tlb) ic)
      false (exception_code ExcIllegalInstr) (Z_to_bv 64 0x6b)) by exact Hstate.
  destruct (scalar_reserved_base_reset_trap_fields tlb ic)
    as (Hpriv & Hpc & Hepc & Hcause & Hval & Hcount).
  rewrite <- Hstate' in Hpriv, Hpc, Hepc, Hcause, Hval, Hcount.
  pose proof (R_hart_machine_csrs _ _ Hhart) as Hcsr.
  exists sys', hf, final, trace, txns.
  split; [exact Hrun|]. split; [exact Hlabel|]. split; [exact Hboundary|].
  split; [exact Hram|]. split; [exact Hno_mmio|].
  split; [exact Hpriv|]. split.
  { pose proof (R_hart_privilege _ _ Hhart) as Hrelated.
    unfold R_privilege in Hrelated. now rewrite Hpriv in Hrelated. }
  split; [exact Hpc|]. split; [exact (eq_trans (eq_sym (R_hart_pc _ _ Hhart)) Hpc)|].
  split; [exact Hepc|]. split; [exact (eq_trans (R_mc_mepc _ _ Hcsr) Hepc)|].
  split; [exact Hcause|]. split; [exact (eq_trans (R_mc_mcause _ _ Hcsr) Hcause)|].
  split; [exact Hval|]. exact (conj (eq_trans (R_mc_mtval _ _ Hcsr) Hval) Hcount).
Qed.
