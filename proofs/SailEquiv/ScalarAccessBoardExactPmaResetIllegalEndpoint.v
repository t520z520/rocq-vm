(** * Cold-reset illegal-instruction endpoint on both models *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge ClockBridge PCBridge
  HartStateEquiv MachineRegisterEquiv ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPmaBoundary.

Open Scope Z_scope.

Theorem scalar_exact_board_reset_illegal_endpoint sys hf final tlb ic (raw : bv 32%N) :
  let before := scalar_board_reset_hart in
  let tval := zext64 raw in
  hf = apply_trap (set_icache (set_tlb before tlb) ic)
    false (exception_code ExcIllegalInstr) tval ->
  R_scalar_exact_board_boundary 0x80000000 sys hf final ->
  hart_priv hf = PrivM /\ ST.register_lookup (ST.R_Privilege ST.cur_privilege) final = ST.Machine /\
  hart_pc hf = Z_to_bv 64 0 /\ sail_pc final = Z_to_bv 64 0 /\
  csr_mepc (hart_csr hf) = Z_to_bv 64 0x80000000 /\
  ST.register_lookup (ST.R_bitvector_64 ST.mepc) final = Z_to_bv 64 0x80000000 /\
  csr_mcause (hart_csr hf) = Z_to_bv 64 2 /\
  ST.register_lookup (ST.R_bitvector_64 ST.mcause) final = Z_to_bv 64 2 /\
  csr_mtval (hart_csr hf) = tval /\ ST.register_lookup (ST.R_bitvector_64 ST.mtval) final = tval /\
  csr_minstret (hart_csr hf) = csr_minstret (hart_csr before) /\
  ST.register_lookup sail_minstret_reg final = csr_minstret (hart_csr before).
Proof.
  intros before tval Hstate Hboundary.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (Hsource :
    hart_priv hf = PrivM /\ hart_pc hf = Z_to_bv 64 0 /\
    csr_mepc (hart_csr hf) = Z_to_bv 64 0x80000000 /\
    csr_mcause (hart_csr hf) = Z_to_bv 64 2 /\
    csr_mtval (hart_csr hf) = tval /\
    csr_minstret (hart_csr hf) = csr_minstret (hart_csr before)).
  { rewrite Hstate.
    repeat match goal with |- _ /\ _ => split end;
      first [ reflexivity | apply bv_eq; vm_compute; reflexivity ]. }
  destruct Hsource as (Hpriv & Hpc & Hepc & Hcause & Hval & Hcount).
  pose proof (R_hart_machine_csrs _ _ Hhart) as Hcsr.
  split; [exact Hpriv|]. split.
  { pose proof (R_hart_privilege _ _ Hhart) as Hrelated.
    unfold R_privilege in Hrelated. now rewrite Hpriv in Hrelated. }
  split; [exact Hpc|]. split; [exact (eq_trans (eq_sym (R_hart_pc _ _ Hhart)) Hpc)|].
  split; [exact Hepc|]. split; [exact (eq_trans (R_mc_mepc _ _ Hcsr) Hepc)|].
  split; [exact Hcause|]. split; [exact (eq_trans (R_mc_mcause _ _ Hcsr) Hcause)|].
  split; [exact Hval|]. split; [exact (eq_trans (R_mc_mtval _ _ Hcsr) Hval)|].
  exact (conj Hcount (eq_trans (eq_sym (R_hart_minstret _ _ Hhart)) Hcount)).
Qed.
