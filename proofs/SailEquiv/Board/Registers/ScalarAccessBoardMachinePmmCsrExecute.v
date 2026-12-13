(** * Generated execute for the unavailable machine security CSR *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate
  SailRunDeterminism ClockBridge XRegBridge CsrExecCore
  ScalarAccessBoardMachinePmmCsrReject.

Open Scope Z_scope.

Local Definition mseccfg_address : mword 12 := Z_to_bv 12 0x747.

Theorem sail_execute_mseccfg_csrreg_machine_illegal fallback s rs1 rd op :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists trace, sail_run (with_registers fallback)
    (Sail.execute (ST.CSRReg (mseccfg_address, ST.Regidx rs1, ST.Regidx rd, op)))
    s (ST.Illegal_Instruction tt) s trace.
Proof.
  intro Hpriv.
  rewrite execute_csr_reg_shape, execute_CSRReg_shape.
  eapply bind_exists with (v := sail_xread s rs1) (s1 := s).
  - exact (sail_rX_bits_runs fallback s rs1).
  - cbn beta. exact (sail_board_do_mseccfg_machine_illegal _ _ _ _ _ _ Hpriv).
Qed.

Theorem sail_execute_mseccfg_csrimm_machine_illegal fallback s uimm rd op :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists trace, sail_run (with_registers fallback)
    (Sail.execute (ST.CSRImm (mseccfg_address, uimm, ST.Regidx rd, op)))
    s (ST.Illegal_Instruction tt) s trace.
Proof.
  intro Hpriv.
  rewrite execute_csr_imm_shape, execute_CSRImm_shape.
  exact (sail_board_do_mseccfg_machine_illegal _ _ _ _ _ _ Hpriv).
Qed.

Corollary sail_execute_mseccfg_machine_exact fallback s insn result final trace :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  ((exists rs1 rd op, insn = ST.CSRReg (mseccfg_address, ST.Regidx rs1, ST.Regidx rd, op)) \/
   (exists uimm rd op, insn = ST.CSRImm (mseccfg_address, uimm, ST.Regidx rd, op))) ->
  sail_run (with_registers fallback) (Sail.execute insn) s result final trace ->
  result = ST.Illegal_Instruction tt /\ final = s.
Proof.
  intros Hpriv Hselected Hrun.
  assert (Hexact : exists observed, sail_run (with_registers fallback)
    (Sail.execute insn) s (ST.Illegal_Instruction tt) s observed).
  {
    destruct Hselected as [(rs1 & rd & op & ->) | (uimm & rd & op & ->)].
    - exact (sail_execute_mseccfg_csrreg_machine_illegal fallback s rs1 rd op Hpriv).
    - exact (sail_execute_mseccfg_csrimm_machine_illegal fallback s uimm rd op Hpriv).
  }
  destruct Hexact as (expected_trace & Hexpected).
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hexpected)
    as (Hresult & Hstate & _).
  exact (conj Hresult Hstate).
Qed.
