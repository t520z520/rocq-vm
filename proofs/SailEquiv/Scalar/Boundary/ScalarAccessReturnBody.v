(** * Unified generated body certificate for MRET and SRET *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  HartStateEquiv PrivEquiv_MretSret ClockBridge PCBridge MachineRegisterEquiv.

From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

(** A unified xRET body result. The branch assumptions are exactly the
    semantic preconditions of the existing MRET and SRET equivalence proofs.
    The hart relation is established after installing Sail's target PC, before
    either side performs retirement counter accounting. *)
Theorem scalar_return_body_certificate h s (is_sret : bool) :
  R_hart h s ->
  (is_sret = false ->
    hart_priv h = PrivM /\
    bv_extract 11 2 (csr_mstatus (hart_csr h)) <> Z_to_bv 2 2 /\
    bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
    bv_bit (csr_misa (hart_csr h)) 20 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_mepc (hart_csr h))) ->
  (is_sret = true ->
    (hart_priv h = PrivM \/
      (hart_priv h = PrivS /\
       bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit = false)) /\
    bv_bit (csr_misa (hart_csr h)) 18 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_sepc (hart_csr h))) ->
  exists s' trace,
    sail_run (with_registers reject_effects)
      (Sail.execute (if is_sret then ST.SRET tt else ST.MRET tt))
      s Sail.RETIRE_SUCCESS s' trace /\
    let '(priv', pc', cs') :=
      (if is_sret then exec_sret (hart_csr h) else exec_mret (hart_csr h)) in
    let h_body := mkHartState priv' pc' (hart_xregs h) (hart_fregs h) cs'
      (hart_reservation h) (hart_wait h) (hart_sbuf h) (hart_tlb h) (hart_icache h) in
    sail_nextpc s' = pc' /\
    R_hart h_body (put_sail_pc s' (sail_nextpc s')) /\
    (forall r : ST.register,
      ST.R_bitvector_64 ST.mstatus <> r ->
      ST.R_bitvector_64 ST.hstatus <> r ->
      ST.R_Privilege ST.cur_privilege <> r ->
      ST.R_bitvector_64 ST.nextPC <> r ->
      ST.register_lookup r s' = ST.register_lookup r s).
Proof.
  intros Hhart Hmret Hsret. destruct is_sret eqn:Hxret.
  - destruct (Hsret eq_refl) as [Hpriv [Hs [Hsd Hsepc]]].
    destruct (sret_equiv_R_hart h s Hhart Hpriv Hs Hsd Hsepc)
      as [tr [s' [Hrun [Hnext Hrelated]]]].
    pose proof (R_hart_privilege h s Hhart) as Hp.
    pose proof (R_hart_machine_csrs h s Hhart) as Hmc.
    pose proof (R_hart_supervisor_csrs h s Hhart) as Hsc.
    assert (Hpriv_sail : ST.register_lookup sail_priv_reg s = ST.Machine \/
        (ST.register_lookup sail_priv_reg s = ST.Supervisor /\
         bv_bit (ST.register_lookup mstatus_reg s) mstatus_TSR_bit = false)).
    { unfold R_privilege in Hp.
      destruct Hpriv as [Hm | [Hsup Htsr]].
      - left. change (ST.register_lookup SailPostlude.sail_priv_reg s = ST.Machine).
        now rewrite Hp, Hm.
      - right. split.
        + change (ST.register_lookup SailPostlude.sail_priv_reg s = ST.Supervisor).
          now rewrite Hp, Hsup.
        + change (bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) mstatus_TSR_bit = false).
          now rewrite (R_mc_mstatus _ _ Hmc). }
    rewrite <- (R_mc_misa _ _ Hmc) in Hs, Hsepc.
    rewrite <- (R_sc_sepc _ _ Hsc) in Hsepc.
    destruct (sail_execute_SRET_runs s Hpriv_sail Hs Hsepc)
      as [tr2 [s2 [Hrun2 [_ [_ [Hnext2 Hframe]]]]]].
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hrun2)
      as [Hresult [Hstate _]].
    subst s2. exists s', tr. split; [exact Hrun|].
    cbn beta iota zeta. split; [exact Hnext|]. split; [exact Hrelated|].
    intros r Hm Hh Hpriv_frame Hn. apply Hframe; assumption.
  - destruct (Hmret eq_refl) as [Hpriv [Hmpp [Hmpv [Hu [Hsd Hmepc]]]]].
    destruct (mret_equiv_R_hart h s Hhart Hpriv Hmpp Hmpv Hu Hsd Hmepc)
      as [tr [s' [Hrun [Hnext Hrelated]]]].
    pose proof (R_hart_privilege h s Hhart) as Hpriv_rel.
    unfold R_privilege in Hpriv_rel. rewrite Hpriv in Hpriv_rel.
    pose proof (R_hart_machine_csrs h s Hhart) as Hmc.
    rewrite <- (R_mc_mstatus _ _ Hmc) in Hmpp, Hmpv.
    rewrite <- (R_mc_misa _ _ Hmc) in Hu, Hmepc.
    rewrite <- (R_mc_mepc _ _ Hmc) in Hmepc.
    destruct (sail_execute_MRET_runs s Hpriv_rel Hmpp Hmpv Hu Hmepc)
      as [tr2 [s2 [Hrun2 [_ [_ [Hnext2 Hframe]]]]]].
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hrun Hrun2)
      as [Hresult [Hstate _]].
    subst s2. exists s', tr. split; [exact Hrun|].
    cbn beta iota zeta. split; [exact Hnext|]. split; [exact Hrelated|].
    intros r Hm Hh Hpriv_frame Hn. apply Hframe; assumption.
Qed.

Definition scalar_return_hart (h : HartState) (is_sret : bool) : HartState :=
  let '(priv', pc', cs') :=
    (if is_sret then exec_sret (hart_csr h) else exec_mret (hart_csr h)) in
  mkHartState priv' pc' (hart_xregs h) (hart_fregs h) cs'
    (hart_reservation h) (hart_wait h) (hart_sbuf h) (hart_tlb h) (hart_icache h).

Theorem scalar_return_body_state_certificate h s (is_sret : bool) :
  R_hart h s ->
  (is_sret = false ->
    hart_priv h = PrivM /\
    bv_extract 11 2 (csr_mstatus (hart_csr h)) <> Z_to_bv 2 2 /\
    bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
    bv_bit (csr_misa (hart_csr h)) 20 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_mepc (hart_csr h))) ->
  (is_sret = true ->
    (hart_priv h = PrivM \/
      (hart_priv h = PrivS /\
       bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit = false)) /\
    bv_bit (csr_misa (hart_csr h)) 18 = true /\
    mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) /\
    epc_aligned (csr_misa (hart_csr h)) (csr_sepc (hart_csr h))) ->
  exists s' trace,
    sail_run (with_registers reject_effects)
      (Sail.execute (if is_sret then ST.SRET tt else ST.MRET tt))
      s Sail.RETIRE_SUCCESS s' trace /\
    sail_nextpc s' = hart_pc (scalar_return_hart h is_sret) /\
    R_hart (scalar_return_hart h is_sret) (put_sail_pc s' (sail_nextpc s')) /\
    (forall r : ST.register, ST.R_bitvector_64 ST.mstatus <> r ->
      ST.R_bitvector_64 ST.hstatus <> r -> ST.R_Privilege ST.cur_privilege <> r ->
      ST.R_bitvector_64 ST.nextPC <> r -> ST.register_lookup r s' = ST.register_lookup r s).
Proof.
  destruct is_sret; apply scalar_return_body_certificate.
Qed.
