From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailWordOps Bitfield XRegBridge PCBridge
  ClockBridge CounterCsrWrite CsrExecCore SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Instance csr_regidx_eq_dec : EqDecision ST.regidx := ST.Decidable_eq_regidx.
Local Instance csr_access_eq_dec : EqDecision ST.CSRAccessType :=
  ST.Decidable_eq_CSRAccessType.

(* The access check for the selected machine-mode mcountinhibit write is
   entirely concrete.  This is the piece that CounterCsrWrite.v deliberately
   leaves to the instruction body. *)
Lemma check_CSR_result_mcountinhibit_machine_write :
  Sail.check_CSR_result (counter_csr_address WriteMcountinhibit)
    ST.Machine ST.CSRWrite = ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

(* CSRRW with rd = x0 is a pure write: Sail's access-type computation never
   consults the rs1/imm zero test in this case. *)
Lemma csr_access_type_csrrw_x0 b :
  Sail.csr_access_type ST.CSRRW
    (Instances.generic_eq (ST.Regidx rvc_x0) Sail.zreg) b = ST.CSRWrite.
Proof. vm_compute. reflexivity. Qed.

Lemma eq_vec_mcountinhibit_344 :
  @eq_vec 12 (counter_csr_address WriteMcountinhibit)
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "344" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma eq_vec_mcountinhibit_144 :
  @eq_vec 12 (counter_csr_address WriteMcountinhibit)
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "144" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma generic_neq_csrwrite_self :
  @Instances.generic_neq ST.CSRAccessType ST.CSRWrite ST.CSRWrite
    ST.Decidable_eq_CSRAccessType = false.
Proof. vm_compute. reflexivity. Qed.

Lemma generic_eq_csrwrite_csrread :
  @Instances.generic_eq ST.CSRAccessType ST.CSRWrite ST.CSRRead
    ST.Decidable_eq_CSRAccessType = false.
Proof. vm_compute. reflexivity. Qed.

(* The generated literal notation for CSR addresses is [N_to_word] rather
   than [Z_to_bv]; the [eq_vec] facts above use exactly the generated
   literals so they rewrite in the [doCSR] continuation. *)

Lemma bind_returnM_m {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

Lemma sail_xwrite_x0 s v :
  sail_xwrite s rvc_x0 v = s.
Proof.
  unfold sail_xwrite, sail_xreg.
  vm_compute. reflexivity.
Qed.

Lemma write_mcountinhibit_state_preserves_pc s v :
  sail_pc (write_mcountinhibit_state s v) = sail_pc s.
Proof.
  unfold write_mcountinhibit_state, sail_pc.
  apply (register_lookup_set_other sail_mcountinhibit_reg sail_pc_reg).
  reflexivity.
Qed.

Lemma write_mcountinhibit_state_preserves_nextpc s v :
  sail_nextpc (write_mcountinhibit_state s v) = sail_nextpc s.
Proof.
  unfold write_mcountinhibit_state, sail_nextpc.
  apply (register_lookup_set_other sail_mcountinhibit_reg sail_nextpc_reg).
  reflexivity.
Qed.

Lemma write_mcountinhibit_state_preserves_priv s v :
  ST.register_lookup sail_priv_reg (write_mcountinhibit_state s v) =
  ST.register_lookup sail_priv_reg s.
Proof.
  unfold write_mcountinhibit_state.
  apply (register_lookup_set_other sail_mcountinhibit_reg sail_priv_reg).
  reflexivity.
Qed.

Lemma write_mcountinhibit_state_preserves_xread s v r :
  sail_xread (write_mcountinhibit_state s v) r = sail_xread s r.
Proof.
  unfold sail_xread, write_mcountinhibit_state.
  destruct (sail_xreg r) as [x|] eqn:Hx; [|reflexivity].
  apply (register_lookup_set_other sail_mcountinhibit_reg
    (ST.R_bitvector_64 x) (countinhibit_write_value v) s).
  cbn [sail_mcountinhibit_reg ST.register_beq].
  reflexivity.
Qed.

(* Local specialization of the relation package in CounterCsrWrite.v.  Keeping
   it here avoids changing that file (and therefore its other dependants). *)
Lemma csr_write_mcountinhibit_relates cs cs' s v :
  R_counters cs s ->
  R_counter_inhibit cs s ->
  csr_write cs PrivM (counter_csr_address WriteMcountinhibit) v = Some cs' ->
  R_counters cs' (write_mcountinhibit_state s v) /\
  R_counter_inhibit cs' (write_mcountinhibit_state s v).
Proof.
  intros [Hcy Hir] Hinh Hwrite. unfold R_counter_inhibit in Hinh.
  inversion Hwrite; subst cs'; clear Hwrite.
  split; [unfold R_counters; split | unfold R_counter_inhibit].
  all: unfold write_mcountinhibit_state;
    rewrite ?register_lookup_set_other by reflexivity;
    rewrite ?register_lookup_set_same; assumption || reflexivity.
Qed.

(* The body of [csrrw x0, mcountinhibit, rs1] (and [csrrwi x0,
   mcountinhibit, uimm]) at machine privilege.  The only effectful operations
   are the two privilege reads and the actual [write_CSR]; the destination
   write is the identity on x0. *)
Theorem doCSR_csrrw_x0_mcountinhibit_exact fallback s cs cs' src_v :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  R_counters cs s ->
  R_counter_inhibit cs s ->
  csr_write cs PrivM (counter_csr_address WriteMcountinhibit) src_v = Some cs' ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR (counter_csr_address WriteMcountinhibit) src_v
        (ST.Regidx rvc_x0) ST.CSRRW ST.CSRWrite)
      s Sail.RETIRE_SUCCESS (write_mcountinhibit_state s src_v) tr /\
    R_counters cs' (write_mcountinhibit_state s src_v) /\
    R_counter_inhibit cs' (write_mcountinhibit_state s src_v) /\
    ST.register_lookup sail_minstret_increment_reg
      (write_mcountinhibit_state s src_v) =
      ST.register_lookup sail_minstret_increment_reg s /\
    sail_pc (write_mcountinhibit_state s src_v) = sail_pc s.
Proof.
  intros Hpriv Hc Hinh Hwrite.
  assert (Hrun : exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR (counter_csr_address WriteMcountinhibit) src_v
        (ST.Regidx rvc_x0) ST.CSRRW ST.CSRWrite)
      s Sail.RETIRE_SUCCESS (write_mcountinhibit_state s src_v) tr).
  { destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hr1].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hr2].
    destruct (sail_write_mcountinhibit_exact fallback s src_v) as [trw Hw].
    assert (Hx0 : sail_xwrite (write_mcountinhibit_state s src_v) rvc_x0
      (Sail.zeros' 64) = write_mcountinhibit_state s src_v).
    { apply sail_xwrite_x0. }
    destruct (sail_wX_bits_runs fallback (write_mcountinhibit_state s src_v)
      rvc_x0 (Sail.zeros' 64)) as [trx Hx].
    rewrite Hx0 in Hx.
    eexists (tr1 ++ tr2 ++ trw ++ trx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hr1 |].
    cbn beta iota zeta.
    rewrite Hpriv, check_CSR_result_mcountinhibit_machine_write.
    rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hr2 |].
    cbn beta iota zeta. rewrite Hpriv.
    rewrite eq_vec_mcountinhibit_344, eq_vec_mcountinhibit_144.
    rewrite generic_neq_csrwrite_self, generic_eq_csrwrite_csrread.
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta.
    unfold ST.Defs.bind0.
    refine (sail_run_bind (S := ST.regstate)
      (with_registers fallback)
      (Sail.wX_bits (ST.Regidx rvc_x0) (Sail.zeros' 64))
      (fun _ : unit => ST.returnM Sail.RETIRE_SUCCESS)
      (write_mcountinhibit_state s src_v) tt
      (write_mcountinhibit_state s src_v) trx
      Sail.RETIRE_SUCCESS (write_mcountinhibit_state s src_v) [] _ _);
      [exact Hx | constructor]. }
  destruct Hrun as [tr Hrun].
  exists tr. split; [exact Hrun |].
  destruct (csr_write_mcountinhibit_relates cs cs' s src_v
      Hc Hinh Hwrite) as [Hc' Hinh'].
  split; [exact Hc' |]. split; [exact Hinh' |].
  split.
  + apply sail_mcountinhibit_write_preserves_latch.
  + apply write_mcountinhibit_state_preserves_pc.
Qed.

Corollary execute_csrrw_x0_mcountinhibit_exact fallback h s cs cs' rs1 :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  R_xregs h s ->
  R_counters cs s ->
  R_counter_inhibit cs s ->
  csr_write cs PrivM (counter_csr_address WriteMcountinhibit)
    (read_xreg h rs1) = Some cs' ->
  exists s_body tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.CSRReg (counter_csr_address WriteMcountinhibit,
        ST.Regidx rs1, ST.Regidx rvc_x0, ST.CSRRW)))
      s Sail.RETIRE_SUCCESS s_body tr /\
    R_xregs h s_body /\
    R_counters cs' s_body /\
    R_counter_inhibit cs' s_body /\
    ST.register_lookup sail_minstret_increment_reg s_body =
      ST.register_lookup sail_minstret_increment_reg s /\
    sail_pc s_body = sail_pc s.
Proof.
  intros Hpriv Hx Hc Hinh Hwrite.
  pose proof (Hx rs1) as Hsrc.
  rewrite Hsrc in Hwrite.
  destruct (doCSR_csrrw_x0_mcountinhibit_exact fallback s cs cs'
    (sail_xread s rs1) Hpriv Hc Hinh Hwrite) as [tr Hbody].
  destruct Hbody as (Hrun & Hc' & Hinh' & Hlatch & Hpc).
  assert (Hacc : Sail.csr_access_type ST.CSRRW
      (Instances.generic_eq (ST.Regidx rvc_x0) Sail.zreg)
      (Instances.generic_eq (ST.Regidx rs1) Sail.zreg) = ST.CSRWrite)
    by apply csr_access_type_csrrw_x0.
  rewrite <- Hacc in Hrun.
  destruct (execute_csr_reg_from_doCSR fallback s
    (counter_csr_address WriteMcountinhibit) rs1 rvc_x0 ST.CSRRW
    (write_mcountinhibit_state s (sail_xread s rs1)) tr Hrun) as [tr' Hexec].
  exists (write_mcountinhibit_state s (sail_xread s rs1)), tr'.
  split; [exact Hexec |].
  split.
  - intro r. rewrite write_mcountinhibit_state_preserves_xread. apply Hx.
  - split; [exact Hc' | split; [exact Hinh' | split; [exact Hlatch | exact Hpc]]].
Qed.

Corollary execute_csrrwi_x0_mcountinhibit_exact fallback h s cs cs' uimm :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  R_xregs h s ->
  R_counters cs s ->
  R_counter_inhibit cs s ->
  csr_write cs PrivM (counter_csr_address WriteMcountinhibit)
    (Sail.zero_extend' 64 uimm) = Some cs' ->
  exists s_body tr,
    sail_run (with_registers fallback)
      (Sail.execute (ST.CSRImm (counter_csr_address WriteMcountinhibit,
        uimm, ST.Regidx rvc_x0, ST.CSRRW)))
      s Sail.RETIRE_SUCCESS s_body tr /\
    R_xregs h s_body /\
    R_counters cs' s_body /\
    R_counter_inhibit cs' s_body /\
    ST.register_lookup sail_minstret_increment_reg s_body =
      ST.register_lookup sail_minstret_increment_reg s /\
    sail_pc s_body = sail_pc s.
Proof.
  intros Hpriv Hx Hc Hinh Hwrite.
  destruct (doCSR_csrrw_x0_mcountinhibit_exact fallback s cs cs'
    (Sail.zero_extend' 64 uimm) Hpriv Hc Hinh Hwrite) as [tr Hbody].
  destruct Hbody as (Hrun & Hc' & Hinh' & Hlatch & Hpc).
  assert (Hacc : Sail.csr_access_type ST.CSRRW
      (Instances.generic_eq (ST.Regidx rvc_x0) Sail.zreg)
      (eq_vec uimm (Sail.zeros' 5)) = ST.CSRWrite)
    by apply csr_access_type_csrrw_x0.
  rewrite <- Hacc in Hrun.
  destruct (execute_csr_imm_from_doCSR fallback s
    (counter_csr_address WriteMcountinhibit) uimm rvc_x0 ST.CSRRW
    (write_mcountinhibit_state s (Sail.zero_extend' 64 uimm)) tr Hrun)
    as [tr' Hexec].
  exists (write_mcountinhibit_state s (Sail.zero_extend' 64 uimm)), tr'.
  split; [exact Hexec |].
  split.
  - intro r. rewrite write_mcountinhibit_state_preserves_xread. apply Hx.
  - split; [exact Hc' | split; [exact Hinh' | split; [exact Hlatch | exact Hpc]]].
Qed.
