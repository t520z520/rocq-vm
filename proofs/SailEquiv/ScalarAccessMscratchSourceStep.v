(** * Source CSRRW mscratch instruction retirement *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import CsrEquiv_PlainRw
  MisaPreservation ScalarAccessMscratchWriteback.

Open Scope Z_scope.

Lemma scalar_mscratch_write_available cs value :
  exists cs', csr_write cs PrivM plain_mscratch_addr value = Some cs'.
Proof. eexists. reflexivity. Qed.

Lemma scalar_mscratch_write_preserves_interrupt_csrs cs cs' value :
  csr_write cs PrivM plain_mscratch_addr value = Some cs' ->
  csr_mip_sw cs' = csr_mip_sw cs /\ sstc_enabled cs' = sstc_enabled cs.
Proof. intro Hwrite. inversion Hwrite. split; reflexivity. Qed.

Local Lemma scalar_mscratch_retire_gates old cs (rd : reg_id) h value next :
  csr_mcountinhibit old = csr_mcountinhibit cs ->
  retire_csr_to old plain_mscratch_addr true (write_xreg (set_csr h cs) rd value) next =
  retire_to (write_xreg (set_csr h cs) rd value) next.
Proof.
  intro Hcount. unfold retire_csr_to, retire_to, bump_counters.
  rewrite MisaPreservation.write_xreg_preserves_csr.
  cbn [set_csr hart_csr]. rewrite Hcount. reflexivity.
Qed.

Theorem scalar_csrrw_mscratch_source_retires `{FloatOps} cfg irqs mtime h txns raw tlb ic rs1 rd cs' :
  let h_read := set_icache (set_tlb h tlb) ic in
  let h_write := write_xreg (set_csr h_read cs') rd (scalar_csrrw_mscratch_old h rd) in
  let retired := retire_to h_write (bv_add_Z (hart_pc h) 4) in
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  csr_write (hart_csr h) PrivM plain_mscratch_addr (read_xreg h rs1) = Some cs' ->
  fetch_instr_direct cfg h txns
    (FetchOk 4 raw (Some (I_CSRReg CsrRW rd rs1 plain_mscratch_addr)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired.
Proof.
  intros h_read h_write retired Hpriv Hwait Hnone Hwrite Hfetch.
  unfold retired, h_write.
  rewrite <- (scalar_mscratch_retire_gates (hart_csr h) cs' rd h_read
    (scalar_csrrw_mscratch_old h rd) (bv_add_Z (hart_pc h) 4)).
  2: { symmetry. eapply csr_write_mscratch_preserves_mcountinhibit. exact Hwrite. }
  change (hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_csr_to (hart_csr h) plain_mscratch_addr true
      (write_xreg (set_csr h_read
        (csr_latch_stip_on_stce_disable plain_mscratch_addr mtime (hart_csr h) cs')) rd
        (scalar_csrrw_mscratch_old h rd)) (bv_add_Z (hart_pc h) 4))).
  eapply StepUsing_CSR with (op := CsrRW) (ins := I_CSRReg CsrRW rd rs1 plain_mscratch_addr)
    (rd := rd) (src_v := read_xreg h rs1) (do_write := true) (cs' := cs').
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - left. exists rs1. repeat split.
  - unfold scalar_csrrw_mscratch_old.
    destruct (bool_decide (bv_unsigned rd = 0)); [reflexivity|].
    rewrite Hpriv. apply csr_read_mscratch_machine.
  - now rewrite Hpriv.
Qed.
