
(** * Execution-stage reads and privilege gates for the unprivileged counter CSRs *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge ClockBridge
  CsrExecCore CsrComposition CsrEquiv_PlainRw CsrEquiv_TrapCsrs CsrEquiv_DecodeMscratch
  ScalarAccessMachineTrapCsrRead HartStateEquiv MachineRegisterEquiv SailIrqUpdate AmoEquiv_Op
  BExtEquiv_ZbbUnary.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Inductive UserCounter := UserCounterCycle | UserCounterTime | UserCounterInstret.

Definition scalar_user_counter_index target : N :=
  match target with UserCounterCycle => 0%N | UserCounterTime => 1%N | UserCounterInstret => 2%N end.

Definition scalar_user_counter_addr target : csr_addr :=
  match target with
  | UserCounterCycle => Z_to_bv 12 0xc00
  | UserCounterTime => Z_to_bv 12 0xc01
  | UserCounterInstret => Z_to_bv 12 0xc02
  end.

Definition scalar_user_counter_value target (cs : CsrState) (mtime : word64) : word64 :=
  match target with
  | UserCounterCycle => csr_mcycle cs
  | UserCounterTime => mtime
  | UserCounterInstret => csr_minstret cs
  end.

Definition scalar_user_counter_lookup target s : word64 :=
  match target with
  | UserCounterCycle => ST.register_lookup sail_mcycle_reg s
  | UserCounterTime => ST.register_lookup sail_mtime_reg s
  | UserCounterInstret => ST.register_lookup sail_minstret_reg s
  end.

Definition scalar_user_counter_read_source_insn target rd immediate clear : Instr :=
  let op := machine_trap_csr_read_source_op clear in
  if immediate : bool then I_CSRImm op rd rvc_x0 (scalar_user_counter_addr target)
  else I_CSRReg op rd rvc_x0 (scalar_user_counter_addr target).

Definition scalar_user_counter_read_insn target rd immediate clear :=
  sail_csr_decoded (scalar_user_counter_addr target) rvc_x0 rd immediate
    (machine_trap_csr_read_op clear).

Definition scalar_user_counter_read_word target rd immediate clear :=
  encode_csr_raw (scalar_user_counter_addr target) rvc_x0 rd immediate
    (machine_trap_csr_read_op clear).

Lemma scalar_user_counter_csr_read cfg cs priv irqs mtime target :
  csr_read cfg cs priv irqs mtime (scalar_user_counter_addr target) =
    if counter_accessible cs priv (scalar_user_counter_index target)
    then Some (scalar_user_counter_value target cs mtime) else None.
Proof. destruct target, priv; reflexivity. Qed.

Lemma scalar_user_counter_lookup_agrees target h s mtime :
  R_hart h s ->
  ST.register_lookup sail_mtime_reg s = mtime ->
  scalar_user_counter_lookup target s = scalar_user_counter_value target (hart_csr h) mtime.
Proof.
  intros Hrel Htime. destruct (R_hart_counters _ _ Hrel) as [Hcy Hir].
  destruct target; simpl; auto.
Qed.

Local Lemma scalar_user_counter_access_bit (data : word32) (index : N) :
  (index < 32)%N ->
  @eq_vec 1 (@access_vec_dec 32 data (Z.of_N index)) ('b"1") = bv_bit data index.
Proof.
  intros Hindex.
  assert (Hbit : @access_vec_dec 32 data (Z.of_N index) = bool_to_bv 1 (bv_bit data index)).
  { unfold access_vec_dec, access_mword_dec, MachineWord.slice.
    apply bv_eq.
    change (bv_unsigned (bv_extract (Z.to_N (Z.of_N index)) 1 data) =
      bv_unsigned (bool_to_bv 1 (bv_bit data index))).
    transitivity (Z.b2z (Z.testbit (bv_unsigned data) (Z.of_N index))).
    - exact (bit_extract_bv_gen 32 data (Z.of_N index) ltac:(lia)).
    - change (Z.b2z (Z.testbit (bv_unsigned data) (Z.of_N index)) =
        bv_unsigned (bool_to_bv 1 (Z.testbit (bv_unsigned data) (Z.of_N index)))).
      destruct (Z.testbit (bv_unsigned data) (Z.of_N index)); reflexivity. }
  rewrite Hbit. destruct (bv_bit data index); reflexivity.
Qed.

Theorem sail_counter_enabled_agrees fallback s h target :
  R_hart h s ->
  (hart_priv h = PrivU -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.counter_enabled (Z.of_N (scalar_user_counter_index target)) (sail_privilege_of (hart_priv h))) s
    (counter_accessible (hart_csr h) (hart_priv h) (scalar_user_counter_index target)) s tr.
Proof.
  intros Hrel HS.
  set (index := scalar_user_counter_index target).
  assert (Hindex : (index < 32)%N) by (destruct target; reflexivity).
  pose proof (R_hart_mcounteren _ _ Hrel) as Hm.
  pose proof (R_hart_scounteren _ _ Hrel) as Hs.
  destruct (SailPostlude.sail_read_reg_runs fallback s (ST.R_bitvector_32 ST.mcounteren)) as (tm & Hrm).
  destruct (SailPostlude.sail_read_reg_runs fallback s (ST.R_bitvector_32 ST.scounteren)) as (ts & Hrs).
  destruct (SailPostlude.sail_read_reg_runs fallback s (ST.R_bitvector_32 ST.hcounteren)) as (th & Hrh).
  assert (Hfeature : exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.feature_enabled_for_priv (sail_privilege_of (hart_priv h))
      (@access_vec_dec 32 (csr_mcounteren (hart_csr h)) (Z.of_N index))
      (@access_vec_dec 32 (csr_scounteren (hart_csr h)) (Z.of_N index))
      (@access_vec_dec 32 (ST.register_lookup (ST.R_bitvector_32 ST.hcounteren) s) (Z.of_N index)))
      (fun status => ST.returnM (match status with ST.FEATURE_ENABLED => true | _ => false end)))
    s (counter_accessible (hart_csr h) (hart_priv h) index) s tr).
  { destruct (hart_priv h) eqn:Hpriv.
    all: cbn [sail_privilege_of Sail.feature_enabled_for_priv counter_accessible].
    all: try solve [rewrite bind_returnM_m; exists []; constructor].
    all: rewrite !scalar_user_counter_access_bit by exact Hindex.
    all: destruct (bv_bit (csr_mcounteren (hart_csr h)) index) eqn:Hmachine.
    all: try solve [rewrite bind_returnM_m; exists []; constructor].
    all: try solve [exists []; constructor].
    set (supervisor_enabled := bv_bit (csr_scounteren (hart_csr h)) index).
    eapply SailIrqUpdate.bind_exists with
      (v := if supervisor_enabled then ST.FEATURE_ENABLED else ST.FEATURE_ILLEGAL) (s1 := s).
    - unfold ST.Defs.and_boolM. rewrite bind_returnM_m.
      cbn beta iota.
      eapply SailIrqUpdate.bind_exists with (v := supervisor_enabled) (s1 := s).
      + unfold ST.Defs.or_boolM.
        eapply SailIrqUpdate.bind_exists with (v := false) (s1 := s).
        * eapply SailIrqUpdate.bind_exists with (v := true) (s1 := s).
          { apply HS. reflexivity. }
          cbn beta. apply SailIrqUpdate.return_runs.
        * cbn beta iota. apply SailIrqUpdate.return_runs.
      + cbn beta. apply SailIrqUpdate.return_runs.
    - destruct supervisor_enabled; apply SailIrqUpdate.return_runs. }

  destruct Hfeature as (tf & Hfeature).
  exists (tm ++ ts ++ th ++ tf)%list.
  unfold Sail.counter_enabled.
  eapply sail_run_bind; [exact Hrm |].
  cbn beta. eapply sail_run_bind; [exact Hrs |].
  cbn beta. eapply sail_run_bind; [exact Hrh |].
  cbn beta. rewrite Hm, Hs. exact Hfeature.
Qed.


Theorem scalar_user_counter_read_source_retires `{FloatOps} cfg irqs mtime h txns raw tlb ic
    target rd immediate clear :
  counter_accessible (hart_csr h) (hart_priv h) (scalar_user_counter_index target) = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (scalar_user_counter_read_source_insn target rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (scalar_user_counter_value target (hart_csr h) mtime))
      (bv_add_Z (hart_pc h) 4)).
Proof.
  intros Hallowed Hwait Hnone Hfetch.
  replace (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (scalar_user_counter_value target (hart_csr h) mtime))
    (bv_add_Z (hart_pc h) 4))
  with (retire_csr_to (hart_csr h) (scalar_user_counter_addr target) false
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) (hart_csr h)) rd (scalar_user_counter_value target (hart_csr h) mtime))
    (bv_add_Z (hart_pc h) 4)).
  2: { unfold retire_to, retire_csr_to, bump_counters, write_xreg.
       destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  eapply StepUsing_CSR with (op := machine_trap_csr_read_source_op clear)
    (ins := scalar_user_counter_read_source_insn target rd immediate clear)
    (rd := rd) (src_v := if immediate then zext64 rvc_x0 else read_xreg h rvc_x0)
    (do_write := false) (old_v := scalar_user_counter_value target (hart_csr h) mtime) (cs' := hart_csr h).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold scalar_user_counter_read_source_insn, machine_trap_csr_read_source_op.
    destruct immediate, clear; [right | right | left | left]; exists rvc_x0; repeat split.
  - destruct clear; change (csr_read cfg (hart_csr h) (hart_priv h) irqs mtime
      (scalar_user_counter_addr target) = Some (scalar_user_counter_value target (hart_csr h) mtime));
      now rewrite scalar_user_counter_csr_read, Hallowed.
  - destruct target, clear, immediate; reflexivity.
Qed.

Theorem sail_read_user_counter_exact fallback s h target :
  R_hart h s ->
  exists tr, sail_run (with_registers fallback) (Sail.read_CSR (scalar_user_counter_addr target))
    s (scalar_user_counter_lookup target s) s tr.
Proof.
  intro Hrel.
  destruct target.
  - change (exists tr, sail_run (with_registers fallback)
      (ST.Defs.bind (ST.Defs.read_reg sail_mcycle_reg)
        (fun w : mword 64 => ST.returnM (subrange_vec_dec w (Sail.xlen - 1) 0)))
      s (ST.register_lookup sail_mcycle_reg s) s tr).
    destruct (SailPostlude.sail_read_reg_runs fallback s sail_mcycle_reg) as (tr & Hr).
    exists (tr ++ [])%list.
    eapply sail_run_bind; [exact Hr |].
    cbn beta. rewrite CsrEquiv_TrapCsrs.slice_full64_xlen. constructor.
  - destruct (SailIrqUpdate.get_mtime_runs fallback s) as (tm & Hm).
    destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as (tp & Hp).
    assert (Hnonvirtual : Sail.privLevel_is_virtual (ST.register_lookup sail_priv_reg s) = false).
    { pose proof (R_hart_privilege _ _ Hrel) as Hpriv.
      unfold R_privilege in Hpriv.
      change (ST.register_lookup sail_priv_reg s = sail_privilege_of (hart_priv h)) in Hpriv.
      now rewrite Hpriv; destruct (hart_priv h). }
    assert (Hadd : forall w : word64, @add_vec 64 w (Sail.zeros' 64) = w).
    { intro w. change (bv_add w (Z_to_bv 64 0) = w).
      apply bv_eq. rewrite bv_add_unsigned.
      change (bv_wrap 64 (bv_unsigned w + 0) = bv_unsigned w).
      rewrite Z.add_0_r. apply bv_wrap_small, bv_unsigned_in_range. }
    assert (Hv : exists tr, sail_run (with_registers fallback)
      (Sail.inVirtualPrivilege tt) s false s tr).
    { unfold Sail.inVirtualPrivilege. eapply SailIrqUpdate.bind_exists.
      - exists tp. exact Hp.
      - cbn beta. rewrite Hnonvirtual. apply SailIrqUpdate.return_runs. }
    change (exists tr, sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.get_mtime tt) (fun w =>
        ST.Defs.bind (Sail.inVirtualPrivilege tt) (fun virt =>
          ST.Defs.bind (if virt then ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.htimedelta))
            (fun delta => ST.returnM (subrange_vec_dec delta (Sail.xlen - 1) 0))
            else ST.returnM (Sail.zeros' 64))
            (fun shift => ST.returnM (@add_vec 64 (subrange_vec_dec w (Sail.xlen - 1) 0) shift)))))
      s (ST.register_lookup sail_mtime_reg s) s tr).
    eapply SailIrqUpdate.bind_exists; [exists tm; exact Hm |].
    cbn beta. eapply SailIrqUpdate.bind_exists; [exact Hv |].
    cbn beta iota. rewrite bind_returnM_m.
    rewrite CsrEquiv_TrapCsrs.slice_full64_xlen, Hadd. apply SailIrqUpdate.return_runs.
  - change (exists tr, sail_run (with_registers fallback)
      (ST.Defs.bind (ST.Defs.read_reg sail_minstret_reg)
        (fun w : mword 64 => ST.returnM (subrange_vec_dec w (Sail.xlen - 1) 0)))
      s (ST.register_lookup sail_minstret_reg s) s tr).
    destruct (SailPostlude.sail_read_reg_runs fallback s sail_minstret_reg) as (tr & Hr).
    exists (tr ++ [])%list.
    eapply sail_run_bind; [exact Hr |].
    cbn beta. rewrite CsrEquiv_TrapCsrs.slice_full64_xlen. constructor.
Qed.


Theorem sail_user_counter_check_gate fallback s h target :
  R_hart h s ->
  (hart_priv h = PrivU -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result (scalar_user_counter_addr target)
      (sail_privilege_of (hart_priv h)) ST.CSRRead) s
    (if counter_accessible (hart_csr h) (hart_priv h) (scalar_user_counter_index target)
     then ST.CSR_Check_OK tt else ST.CSR_Illegal tt) s tr.
Proof.
  intros Hrel HS.
  set (addr := scalar_user_counter_addr target).
  set (p := sail_privilege_of (hart_priv h)).
  set (index := Z.of_N (scalar_user_counter_index target)).
  destruct (sail_counter_enabled_agrees fallback s h target Hrel HS) as (tg & Hg).
  set (enabled := counter_accessible (hart_csr h) (hart_priv h) (scalar_user_counter_index target)).
  change (sail_run (with_registers fallback) (Sail.counter_enabled index p) s enabled s tg) in Hg.
  assert (Hpriv : Sail.check_CSR_priv addr p = ST.returnM true).
  { unfold p; destruct (hart_priv h); destruct target; vm_compute; reflexivity. }
  assert (Hread : Sail.check_CSR_access addr ST.CSRRead = true).
  { destruct target; reflexivity. }
  assert (Hstateen : Sail.stateen_allows_CSR_access addr p ST.CSRRead = ST.returnM true).
  { unfold p; destruct (hart_priv h); destruct target; vm_compute; reflexivity. }
  assert (Haccess : Sail.is_CSR_accessible addr p ST.CSRRead = Sail.counter_enabled index p).
  { destruct target; reflexivity. }
  assert (Hcheck : exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR addr p ST.CSRRead) s enabled s tr).
  { unfold Sail.check_CSR. rewrite Hpriv, Hread, Hstateen, Haccess.
    unfold ST.Defs.and_boolM. repeat (rewrite bind_returnM_m; cbn beta iota).
    change (exists tr, sail_run (with_registers fallback)
      (ST.Defs.bind (Sail.counter_enabled index p)
        (fun allowed => if allowed then ST.returnM true else ST.returnM false))
      s enabled s tr).
    exists (tg ++ [])%list. eapply sail_run_bind; [exact Hg |].
    destruct enabled; constructor. }
  destruct Hcheck as (tc & Hc).
  exists (tc ++ [])%list.
  unfold Sail.check_CSR_result.
  eapply sail_run_bind; [exact Hc |].
  destruct enabled; cbn beta iota zeta; [constructor|].
  unfold p; destruct (hart_priv h); constructor.
Qed.

Theorem sail_user_counter_check_read fallback s h target :
  R_hart h s ->
  (hart_priv h = PrivU -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  counter_accessible (hart_csr h) (hart_priv h) (scalar_user_counter_index target) = true ->
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result (scalar_user_counter_addr target)
      (sail_privilege_of (hart_priv h)) ST.CSRRead) s (ST.CSR_Check_OK tt) s tr.
Proof.
  intros Hrel HS Hallowed.
  pose proof (sail_user_counter_check_gate fallback s h target Hrel HS) as Hgate.
  now rewrite Hallowed in Hgate.
Qed.

Local Lemma scalar_user_counter_doCSR_read_runs fallback s h target rd op src :
  R_hart h s ->
  (hart_priv h = PrivU -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  counter_accessible (hart_csr h) (hart_priv h) (scalar_user_counter_index target) = true ->
  exists tr, sail_run (with_registers fallback)
    (Sail.doCSR (scalar_user_counter_addr target) src (ST.Regidx rd) op ST.CSRRead)
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (scalar_user_counter_lookup target s)) tr.
Proof.
  intros Hrel HS Hallowed.
  pose proof (R_hart_privilege _ _ Hrel) as Hpriv.
  change (ST.register_lookup sail_priv_reg s = sail_privilege_of (hart_priv h)) in Hpriv.
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as (tp & Hp).
  destruct (sail_user_counter_check_read fallback s h target Hrel HS Hallowed) as (tc & Hc).
  destruct (sail_read_user_counter_exact fallback s h target Hrel) as (tr & Hr).
  destruct (sail_wX_bits_runs fallback s rd (scalar_user_counter_lookup target s)) as (tw & Hw).
  exists (tp ++ tc ++ tp ++ tr ++ tw ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  eapply sail_run_bind; [exact Hc |].
  cbn beta iota zeta. eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv.
  assert (Hext : Sail.ext_check_CSR (scalar_user_counter_addr target)
    (sail_privilege_of (hart_priv h)) ST.CSRRead = true).
  { destruct target, (hart_priv h); reflexivity. }
  rewrite Hext, sail_not_true.
  assert (H344 : @eq_vec 12 (scalar_user_counter_addr target)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false)
    by (destruct target; reflexivity).
  assert (H144 : @eq_vec 12 (scalar_user_counter_addr target)
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false)
    by (destruct target; reflexivity).
  cbn beta iota zeta. rewrite H344, H144.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hr |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |]. constructor.
Qed.

Theorem sail_execute_user_counter_read fallback s h target rd immediate clear :
  R_hart h s ->
  (hart_priv h = PrivU -> exists tr, sail_run (with_registers fallback)
    (Sail.currentlyEnabled ST.Ext_S) s true s tr) ->
  counter_accessible (hart_csr h) (hart_priv h) (scalar_user_counter_index target) = true ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (scalar_user_counter_read_insn target rd immediate clear))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (scalar_user_counter_lookup target s)) tr.
Proof.
  intros Hrel HS Hallowed. unfold scalar_user_counter_read_insn, machine_trap_csr_read_op, sail_csr_decoded.
  destruct immediate.
  - destruct (scalar_user_counter_doCSR_read_runs fallback s h target rd
      (if clear then ST.CSRRC else ST.CSRRS) (@Sail.zero_extend' 5 64 rvc_x0) Hrel HS Hallowed) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_imm_from_doCSR fallback s (scalar_user_counter_addr target) rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_imm_from_doCSR fallback s (scalar_user_counter_addr target) rvc_x0 rd ST.CSRRS _ tr Hrun)].
  - destruct (scalar_user_counter_doCSR_read_runs fallback s h target rd
      (if clear then ST.CSRRC else ST.CSRRS) (sail_xread s rvc_x0) Hrel HS Hallowed) as [tr Hrun].
    destruct clear;
      [exact (execute_csr_reg_from_doCSR fallback s (scalar_user_counter_addr target) rvc_x0 rd ST.CSRRC _ tr Hrun)
      |exact (execute_csr_reg_from_doCSR fallback s (scalar_user_counter_addr target) rvc_x0 rd ST.CSRRS _ tr Hrun)].
Qed.

