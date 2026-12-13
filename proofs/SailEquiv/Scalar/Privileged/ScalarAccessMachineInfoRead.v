(** * Shared exact execution and source retirement for machine information CSR reads *)
From Stdlib Require Import List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord Instances.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge ClockBridge
  CsrExecCore CsrComposition CsrEquiv_PlainRw CsrEquiv_TrapCsrs CsrEquiv_DecodeMscratch.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.
Local Existing Instance CsrExecCore.csr_regidx_eq_dec.

Definition machine_info_read_op (clear : bool) : ST.csrop :=
  if clear then ST.CSRRC else ST.CSRRS.
Definition machine_info_read_source_op (clear : bool) : CsrOp :=
  if clear then CsrRC else CsrRS.
Definition machine_info_read_insn (address : csr_addr) (rd : reg_id)
    (immediate clear : bool) : ST.instruction :=
  sail_csr_decoded address rvc_x0 rd immediate (machine_info_read_op clear).
Definition machine_info_read_source_insn (address : csr_addr) (rd : reg_id)
    (immediate clear : bool) : Instr :=
  if immediate then I_CSRImm (machine_info_read_source_op clear) rd rvc_x0 address
  else I_CSRReg (machine_info_read_source_op clear) rd rvc_x0 address.
Definition machine_info_read_word (address : csr_addr) (rd : reg_id)
    (immediate clear : bool) : bv 32 :=
  encode_csr_raw address rvc_x0 rd immediate (machine_info_read_op clear).

Lemma machine_info_doCSR_read_runs fallback address value s rd op src :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  Sail.check_CSR_result address ST.Machine ST.CSRRead =
    ST.returnM (ST.CSR_Check_OK tt) ->
  @eq_vec 12 address
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false ->
  @eq_vec 12 address
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false ->
  (exists read_trace,
    sail_run (with_registers fallback) (Sail.read_CSR address) s value s read_trace) ->
  exists trace, sail_run (with_registers fallback)
    (Sail.doCSR address src (ST.Regidx rd) op ST.CSRRead)
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) trace.
Proof.
  intros Hpriv Hcheck Hnot_mip Hnot_sip (read_trace & Hread).
  destruct (check_CSR_result_trap_always_ok_runs fallback s _ _ Hcheck) as [check_trace Hcheck_run].
  destruct (SailPostlude.sail_read_reg_runs fallback s sail_priv_reg) as [priv_trace Hpriv_run].
  destruct (sail_wX_bits_runs fallback s rd value) as [write_trace Hwrite].
  exists (priv_trace ++ check_trace ++ priv_trace ++ read_trace ++ write_trace ++ [])%list.
  change (sail_run (with_registers fallback) (Sail.read_CSR address) s value s read_trace) in Hread.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hpriv_run |].
  cbn beta iota zeta. rewrite Hpriv.
  eapply sail_run_bind; [exact Hcheck_run |].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hpriv_run |].
  cbn beta iota zeta. rewrite Hpriv.
  rewrite ext_check_CSR_true, sail_not_true.
  cbn beta iota zeta. rewrite Hnot_mip, Hnot_sip.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hread |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hwrite |]. constructor.
Qed.

Theorem sail_execute_machine_info_csr_read fallback address value s rd immediate clear :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  Sail.check_CSR_result address ST.Machine ST.CSRRead =
    ST.returnM (ST.CSR_Check_OK tt) ->
  @eq_vec 12 address
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false ->
  @eq_vec 12 address
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false ->
  (exists read_trace,
    sail_run (with_registers fallback) (Sail.read_CSR address) s value s read_trace) ->
  exists trace, sail_run (with_registers fallback)
    (Sail.execute (machine_info_read_insn address rd immediate clear))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd value) trace.
Proof.
  intros Hpriv Hcheck Hnot_mip Hnot_sip Hread.
  unfold machine_info_read_insn, machine_info_read_op, sail_csr_decoded.
  destruct immediate.
  - destruct (machine_info_doCSR_read_runs fallback address value s rd
      (if clear then ST.CSRRC else ST.CSRRS)
      (@Sail.zero_extend' 5 64 rvc_x0) Hpriv Hcheck Hnot_mip Hnot_sip Hread)
      as [trace Hrun].
    destruct clear;
      [exact (execute_csr_imm_from_doCSR fallback s address rvc_x0 rd ST.CSRRC _ trace Hrun)
      |exact (execute_csr_imm_from_doCSR fallback s address rvc_x0 rd ST.CSRRS _ trace Hrun)].
  - destruct (machine_info_doCSR_read_runs fallback address value s rd
      (if clear then ST.CSRRC else ST.CSRRS)
      (sail_xread s rvc_x0) Hpriv Hcheck Hnot_mip Hnot_sip Hread)
      as [trace Hrun].
    destruct clear;
      [exact (execute_csr_reg_from_doCSR fallback s address rvc_x0 rd ST.CSRRC _ trace Hrun)
      |exact (execute_csr_reg_from_doCSR fallback s address rvc_x0 rd ST.CSRRS _ trace Hrun)].
Qed.

Theorem machine_info_read_source_retires `{FloatOps} cfg irqs mtime h txns raw tlb ic
    address value rd immediate clear :
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns
    (FetchOk 4 raw (Some (machine_info_read_source_insn address rd immediate clear)) tlb ic) ->
  csr_read cfg (hart_csr h) (hart_priv h) irqs mtime address = Some value ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd value)
      (bv_add_Z (hart_pc h) 4)).
Proof.
  intros Hpriv Hwait Hnone Hfetch Hread.
  replace (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd value)
    (bv_add_Z (hart_pc h) 4))
  with (retire_csr_to (hart_csr h) address false
    (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) (hart_csr h)) rd value)
    (bv_add_Z (hart_pc h) 4)).
  2: { unfold retire_to, retire_csr_to, bump_counters, write_xreg.
       destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. }
  eapply StepUsing_CSR with (op := machine_info_read_source_op clear)
    (ins := machine_info_read_source_insn address rd immediate clear)
    (rd := rd) (src_v := if immediate then zext64 rvc_x0 else read_xreg h rvc_x0)
    (do_write := false) (old_v := value) (cs' := hart_csr h).
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - unfold machine_info_read_source_insn, machine_info_read_source_op.
    destruct immediate, clear; [right | right | left | left]; exists rvc_x0; repeat split.
  - destruct clear; exact Hread.
  - reflexivity.
Qed.

Definition mvendorid_read_addr : csr_addr := Z_to_bv 12 0xf11.
Definition mvendorid_read_reg : ST.register := ST.R_bitvector_32 ST.mvendorid.
Definition mimpid_read_addr : csr_addr := Z_to_bv 12 0xf13.
Definition mimpid_read_reg : ST.register := ST.R_bitvector_64 ST.mimpid.
Definition mconfigptr_read_addr : csr_addr := Z_to_bv 12 0xf15.
Definition mconfigptr_read_reg : ST.register := ST.R_bitvector_64 ST.mconfigptr.

Definition mvendorid_read_matches_config cfg s : Prop :=
  @Sail.zero_extend' 32 64 (ST.register_lookup mvendorid_read_reg s) = cfg_mvendorid cfg.
Definition mimpid_read_matches_config cfg s : Prop :=
  ST.register_lookup mimpid_read_reg s = cfg_mimpid cfg.
Definition mconfigptr_read_matches_config s : Prop :=
  ST.register_lookup mconfigptr_read_reg s = Z_to_bv 64 0.

Definition mvendorid_read_value s : word64 :=
  @Sail.zero_extend' 32 64 (ST.register_lookup mvendorid_read_reg s).
Definition mimpid_read_value s : word64 := ST.register_lookup mimpid_read_reg s.
Definition mconfigptr_read_value s : word64 := ST.register_lookup mconfigptr_read_reg s.

Local Lemma machine_info_addr_not_mip address :
  address = mvendorid_read_addr \/ address = mimpid_read_addr \/ address = mconfigptr_read_addr ->
  @eq_vec 12 address
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "344" 0)) = false.
Proof. intros [-> | [-> | ->]]; vm_compute; reflexivity. Qed.

Local Lemma machine_info_addr_not_sip address :
  address = mvendorid_read_addr \/ address = mimpid_read_addr \/ address = mconfigptr_read_addr ->
  @eq_vec 12 address
    (MachineWord.N_to_word (MachineWord.Z_idx 12) (HexString.Raw.to_N "144" 0)) = false.
Proof. intros [-> | [-> | ->]]; vm_compute; reflexivity. Qed.

Local Lemma mvendorid_check :
  Sail.check_CSR_result mvendorid_read_addr ST.Machine ST.CSRRead =
    ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute; reflexivity. Qed.
Local Lemma mimpid_check :
  Sail.check_CSR_result mimpid_read_addr ST.Machine ST.CSRRead =
    ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute; reflexivity. Qed.
Local Lemma mconfigptr_check :
  Sail.check_CSR_result mconfigptr_read_addr ST.Machine ST.CSRRead =
    ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute; reflexivity. Qed.

Local Lemma mvendorid_read_CSR_runs fallback s :
  exists trace, sail_run (with_registers fallback) (Sail.read_CSR mvendorid_read_addr) s
    (@Sail.zero_extend' 32 64 (ST.register_lookup mvendorid_read_reg s)) s trace.
Proof.
  destruct (SailPostlude.sail_read_reg_runs fallback s mvendorid_read_reg) as [trace Hread].
  exists (trace ++ [])%list.
  unfold Sail.read_CSR. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hread |].
  cbn beta iota zeta. constructor.
Qed.

Local Lemma mimpid_read_CSR_runs fallback s :
  exists trace, sail_run (with_registers fallback) (Sail.read_CSR mimpid_read_addr) s
    (ST.register_lookup mimpid_read_reg s) s trace.
Proof.
  destruct (SailPostlude.sail_read_reg_runs fallback s mimpid_read_reg) as [trace Hread].
  exists trace. change (sail_run (with_registers fallback)
    (Sail.read_CSR mimpid_read_addr) s (ST.register_lookup mimpid_read_reg s) s trace).
  exact Hread.
Qed.

Local Lemma mconfigptr_read_CSR_runs fallback s :
  exists trace, sail_run (with_registers fallback) (Sail.read_CSR mconfigptr_read_addr) s
    (ST.register_lookup mconfigptr_read_reg s) s trace.
Proof.
  destruct (SailPostlude.sail_read_reg_runs fallback s mconfigptr_read_reg) as [trace Hread].
  exists trace. change (sail_run (with_registers fallback)
    (Sail.read_CSR mconfigptr_read_addr) s (ST.register_lookup mconfigptr_read_reg s) s trace).
  exact Hread.
Qed.

Theorem sail_execute_mvendorid_read fallback s rd immediate clear :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists trace, sail_run (with_registers fallback)
    (Sail.execute (machine_info_read_insn mvendorid_read_addr rd immediate clear))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd
      (@Sail.zero_extend' 32 64 (ST.register_lookup mvendorid_read_reg s))) trace.
Proof.
  intro Hpriv.
  exact (sail_execute_machine_info_csr_read fallback mvendorid_read_addr
    (@Sail.zero_extend' 32 64 (ST.register_lookup mvendorid_read_reg s)) s rd immediate clear
    Hpriv mvendorid_check
    (machine_info_addr_not_mip mvendorid_read_addr (or_introl eq_refl))
    (machine_info_addr_not_sip mvendorid_read_addr (or_introl eq_refl))
    (mvendorid_read_CSR_runs fallback s)).
Qed.

Theorem sail_execute_mimpid_read fallback s rd immediate clear :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists trace, sail_run (with_registers fallback)
    (Sail.execute (machine_info_read_insn mimpid_read_addr rd immediate clear))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (ST.register_lookup mimpid_read_reg s)) trace.
Proof.
  intro Hpriv.
  exact (sail_execute_machine_info_csr_read fallback mimpid_read_addr
    (ST.register_lookup mimpid_read_reg s) s rd immediate clear Hpriv mimpid_check
    (machine_info_addr_not_mip mimpid_read_addr (or_intror (or_introl eq_refl)))
    (machine_info_addr_not_sip mimpid_read_addr (or_intror (or_introl eq_refl)))
    (mimpid_read_CSR_runs fallback s)).
Qed.

Theorem sail_execute_mconfigptr_read fallback s rd immediate clear :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists trace, sail_run (with_registers fallback)
    (Sail.execute (machine_info_read_insn mconfigptr_read_addr rd immediate clear))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (ST.register_lookup mconfigptr_read_reg s)) trace.
Proof.
  intro Hpriv.
  exact (sail_execute_machine_info_csr_read fallback mconfigptr_read_addr
    (ST.register_lookup mconfigptr_read_reg s) s rd immediate clear Hpriv mconfigptr_check
    (machine_info_addr_not_mip mconfigptr_read_addr (or_intror (or_intror eq_refl)))
    (machine_info_addr_not_sip mconfigptr_read_addr (or_intror (or_intror eq_refl)))
    (mconfigptr_read_CSR_runs fallback s)).
Qed.

Theorem mvendorid_read_source_retires `{FloatOps} cfg irqs mtime h txns raw tlb ic
    rd immediate clear :
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns
    (FetchOk 4 raw (Some (machine_info_read_source_insn mvendorid_read_addr rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (cfg_mvendorid cfg))
      (bv_add_Z (hart_pc h) 4)).
Proof.
  intros Hpriv Hwait Hnone Hfetch.
  eapply machine_info_read_source_retires with (address := mvendorid_read_addr)
    (value := cfg_mvendorid cfg).
  - exact Hpriv.
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - rewrite Hpriv. unfold csr_read, csr_min_priv, priv_le, mvendorid_read_addr.
    vm_compute; reflexivity.
Qed.

Theorem mimpid_read_source_retires `{FloatOps} cfg irqs mtime h txns raw tlb ic
    rd immediate clear :
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns
    (FetchOk 4 raw (Some (machine_info_read_source_insn mimpid_read_addr rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (cfg_mimpid cfg))
      (bv_add_Z (hart_pc h) 4)).
Proof.
  intros Hpriv Hwait Hnone Hfetch.
  eapply machine_info_read_source_retires with (address := mimpid_read_addr)
    (value := cfg_mimpid cfg).
  - exact Hpriv.
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - rewrite Hpriv. unfold csr_read, csr_min_priv, priv_le, mimpid_read_addr.
    vm_compute; reflexivity.
Qed.

Theorem mconfigptr_read_source_retires `{FloatOps} cfg irqs mtime h txns raw tlb ic
    rd immediate clear :
  hart_priv h = PrivM ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h txns
    (FetchOk 4 raw (Some (machine_info_read_source_insn mconfigptr_read_addr rd immediate clear)) tlb ic) ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
    (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (Z_to_bv 64 0))
      (bv_add_Z (hart_pc h) 4)).
Proof.
  intros Hpriv Hwait Hnone Hfetch.
  eapply machine_info_read_source_retires with (address := mconfigptr_read_addr)
    (value := Z_to_bv 64 0).
  - exact Hpriv.
  - exact Hwait.
  - exact Hnone.
  - exact Hfetch.
  - rewrite Hpriv. unfold csr_read, csr_min_priv, priv_le, mconfigptr_read_addr.
    vm_compute; reflexivity.
Qed.
