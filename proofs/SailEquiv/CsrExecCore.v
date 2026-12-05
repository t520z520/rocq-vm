From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode PMP Sv39.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailWordOps Bitfield XRegBridge PCBridge
  RamReadAdapter ClockBridge CounterCsrWrite SeqMacro SailMacro
  TryStepSuccess BareFetch SailEarlyReturn.
From RocqVMProofs.SailEquiv Require SailPostlude SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.

(* The generated decoder/execution code uses SailStdpp's [generic_eq] on
   register indices.  The instance lives in [sail_riscv_types] but is not
   exported by the SailBridge aliases, so expose it locally. *)
Local Instance csr_regidx_eq_dec : EqDecision ST.regidx := ST.Decidable_eq_regidx.

(* Local copy for this standalone validation file; CsrComposition.v already
   defines the same map as [vm_csrop]. *)
Definition csr_vm_op (op : ST.csrop) : CsrOp :=
  match op with
  | ST.CSRRW => CsrRW
  | ST.CSRRS => CsrRS
  | ST.CSRRC => CsrRC
  end.

Lemma execute_csr_reg_shape csr rs1 rd op :
  Sail.execute (ST.CSRReg (csr, ST.Regidx rs1, ST.Regidx rd, op)) =
  Sail.execute_CSRReg csr (ST.Regidx rs1) (ST.Regidx rd) op.
Proof. reflexivity. Qed.

Lemma execute_csr_imm_shape csr uimm rd op :
  Sail.execute (ST.CSRImm (csr, uimm, ST.Regidx rd, op)) =
  Sail.execute_CSRImm csr uimm (ST.Regidx rd) op.
Proof. reflexivity. Qed.

Lemma execute_CSRReg_shape csr rs1 rd op :
  Sail.execute_CSRReg csr rs1 rd op =
  ST.Defs.bind (Sail.rX_bits rs1) (fun w =>
    Sail.doCSR csr w rd op
      (Sail.csr_access_type op (Instances.generic_eq rd Sail.zreg) (Instances.generic_eq rs1 Sail.zreg))).
Proof. reflexivity. Qed.

Lemma execute_CSRImm_shape csr imm rd op :
  Sail.execute_CSRImm csr imm rd op =
  Sail.doCSR csr (Sail.zero_extend' 64 imm) rd op
    (Sail.csr_access_type op (Instances.generic_eq rd Sail.zreg) (eq_vec imm (Sail.zeros' 5))).
Proof. reflexivity. Qed.

Theorem execute_csr_reg_from_doCSR fallback s csr rs1 rd op s_body tr_body :
  sail_run (with_registers fallback)
    (Sail.doCSR csr (sail_xread s rs1) (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg)
        (Instances.generic_eq (ST.Regidx rs1) Sail.zreg)))
    s Sail.RETIRE_SUCCESS s_body tr_body ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (ST.CSRReg (csr, ST.Regidx rs1, ST.Regidx rd, op)))
    s Sail.RETIRE_SUCCESS s_body tr.
Proof.
  intros Hbody.
  rewrite execute_csr_reg_shape, execute_CSRReg_shape.
  destruct (sail_rX_bits_runs fallback s rs1) as [tr1 Hread].
  exists (tr1 ++ tr_body)%list.
  eapply sail_run_bind; [exact Hread | exact Hbody].
Qed.

Theorem execute_csr_imm_from_doCSR fallback s csr uimm rd op s_body tr_body :
  sail_run (with_registers fallback)
    (Sail.doCSR csr (Sail.zero_extend' 64 uimm) (ST.Regidx rd) op
      (Sail.csr_access_type op (Instances.generic_eq (ST.Regidx rd) Sail.zreg)
        (eq_vec uimm (Sail.zeros' 5))))
    s Sail.RETIRE_SUCCESS s_body tr_body ->
  exists tr, sail_run (with_registers fallback)
    (Sail.execute (ST.CSRImm (csr, uimm, ST.Regidx rd, op)))
    s Sail.RETIRE_SUCCESS s_body tr.
Proof.
  intros Hbody.
  rewrite execute_csr_imm_shape, execute_CSRImm_shape.
  exists tr_body. exact Hbody.
Qed.

Lemma pending_trigger_disabled p :
  Sail.find_highest_priority_pending_trigger p = ST.returnM None.
Proof.
  unfold Sail.find_highest_priority_pending_trigger.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Lemma memory_trigger_disabled p payload gva :
  Sail.match_memory_trigger_before p payload gva = ST.returnM None.
Proof.
  unfold Sail.match_memory_trigger_before.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Local Ltac active_step H :=
  eapply run_lift_then_catch; [intros; reflexivity | exact H | cbn beta iota zeta].

Local Ltac active_reg :=
  eapply run_lift_then_catch; [intros; reflexivity |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Definition active_csr_instruction_info s word (ins : ST.instruction) reentrant : ST.instr_info :=
  {| ST.instr_info_fetch_privilege := ST.register_lookup SailPostlude.sail_priv_reg s;
     ST.instr_info_fetch_trigger_reentrance := reentrant;
     ST.instr_info_fetched_instruction := ins;
     ST.instr_info_executed_instruction := Some ins;
     ST.instr_info_instbits := @Sail.zero_extend' 32 32 word;
     ST.instr_info_compressed := false |}.

(* Non-exceptional 32-bit path with no landing pad expected. This part
   of the active step does not depend on the decoded instruction shape. *)
Theorem sail_run_hart_active_from_execution base size s ram step_no word ins reentrant
    t_irq t_reenter t_fetch s_body t_exec :
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup SailPostlude.sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup SailPostlude.sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_Base word) (s, ram) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  Sail.ext_decode word = ST.returnM ins ->
  sail_run (registers_and_ram_reads base size)
    (Sail.execute ins)
    (put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4), ram)
    Sail.RETIRE_SUCCESS (s_body, ram) t_exec ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute (ST.Retire_Success tt,
       active_csr_instruction_info s word ins reentrant))
    (s_body, ram) tr.
Proof.
  intros Hirq Hreenter Hfetch Help Hdecode Hexec.
  assert (Hlanding : exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.is_landing_pad_expected tt) (s, ram) false (s, ram) tr).
  { eexists. unfold Sail.is_landing_pad_expected.
    econstructor; [reflexivity |]. cbn beta. rewrite Help. constructor. }
  destruct Hlanding as [tlp Hlp].
  unfold Sail.run_hart_active.
  eexists.
  active_reg.
  rewrite pending_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_reg. active_step Hirq.
  try rewrite mr_seq_return.
  active_reg. active_reg. unfold Sail.inVirtualPrivilege.
  active_reg.
  rewrite memory_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  active_reg. active_step Hreenter. active_step Hfetch.
  cbn [Sail.ext_fetch_hook Sail.sail_instr_announce Sail.fetch_callback].
  active_reg. active_reg. active_reg.
  unfold Sail.inVirtualPrivilege. active_reg.
  rewrite memory_trigger_disabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta. try rewrite mr_seq_return.
  rewrite Hdecode, mr_lift_return, mr_bind_return.
  cbn [Sail.get_config_print_instr]. repeat rewrite mr_seq_return.
  unfold ST.Defs.and_boolM.
  eapply run_lift_then_catch2; [intros; reflexivity | exact Hlp |].
  cbn beta iota zeta. rewrite mr_bind_returnm.
  active_reg.
  eapply run_lift_then_catch2; [intros; reflexivity | |].
  { econstructor; [reflexivity | constructor]. }
  cbn beta iota zeta.
  active_step Hexec. constructor.
Qed.

Definition sail_run_hart_active_csr_reg base size s ram step_no word csr rs1 rd op :=
  sail_run_hart_active_from_execution base size s ram step_no word
    (ST.CSRReg (csr, ST.Regidx rs1, ST.Regidx rd, op)).

Definition sail_run_hart_active_csr_imm base size s ram step_no word csr uimm rd op :=
  sail_run_hart_active_from_execution base size s ram step_no word
    (ST.CSRImm (csr, uimm, ST.Regidx rd, op)).

Local Lemma strict_run_under_registers base size A (m : ST.M A) st v st' tr :
  sail_run (registers_and_ram_reads base size) m st v st' tr ->
  sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    m st v st' tr.
Proof.
  apply (sail_run_embed _ _ (fun x => x)).
  intros U oc [s ram] a p H. destruct oc; exact H.
Qed.

(* Shared successful dispatcher and tick path for register and immediate
   CSRs. Decode and the observable effects of [Sail.execute] remain premises. *)
Theorem sail_csr_macro_from_execution base size ram step_no exit_wait s s_irq
    word ins reentrant t_update t_irq t_reenter t_fetch s_body t_exec
    inc_cy inc_ir h' cs' :
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s_irq = ('b"0") ->
  Sail.ext_decode word = ST.returnM ins ->
  sail_run (registers_and_ram_reads base size) (Sail.update_mip tt)
    (s, ram) tt (s_irq, ram) t_update ->
  let s0 := sample_retirement_state s_irq in
  let p := ST.register_lookup SailPostlude.sail_priv_reg s0 in
  sail_run (registers_and_ram_reads base size) (Sail.dispatchInterrupt p)
    (s0, ram) None (s0, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint p)
    (s0, ram) reentrant (s0, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_Base word) (s0, ram) t_fetch ->
  sail_run (registers_and_ram_reads base size) (Sail.execute ins)
    (put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 4), ram)
    Sail.RETIRE_SUCCESS (s_body, ram) t_exec ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  sail_nextpc s_body = hart_pc h' ->
  R_xregs h' s_body ->
  R_counters cs' s_body ->
  clock_gate s_body (ST.register_lookup SailPostlude.sail_priv_reg s_body) = inc_cy ->
  ST.register_lookup sail_minstret_increment_reg s_body = inc_ir ->
  hart_csr h' = bump_counters_with inc_cy inc_ir cs' ->
  ST.register_lookup sail_mtime_reg s_body = ST.register_lookup sail_mtime_reg s ->
  exists s' tr,
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hactive Help Hdecode Hupdate s0 p Hdispatch Hreenter Hfetch Hexec
    Hactive_body Hnone_body Hnext Hx_body Hc_body Hcy Hir Hcsr Hmtime.
  assert (Help0 : ST.register_lookup (ST.R_bitvector_1 ST.elp) s0 = ('b"0")).
  { unfold s0. now rewrite sample_retirement_lookup_other by reflexivity. }
  destruct (sail_run_hart_active_from_execution base size s0 ram step_no word
    ins reentrant t_irq t_reenter t_fetch s_body t_exec
    Hdispatch Hreenter Hfetch Help0 Hdecode Hexec) as [ta Hbody].
  destruct (sail_macro_retired_boundary_from_active
    (with_plain_ram_reads base size reject_effects) step_no exit_wait
    s ram s_irq s_body (active_csr_instruction_info s0 word ins reentrant)
    t_update ta cs' inc_cy inc_ir h'
    (strict_run_under_registers base size _ _ _ _ _ _ Hupdate) Hactive
    (strict_run_under_registers base size _ _ _ _ _ _ Hbody) Hactive_body Hnone_body
    Hnext Hx_body Hc_body Hcy Hir Hcsr) as (s' & tr & Hsail & HP & HX & HC & HT).
  rewrite Hmtime in HT. exists s', tr. auto.
Qed.

Theorem sail_csr_reg_macro_from_active `{FloatOps} cfg irqs mtime h s s_irq
    base size ram step_no exit_wait word csr rs1 rd sop
    txns tlb ic reentrant t_update t_irq t_reenter t_fetch
    s_body t_exec inc_cy inc_ir h' cs' :
  R_pc h s_irq ->
  R_xregs h s_irq ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s_irq = ('b"0") ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns
    (FetchOk 4 word (Some (I_CSRReg (csr_vm_op sop) rd rs1 csr)) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  Sail.ext_decode word = ST.returnM (ST.CSRReg (csr, ST.Regidx rs1, ST.Regidx rd, sop)) ->
  sail_run (registers_and_ram_reads base size) (Sail.update_mip tt)
    (s, ram) tt (s_irq, ram) t_update ->
  let s0 := sample_retirement_state s_irq in
  let p := ST.register_lookup SailPostlude.sail_priv_reg s0 in
  sail_run (registers_and_ram_reads base size) (Sail.dispatchInterrupt p)
    (s0, ram) None (s0, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint p)
    (s0, ram) reentrant (s0, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_Base word) (s0, ram) t_fetch ->
  sail_run (registers_and_ram_reads base size)
    (Sail.execute (ST.CSRReg (csr, ST.Regidx rs1, ST.Regidx rd, sop)))
    (put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 4), ram)
    Sail.RETIRE_SUCCESS (s_body, ram) t_exec ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None ->
  sail_nextpc s_body = hart_pc h' ->
  R_xregs h' s_body ->
  R_counters cs' s_body ->
  clock_gate s_body (ST.register_lookup SailPostlude.sail_priv_reg s_body) = inc_cy ->
  ST.register_lookup sail_minstret_increment_reg s_body = inc_ir ->
  hart_csr h' = bump_counters_with inc_cy inc_ir cs' ->
  ST.register_lookup sail_mtime_reg s_body = ST.register_lookup sail_mtime_reg s ->
  exists s' tr,
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros _ _ Hactive _ Help _ _ _ _ _ Hdecode Hupdate
    s0 p Hdispatch Hreenter Hfetch Hexec Hactive_body Hnone_body Hnext Hx_body
    Hc_body Hcy Hir Hcsr Hmtime.
  exact (sail_csr_macro_from_execution base size ram step_no exit_wait s s_irq
    word (ST.CSRReg (csr, ST.Regidx rs1, ST.Regidx rd, sop))
    reentrant t_update t_irq t_reenter t_fetch s_body t_exec inc_cy inc_ir h' cs'
    Hactive Help Hdecode Hupdate Hdispatch Hreenter Hfetch Hexec
    Hactive_body Hnone_body Hnext Hx_body Hc_body Hcy Hir Hcsr Hmtime).
Qed.

(* Handwritten CSR retirement, as a direct instance of [Step_CSR]. *)
Lemma hart_csr_reg_step `{FloatOps} cfg irqs mtime h csr rs1 rd op txns len raw tlb ic
    old_v src_v do_read do_write cs' :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (I_CSRReg op rd rs1 csr)) tlb ic) ->
  src_v = read_xreg h rs1 ->
  do_write = match op with
             | CsrRW => true
             | _ => negb (bool_decide (bv_unsigned rs1 = 0))
             end ->
  do_read = match op with
            | CsrRW => negb (bool_decide (bv_unsigned rd = 0))
            | _ => true
            end ->
  (if do_read then csr_read cfg (hart_csr h) (hart_priv h) irqs mtime csr = Some old_v
   else old_v = Z_to_bv 64 0) ->
  (if do_write then
     csr_write (hart_csr h) (hart_priv h) csr
       (match op with
        | CsrRW => src_v
        | CsrRS => bv_or old_v src_v
        | CsrRC => bv_and old_v (bv_not src_v)
        end) = Some cs'
   else cs' = hart_csr h) ->
  hart_step cfg irqs mtime h (HBus txns)
    (retire_csr_to (hart_csr h) csr do_write
       (write_xreg (set_csr (set_icache (set_tlb h tlb) ic)
         (if do_write then csr_latch_stip_on_stce_disable csr mtime (hart_csr h) cs'
          else cs')) rd old_v)
       (bv_add_Z (hart_pc h) len)).
Proof.
  intros Hw Hi Hf Hsrc Hdw Hdr Hread Hwrite.
  subst src_v do_read do_write.
  eapply Step_CSR; [exact Hw | exact Hi | exact Hf | | exact Hread | exact Hwrite].
  left. exists rs1. split; [reflexivity |]. split; [reflexivity | reflexivity].
Qed.

Lemma hart_csr_imm_step `{FloatOps} cfg irqs mtime h csr uimm rd op txns len raw tlb ic
    old_v do_read do_write cs' :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some (I_CSRImm op rd uimm csr)) tlb ic) ->
  do_write = match op with
             | CsrRW => true
             | _ => negb (bool_decide (bv_unsigned uimm = 0))
             end ->
  do_read = match op with
            | CsrRW => negb (bool_decide (bv_unsigned rd = 0))
            | _ => true
            end ->
  (if do_read then csr_read cfg (hart_csr h) (hart_priv h) irqs mtime csr = Some old_v
   else old_v = Z_to_bv 64 0) ->
  (if do_write then
     csr_write (hart_csr h) (hart_priv h) csr
       (match op with
        | CsrRW => zext64 uimm
        | CsrRS => bv_or old_v (zext64 uimm)
        | CsrRC => bv_and old_v (bv_not (zext64 uimm))
        end) = Some cs'
   else cs' = hart_csr h) ->
  hart_step cfg irqs mtime h (HBus txns)
    (retire_csr_to (hart_csr h) csr do_write
       (write_xreg (set_csr (set_icache (set_tlb h tlb) ic)
         (if do_write then csr_latch_stip_on_stce_disable csr mtime (hart_csr h) cs'
          else cs')) rd old_v)
       (bv_add_Z (hart_pc h) len)).
Proof.
  intros Hw Hi Hf Hdw Hdr Hread Hwrite.
  subst do_read do_write.
  eapply Step_CSR; [exact Hw | exact Hi | exact Hf | | exact Hread | exact Hwrite].
  right. exists uimm. repeat split.
Qed.
