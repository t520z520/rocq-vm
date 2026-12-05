From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart Decode FloatOps IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailWordOps Bitfield RamChunks BareFetch FetchWordAgreement SailFetchControl
  SailFetchPhysical SailBareTranslate SailCheckedRamRead PCBridge ClockBridge
  RamReadAdapter JumpAlignment DecodedBaseALU RvcDecode RvcFetch RvcComposition
  RvcFullComposition XRegBridge SailPostlude SailMacro TryStepSuccess SeqMacro
  StoreBuffer SailIrqUpdate ActiveOpImm HalfwordJumpComposition ExecEquiv_Upper.

Import ListNotations.
Open Scope Z_scope.

Local Lemma pending_trigger_disabled p :
  Sail.find_highest_priority_pending_trigger p = ST.returnM None.
Proof.
  unfold Sail.find_highest_priority_pending_trigger.
  rewrite SailPostlude.sail_sdtrig_disabled. reflexivity.
Qed.

Local Lemma memory_trigger_disabled p payload gva :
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

Inductive RvcIntegerBody :=
| RvcBaseALU (body : BaseALU)
| RvcLui (imm : bv 20).

Definition vm_rvc_body body rd : Instr :=
  match body with
  | RvcBaseALU c => vm_base_alu c rd
  | RvcLui imm => I_LUI rd (upper_imm imm)
  end.

Definition sail_rvc_body body rd : ST.instruction :=
  match body with
  | RvcBaseALU c => sail_base_alu c rd
  | RvcLui imm => ST.UTYPE (imm, ST.Regidx rd, ST.LUI)
  end.

Definition rvc_body_value body h : word64 :=
  match body with
  | RvcBaseALU c => base_alu_value c h
  | RvcLui imm => upper_imm imm
  end.

Lemma execute_rvc_body fallback body h s rd :
  R_xregs h s ->
  exists tr, sail_run (with_registers fallback) (Sail.execute (sail_rvc_body body rd))
    s Sail.RETIRE_SUCCESS (sail_xwrite s rd (rvc_body_value body h)) tr.
Proof.
  intro Hx. destruct body as [c | imm].
  - exact (execute_base_alu_body fallback c h s rd Hx).
  - destruct (sail_wX_bits_runs fallback s rd (upper_imm imm)) as [tw Hw].
    exists (tw ++ []).
    change (sail_run (with_registers fallback) (Sail.execute_UTYPE imm (ST.Regidx rd) ST.LUI)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd (upper_imm imm)) (tw ++ [])).
    unfold Sail.execute_UTYPE.
    eapply (sail_run_bind _ (Sail.wX_bits (ST.Regidx rd) (upper_imm imm)));
      [exact Hw | constructor].
Qed.

Definition retire_rvc_body h body rd tlb ic :=
  retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (rvc_body_value body h))
    (bv_add_Z (hart_pc h) 2).

Lemma hart_rvc_body_step `{FloatOps} cfg irqs mtime h body rd txns raw tlb ic :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk 2 raw (Some (vm_rvc_body body rd)) tlb ic) ->
  hart_step cfg irqs mtime h (HBus txns) (retire_rvc_body h body rd tlb ic).
Proof.
  intros Hw Hi Hf. destruct body as [c | imm].
  - exact (hart_base_alu_step cfg irqs mtime h c rd txns 2 raw tlb ic Hw Hi Hf).
  - exact (Step_UpperImm cfg irqs mtime h txns 2 raw tlb ic rd (upper_imm imm)
      false Hw Hi Hf).
Qed.

(** State and instruction metadata after a compressed instruction's
    ExecuteAs dispatch to a base integer ALU instruction. *)
Definition active_rvc_alu_body_state h s body rd : ST.regstate :=
  sail_xwrite (put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 2)) rd
    (rvc_body_value body h).

Definition active_rvc_redirect_info half s ins redirected reentrant : ST.instr_info :=
  {| ST.instr_info_fetch_privilege := ST.register_lookup sail_priv_reg s;
     ST.instr_info_fetch_trigger_reentrance := reentrant;
     ST.instr_info_fetched_instruction := ins;
     ST.instr_info_executed_instruction := Some redirected;
     ST.instr_info_instbits := @Sail.zero_extend' 16 32 half;
     ST.instr_info_compressed := true |}.

(** The execution tail of [sail_run_hart_active_rvc_alu], generalized from
    RETIRE_SUCCESS after an ALU body to any result/state produced by the one
    ExecuteAs redirect. [put_sail_nextpc] changes nextPC only; PC is framed by
    [sail_pc_put_nextpc] from PCBridge. *)
Theorem sail_run_hart_active_rvc_redirect base size s ram step_no half ins
    redirected result s_final reentrant t_irq t_reenter t_fetch t_redirect :
  sail_misa_c_enabled s ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed half) s ins s tr) ->
  Sail.execute ins = ST.returnM (ST.ExecuteAs redirected) ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_RVC half) (s, ram) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  sail_run (registers_and_ram_reads base size)
    (Sail.execute redirected)
    (put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 2), ram)
    result (s_final, ram) t_redirect ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute (result, active_rvc_redirect_info half s ins redirected reentrant))
    (s_final, ram) tr.
Proof.
  intros Hc [td Hd] Hlower Hirq Hreenter Hfetch Help Hredirect.
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hd)
    as Hdec.
  destruct (sail_zca_check_runs reject_effects s Hc) as [tz Hz].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hz)
    as Hzca.
  set (s_pc := put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 2)).
  assert (Hlanding : exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.is_landing_pad_expected tt) (s, ram) false (s, ram) tr).
  { eexists. unfold Sail.is_landing_pad_expected.
    econstructor; [reflexivity |]. cbn beta. rewrite Help. constructor. }
  destruct Hlanding as [tlp Hlp].
  assert (Hfirst : exists tp, sail_run (registers_and_ram_reads base size)
    (Sail.execute ins) (s_pc, ram) (ST.ExecuteAs redirected) (s_pc, ram) tp).
  { eexists. rewrite Hlower. apply SailRunRet. }
  destruct Hfirst as [tp Htp].
  unfold Sail.run_hart_active. eexists.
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
  active_step Hdec.
  cbn [Sail.get_config_print_instr]. repeat rewrite mr_seq_return.
  active_step Hlp.
  cbn beta iota zeta.
  active_step Hzca.
  cbn beta iota zeta.
  active_reg.
  eapply run_lift_then_catch2; [intros; reflexivity | |].
  { econstructor; [reflexivity | constructor]. }
  cbn beta iota zeta.
  active_step Htp.
  cbn beta iota zeta.
  eapply run_lift_then_catch2; [intros; reflexivity | exact Hredirect |].
  cbn beta iota zeta. constructor.
Qed.

Definition active_rvc_alu_instruction_info half s ins body rd reentrant :=
  active_rvc_redirect_info half s ins (sail_rvc_body body rd) reentrant.

Theorem sail_run_hart_active_rvc_alu base size hs s ram step_no half ins body rd reentrant
    t_irq t_reenter t_fetch :
  R_xregs hs s ->
  sail_misa_c_enabled s ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.ext_decode_compressed half) s ins s tr) ->
  Sail.execute ins = ST.returnM (ST.ExecuteAs (sail_rvc_body body rd)) ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_RVC half) (s, ram) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute (ST.Retire_Success tt,
       active_rvc_alu_instruction_info half s ins body rd reentrant))
    (active_rvc_alu_body_state hs s body rd, ram) tr.
Proof.
  intros Hx Hc Hdecode Hlower Hirq Hreenter Hfetch Help.
  set (s_pc := put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 2)).
  assert (Hx_pc : R_xregs hs s_pc).
  { intro r. unfold s_pc. rewrite nextpc_write_preserves_xread. exact (Hx r). }
  destruct (execute_rvc_body reject_effects body hs s_pc rd Hx_pc) as [tb Hb].
  unfold active_rvc_alu_instruction_info, active_rvc_alu_body_state.
  apply (sail_run_hart_active_rvc_redirect base size s ram step_no half ins
    (sail_rvc_body body rd) (ST.Retire_Success tt) _ reentrant
    t_irq t_reenter t_fetch tb).
  - exact Hc.
  - exact Hdecode.
  - exact Hlower.
  - exact Hirq.
  - exact Hreenter.
  - exact Hfetch.
  - exact Help.
  - exact (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hb).
Qed.

(* ------------------------------------------------------------------ *)
(* Symbolic C.ADDI body state and instruction info.                    *)
(* ------------------------------------------------------------------ *)

Definition active_c_addi_body_state h s imm rd : ST.regstate :=
  sail_xwrite (put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 2)) rd
    (base_alu_value (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd) h).

Definition active_c_addi_instruction_info h s imm rd reentrant : ST.instr_info :=
  {| ST.instr_info_fetch_privilege := ST.register_lookup sail_priv_reg s;
     ST.instr_info_fetch_trigger_reentrance := reentrant;
     ST.instr_info_fetched_instruction := ST.C_ADDI (imm, ST.Regidx rd);
     ST.instr_info_executed_instruction := Some
       (ST.ITYPE (@Sail.sign_extend' 6 12 imm, ST.Regidx rd, ST.Regidx rd, ST.ADDI));
     ST.instr_info_instbits := @Sail.zero_extend' 16 32 h;
     ST.instr_info_compressed := true |}.

(* ------------------------------------------------------------------ *)
(* Actual F_RVC C.ADDI path through run_hart_active.                   *)
(* The first execute returns ExecuteAs (ITYPE ...), which the active   *)
(* step re-dispatches to the second execute.                            *)
(* ------------------------------------------------------------------ *)

Theorem sail_run_hart_active_c_addi base size hs s ram step_no half imm rd reentrant
    t_irq t_reenter t_fetch :
  R_xregs hs s ->
  sail_misa_c_enabled s ->
  rvc_ci_fields half imm rd ->
  ST.Regidx rd <> ST.Regidx rvc_x0 ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_RVC half) (s, ram) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute (ST.Retire_Success tt,
       active_c_addi_instruction_info half s imm rd reentrant))
    (active_c_addi_body_state hs s imm rd, ram) tr.
Proof.
  intros Hx Hc Hfields Hrd Hirq Hreenter Hfetch Help.
  exact (sail_run_hart_active_rvc_alu base size hs s ram step_no half
    (ST.C_ADDI (imm, ST.Regidx rd))
    (RvcBaseALU (BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd)) rd reentrant
    t_irq t_reenter t_fetch Hx Hc
    (sail_decode_c_addi_runs reject_effects s half imm rd Hc Hfields Hrd)
    (sail_execute_c_addi imm rd) Hirq Hreenter Hfetch Help).
Qed.

(* ------------------------------------------------------------------ *)
(* Value and fetch bridge for the Hart C.ADDI step.                    *)
(* ------------------------------------------------------------------ *)

Lemma sext64_sign_extend12 (imm : bv 6) :
  sext64 imm = sext64 (@Sail.sign_extend' 6 12 imm).
Proof.
  change (sext64 imm = sext64 (bv_sign_extend 12 imm)).
  unfold sext64.
  apply bv_eq.
  rewrite !bv_sign_extend_unsigned.
  rewrite (bv_sign_extend_signed 12 imm).
  all: try reflexivity.
  all: change (6 <= 12)%N; lia.
Qed.

Lemma rvc_fields_compressed (half : word16) (imm : bv 6) (rd : reg_id) :
  rvc_ci_fields half imm rd -> is_compressed half = true.
Proof.
  intros [Hq _ _ _]. unfold is_compressed. rewrite Hq.
  vm_compute. reflexivity.
Qed.

Local Lemma fetch_half_bare_addi cfg cs tlb ic priv pa ram :
  translation_active cs (effective_priv cs priv AccFetch) = false ->
  fetch_permission cfg cs priv pa ->
  fetch_half cfg cs tlb ic priv pa [ram_read_txn ram RFetch (pa, W2)]
    (HalfOk (ram_half ram pa) tlb (icache_insert_half ic pa (ram_half ram pa))).
Proof.
  intros Hbare [Hpmp Hpma]. eapply FetchHalf_BusOk with (txns := []).
  - now apply Trans_Bare.
  - exact Hpmp.
  - exact Hpma.
Qed.

Lemma fetch_rvc_bare_ram cfg h ram base size (half : word16) ins :
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  bv_bit pc 0 = false ->
  ram_half ram pc = half ->
  is_compressed half = true ->
  decode16 half = Some ins ->
  translation_active cs (effective_priv cs priv AccFetch) = false ->
  fetch_permission cfg cs priv pc ->
  range_contains base size pc W2 = true ->
  exists ic,
    fetch_instr cfg h [ram_read_txn ram RFetch (pc, W2)]
      (FetchOk 2 (BitOps.zext32 half)
        (Some ins) (hart_tlb h) ic) /\
    bus_txns_step (ram_bus_step base size)
      [ram_read_txn ram RFetch (pc, W2)] ram ram.
Proof.
  intros pc cs priv Halign Hhalf Hcomp Hdecode Hbare Hperm Hrange.
  eexists. split.
  - rewrite <- Hdecode.
    rewrite <- Hhalf.
    eapply Fetch_Compressed; [exact Halign | |].
    + eapply fetch_half_bare_addi; [exact Hbare | exact Hperm].
    + now rewrite Hhalf.
  - cbn [ram_read_txn]. econstructor; [now apply Ram_Load | constructor].
Qed.

Lemma fetch_c_addi_bare_ram cfg h ram base size (half : word16) (imm : bv 6) (rd : reg_id) :
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  bv_bit pc 0 = false ->
  ram_half ram pc = half ->
  rvc_ci_fields half imm rd ->
  translation_active cs (effective_priv cs priv AccFetch) = false ->
  fetch_permission cfg cs priv pc ->
  range_contains base size pc W2 = true ->
  exists ic,
    fetch_instr cfg h [ram_read_txn ram RFetch (pc, W2)]
      (FetchOk 2 (BitOps.zext32 half)
        (Some (I_OpImm AluADD rd rd (sext64 imm))) (hart_tlb h) ic) /\
    bus_txns_step (ram_bus_step base size)
      [ram_read_txn ram RFetch (pc, W2)] ram ram.
Proof.
  intros pc cs priv Halign Hhalf Hfields.
  exact (fetch_rvc_bare_ram cfg h ram base size half _
    Halign Hhalf (rvc_fields_compressed half imm rd Hfields)
    (vm_decode_c_ci half imm rd Hfields)).
Qed.

Definition retire_c_addi h tlb ic (imm : bv 6) (rd : reg_id) : HartState :=
  retire_to
    (write_xreg (set_icache (set_tlb h tlb) ic) rd
      (eval_alu64 AluADD (read_xreg h rd) (sext64 imm)))
    (bv_add_Z (hart_pc h) 2).

Lemma hart_c_addi_step `{FloatOps} cfg irqs mtime h tlb ic txns (half : word16) (imm : bv 6) (rd : reg_id) :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns
    (FetchOk 2 (BitOps.zext32 half)
      (Some (I_OpImm AluADD rd rd (sext64 imm))) tlb ic) ->
  hart_step cfg irqs mtime h (HBus txns) (retire_c_addi h tlb ic imm rd).
Proof.
  intros Hw Hint Hf.
  eapply Step_IntALU; [exact Hw | exact Hint | exact Hf |].
  left. exists AluADD, rd, (sext64 imm). split; [reflexivity |].
  reflexivity.
Qed.
