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
  RvcFullComposition RvcAddiComposition XRegBridge SailPostlude SailMacro
  TryStepSuccess SeqMacro StoreBuffer SailIrqUpdate ActiveOpImm
  HalfwordJumpComposition.

Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Local helpers shared by the C.ADDI assembly.                       *)
(* ------------------------------------------------------------------ *)

Local Lemma strict_run_under_registers base size A (m : ST.M A) st v st' tr :
  sail_run (registers_and_ram_reads base size) m st v st' tr ->
  sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    m st v st' tr.
Proof.
  apply (sail_run_embed _ _ (fun x => x)).
  intros U oc [s ram] a p H. destruct oc; exact H.
Qed.

Local Lemma registered_ram_reads_run_sound base size A (m : ST.M A) st v st' tr :
  sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    m st v st' tr ->
  bus_txns_step (ram_bus_step base size) (ram_reads base size tr) (snd st) (snd st').
Proof.
  intro Hrun.
  assert (Hstrict : sail_run (registers_and_ram_reads base size) m st v st' tr).
  { apply (sail_run_embed (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      (registers_and_ram_reads base size) (fun x => x)); [|exact Hrun].
    intros U oc [s ram] a p H. destruct oc; exact H. }
  exact (proj1 (registers_and_ram_reads_sound _ _ _ _ _ _ _ _ Hstrict)).
Qed.

Local Ltac solve_active_frame :=
  first [reflexivity |
    let x := fresh "x" in let Hord := fresh "Hord" in
    intros x Hord; apply sail_xreg_ordinal_range in Hord;
    cbn [sail_mtime_reg sail_mcycle_reg sail_minstret_reg sail_minstret_increment_reg
         sail_mcountinhibit_reg sail_priv_reg ST.register_beq];
    first [reflexivity |
      apply Z.eqb_neq;
      lazymatch goal with
      | |- ?dst <> ?ord =>
        let n := eval vm_compute in dst in change (n <> ord); lia
      end]].

Local Lemma active_rvc_alu_body_lookup q h s (body : RvcIntegerBody) (rd : reg_id) :
  ST.register_beq q sail_nextpc_reg = false ->
  (forall x, sail_xreg rd = Some x ->
    ST.register_beq q (ST.R_bitvector_64 x) = false) ->
  ST.register_lookup q (active_rvc_alu_body_state h s body rd) = ST.register_lookup q s.
Proof.
  intros Hpc Hx. unfold active_rvc_alu_body_state, put_sail_nextpc.
  rewrite sail_xwrite_lookup_other by exact Hx.
  now apply register_lookup_set_other.
Qed.

Local Lemma read_xreg_retire_to h pc r :
  read_xreg (retire_to h pc) r = read_xreg h r.
Proof. unfold retire_to, set_csr, set_pc, read_xreg. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* C.ADDI paired macro with a matching Hart W2 fetch and Sail active   *)
(* step.  Quiescent setup runs are supplied explicitly here.           *)
(* ------------------------------------------------------------------ *)

Theorem rvc_alu_macro_from_matching_fetch `{FloatOps} cfg irqs mtime h s s_irq
    base size ram step_no exit_wait (half : word16) ins (body : RvcIntegerBody) (rd : reg_id)
    txns tlb ic reentrant t_update t_irq t_reenter t_fetch :
  (forall sd, sail_misa_c_enabled sd ->
    exists tr, sail_run (with_registers reject_effects)
      (Sail.ext_decode_compressed half) sd ins sd tr) ->
  Sail.execute ins = ST.returnM (ST.ExecuteAs (sail_rvc_body body rd)) ->
  R_pc h s_irq ->
  R_xregs h s_irq ->
  R_counters (hart_csr h) s_irq ->
  R_counter_inhibit (hart_csr h) s_irq ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s_irq = ('b"0") ->
  sail_misa_c_enabled s_irq ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns
    (FetchOk 2 (BitOps.zext32 half)
      (Some (vm_rvc_body body rd)) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  sail_run (registers_and_ram_reads base size) (Sail.update_mip tt)
    (s, ram) tt (s_irq, ram) t_update ->
  let s0 := sample_retirement_state s_irq in
  let p := ST.register_lookup sail_priv_reg s0 in
  sail_run (registers_and_ram_reads base size) (Sail.dispatchInterrupt p)
    (s0, ram) None (s0, ram) t_irq ->
  sail_run (registers_and_ram_reads base size) (Sail.prevent_reentrance ST.TA_Breakpoint p)
    (s0, ram) reentrant (s0, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_RVC half) (s0, ram) t_fetch ->
  let h' := retire_rvc_body h body rd tlb ic in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s_irq) 1.
Proof.
  intros Hdecode Hlower Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help Hcm Hempty Hw Hint Hf Hb
    Hupdate s0 p Hdispatch Hreenter Hfetch h'.
  assert (Hpc0 : R_pc h s0).
  { unfold R_pc in *. unfold s0, sail_pc. rewrite sample_retirement_lookup_other by reflexivity.
    exact Hpc. }
  assert (Hx0 : R_xregs h s0).
  { intro r. unfold s0. rewrite sample_retirement_preserves_xread. apply Hx. }
  assert (Help0 : ST.register_lookup (ST.R_bitvector_1 ST.elp) s0 = ('b"0")).
  { unfold s0. now rewrite sample_retirement_lookup_other by reflexivity. }
  assert (Hcm0 : sail_misa_c_enabled s0).
  { unfold s0. apply sail_misa_c_enabled_sample. exact Hcm. }
  destruct (sail_run_hart_active_rvc_alu base size h s0 ram step_no half ins body rd reentrant
    t_irq t_reenter t_fetch Hx0 Hcm0 (Hdecode s0 Hcm0) Hlower Hdispatch Hreenter Hfetch Help0)
    as [ta Hbody].
  set (s_body := active_rvc_alu_body_state h s0 body rd) in *.
  assert (Hbuf : hart_sbuf h' = []).
  { unfold h', retire_rvc_body, retire_to, write_xreg, set_csr, set_pc, set_tlb, set_icache.
    destruct (bool_decide (bv_unsigned rd = 0)); cbn; exact Hempty. }
  assert (Hmacro : hart_seq_macro_step cfg irqs mtime (ram_bus_step base size)
      h ram txns h' ram).
  { pose proof (hart_rvc_body_step cfg irqs mtime h body rd txns (BitOps.zext32 half) tlb ic Hw Hint Hf)
      as Hstep.
    replace h' with (set_sbuf h' []) at 1.
    2: { destruct h'; cbn in Hbuf; now subst. }
    replace txns with (hart_event_txns (HBus txns) ++ map drain_txn (hart_sbuf h'))
      by now rewrite Hbuf, app_nil_r.
    eapply SeqMacro with (b1 := ram); eauto using BoundaryBus.
    rewrite Hbuf. constructor. }
  assert (Hbody_pc : sail_nextpc s_body = hart_pc h').
  { unfold s_body, active_rvc_alu_body_state, h', retire_rvc_body, retire_to, write_xreg,
      set_csr, set_pc, set_tlb, set_icache.
    cbn. rewrite xwrite_preserves_sail_nextpc.
    rewrite sail_nextpc_put_nextpc.
    unfold R_pc in Hpc0. rewrite Hpc0.
    change (bv_add (sail_pc s0) (Z_to_bv 64 2) = bv_add_Z (sail_pc s0) 2).
    apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity. }
  assert (Hbody_x : R_xregs h' s_body).
  { assert (Hh1 : R_xregs (set_icache (set_tlb h tlb) ic)
        (put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 2))).
    { intro r. unfold set_icache, set_tlb, read_xreg.
      rewrite nextpc_write_preserves_xread. cbn. apply Hx0. }
    pose proof (R_xregs_write (set_icache (set_tlb h tlb) ic)
      (put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 2)) rd
      (rvc_body_value body h) Hh1)
      as Hr.
    intro r. unfold h', retire_rvc_body.
    rewrite read_xreg_retire_to.
    unfold s_body, active_rvc_alu_body_state. exact (Hr r). }
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg s_body =
      ST.HART_ACTIVE tt).
  { unfold s_body, s0. rewrite active_rvc_alu_body_lookup,
      sample_retirement_lookup_other by solve_active_frame. exact Hactive. }
  assert (Hnone_body : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body =
      None).
  { unfold s_body, s0. rewrite active_rvc_alu_body_lookup,
      sample_retirement_lookup_other by solve_active_frame. exact Hnone. }
  assert (Hc_body : R_counters (hart_csr h) s_body).
  { unfold R_counters, s_body, s0. destruct Hc as [Hcyc Hinst].
    split; rewrite active_rvc_alu_body_lookup, sample_retirement_lookup_other
      by solve_active_frame; assumption. }
  assert (Hcy_body : clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  { unfold s_body, s0, clock_gate.
    rewrite !active_rvc_alu_body_lookup, !sample_retirement_lookup_other
      by solve_active_frame.
    exact (clock_gate_agrees (hart_csr h) s_irq (ST.register_lookup sail_priv_reg s_irq)
      Hinh Hcy). }
  assert (Hir_body : ST.register_lookup sail_minstret_increment_reg s_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)).
  { unfold s_body, s0. rewrite active_rvc_alu_body_lookup by solve_active_frame.
    rewrite sample_retirement_latch. now apply retire_gate_agrees. }
  assert (Hcsr : hart_csr h' = bump_counters true (hart_csr h)).
  { unfold h', retire_rvc_body, retire_to, write_xreg, set_tlb, set_icache.
    destruct (bool_decide (bv_unsigned rd = 0)); cbn; reflexivity. }
  destruct (sail_macro_retired_boundary_from_active
    (with_plain_ram_reads base size reject_effects) step_no exit_wait
    s ram s_irq s_body (active_rvc_alu_instruction_info half s0 ins body rd reentrant)
    t_update ta (hart_csr h) _ _ h'
    (strict_run_under_registers base size _ _ _ _ _ _ Hupdate) Hactive
    (strict_run_under_registers base size _ _ _ _ _ _ Hbody)
    Hactive_body Hnone_body Hbody_pc Hbody_x Hc_body Hcy_body Hir_body Hcsr)
    as (s' & tr & Hsail & HP & HX & HC & HT).
  unfold s_body, s0 in HT.
  rewrite active_rvc_alu_body_lookup, sample_retirement_lookup_other in HT by
    solve_active_frame.
  exists s', tr. split; [exact Hmacro |]. split; [exact Hsail |].
  split; [|exact (conj HP (conj HX (conj HC HT)))].
  exact (registered_ram_reads_run_sound base size _ _ _ _ _ _ Hsail).
Qed.

Theorem c_addi_macro_from_matching_fetch `{FloatOps} cfg irqs mtime h s s_irq
    base size ram step_no exit_wait (half : word16) (imm : bv 6) (rd : reg_id)
    txns tlb ic reentrant t_update t_irq t_reenter t_fetch :
  rvc_ci_fields half imm rd ->
  ST.Regidx rd <> ST.Regidx rvc_x0 ->
  R_pc h s_irq ->
  R_xregs h s_irq ->
  R_counters (hart_csr h) s_irq ->
  R_counter_inhibit (hart_csr h) s_irq ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s_irq = ('b"0") ->
  sail_misa_c_enabled s_irq ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns
    (FetchOk 2 (BitOps.zext32 half)
      (Some (I_OpImm AluADD rd rd (sext64 imm))) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  sail_run (registers_and_ram_reads base size) (Sail.update_mip tt)
    (s, ram) tt (s_irq, ram) t_update ->
  let s0 := sample_retirement_state s_irq in
  let p := ST.register_lookup sail_priv_reg s0 in
  sail_run (registers_and_ram_reads base size) (Sail.dispatchInterrupt p)
    (s0, ram) None (s0, ram) t_irq ->
  sail_run (registers_and_ram_reads base size) (Sail.prevent_reentrance ST.TA_Breakpoint p)
    (s0, ram) reentrant (s0, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_RVC half) (s0, ram) t_fetch ->
  let h' := retire_c_addi h tlb ic imm rd in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s_irq) 1.
Proof.
  intros Hfields Hrd.
  pose (body := BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd).
  assert (Hvm : vm_base_alu body rd = I_OpImm AluADD rd rd (sext64 imm)).
  { unfold body. cbn [vm_base_alu]. now rewrite <- sext64_sign_extend12. }
  assert (Hretire : retire_base_alu h body rd tlb ic 2 = retire_c_addi h tlb ic imm rd).
  { unfold retire_base_alu, retire_c_addi, body. cbn [base_alu_value].
    now rewrite <- sext64_sign_extend12. }
  pose proof (@rvc_alu_macro_from_matching_fetch H cfg irqs mtime h s s_irq
    base size ram step_no exit_wait half (ST.C_ADDI (imm, ST.Regidx rd)) (RvcBaseALU body) rd
    txns tlb ic reentrant t_update t_irq t_reenter t_fetch
    (fun sd Hc => sail_decode_c_addi_runs reject_effects sd half imm rd Hc Hfields Hrd)
    (sail_execute_c_addi imm rd)) as Hmacro.
  cbn [vm_rvc_body] in Hmacro.
  change (retire_rvc_body h (RvcBaseALU body) rd tlb ic) with
    (retire_base_alu h body rd tlb ic 2) in Hmacro.
  now rewrite Hvm, Hretire in Hmacro.
Qed.

(* ------------------------------------------------------------------ *)
(* Quiescent frames for the fully discharged C.ADDI macro.             *)
(* ------------------------------------------------------------------ *)

Local Lemma quiescent_irq_xread s r :
  sail_xread (quiescent_irq_state s) r = sail_xread s r.
Proof.
  unfold sail_xread. destruct (sail_xreg r) as [x|] eqn:Hx; [|reflexivity].
  apply sail_xreg_ordinal_range in Hx.
  unfold quiescent_irq_state. rewrite SailIrqUpdate.update_mip_state_lookup_other; [reflexivity |].
  cbn [SailIrqUpdate.r_mip ST.register_beq]. apply Z.eqb_neq.
  lazymatch goal with
  | |- ?ord <> ?dst =>
    let n := eval vm_compute in dst in change (ord <> n); lia
  end.
Qed.

Local Lemma quiescent_irq_preserves_opimm_state h s :
  R_opimm_initial h s -> R_opimm_initial h (quiescent_irq_state s).
Proof.
  intros [Hp Hx Hc Hinh Hcy Hir Ha Ht Hl].
  constructor.
  - unfold R_pc, sail_pc, quiescent_irq_state in *. now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - intro r. rewrite quiescent_irq_xread. apply Hx.
  - unfold R_counters, quiescent_irq_state in *. now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold R_counter_inhibit, quiescent_irq_state in *. now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
Qed.

Local Lemma sail_misa_c_enabled_quiescent_irq_state s :
  sail_misa_c_enabled s -> sail_misa_c_enabled (quiescent_irq_state s).
Proof.
  intro H.
  unfold sail_misa_c_enabled, sail_misa_reg, quiescent_irq_state in *.
  now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
Qed.

Local Lemma sail_priv_quiescent_irq_state s :
  ST.register_lookup sail_priv_reg (quiescent_irq_state s) =
  ST.register_lookup sail_priv_reg s.
Proof.
  unfold quiescent_irq_state.
  now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Fully discharged symbolic C.ADDI macro.                             *)
(* ------------------------------------------------------------------ *)

Theorem rvc_alu_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (half : word16) ins (body : RvcIntegerBody) (rd : reg_id) r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  sail_misa_c_enabled s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let pc := hart_pc h in
  ram_half ram pc = half ->
  is_compressed half = true ->
  decode16 half = Some (vm_rvc_body body rd) ->
  (forall sd, sail_misa_c_enabled sd ->
    exists tr, sail_run (with_registers reject_effects)
      (Sail.ext_decode_compressed half) sd ins sd tr) ->
  Sail.execute ins = ST.returnM (ST.ExecuteAs (sail_rvc_body body rd)) ->
  bv_bit pc 0 = false ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  range_contains base size pc W2 = true ->
  let s0 := sample_retirement_state (quiescent_irq_state s) in
  range_contains base size (sail_pc s0) W4 = true ->
  Z.rem (bv_unsigned (sail_pc s0)) 4 = 0 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned (sail_pc s0) + 4 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned (sail_pc s0) + 4 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s0 = None ->
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s0)
    (ST.Physaddr (sail_pc s0)) 4 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s0) i) =
    Z_to_bv 2 0) ->
  exists ic s' tr,
    let h' := retire_rvc_body h body rd (hart_tlb h) ic in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      [ram_read_txn ram RFetch (hart_pc h, W2)] h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hwait Hint Hcm Hpriv
    pc Hhalf Hcomp Hvm Hdecode Hlower Halign Hbare Hperm Hrange2 s0 Hrange0 Hrem0 Hclint0 Hsig0
    Hhtif0 Hmatch0 Hexec0 Hpmp0.
  set (sI := quiescent_irq_state s) in *.
  assert (Hinit_irq : R_opimm_initial h sI)
    by (now apply quiescent_irq_preserves_opimm_state).
  destruct Hinit_irq as [Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help].
  destruct Hirq as [Hmip Hmie Hmsip Hsig Htm Hstce].
  destruct (SailIrqUpdate.update_mip_no_irq reject_effects s Hmip Hmsip Hsig Htm Hstce)
    as [tu Hu].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hu) as Hupdate.
  set (p := ST.register_lookup sail_priv_reg s0) in *.
  assert (Hmie0 : ST.register_lookup SailIrqUpdate.r_mie s0 = SailIrqUpdate.sail_zero64).
  { unfold s0, sI, quiescent_irq_state.
    now rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity. }
  destruct (SailIrqUpdate.dispatchInterrupt_quiescent_machine_runs base size s0 ram p Hmie0)
    as [ti Hdispatch].
  destruct (SailIrqUpdate.prevent_reentrance_breakpoint_runs_ram base size s0 ram p)
    as [te Hreenter].
  destruct (fetch_rvc_bare_ram cfg h ram base size half (vm_rvc_body body rd)
    Halign Hhalf Hcomp Hvm Hbare Hperm Hrange2) as [ic [Hf Hb]].
  assert (Hpc0 : sail_pc s0 = hart_pc h).
  { unfold s0, sI, sail_pc, R_pc, quiescent_irq_state in *.
    rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity.
    unfold sail_pc in Hpc.
    rewrite SailIrqUpdate.update_mip_state_lookup_other in Hpc by reflexivity.
    symmetry. exact Hpc. }
  assert (Hword : @subrange_vec_dec 32 (ram_word32 ram (sail_pc s0)) 15 0 = half).
  { rewrite Hpc0, ram_word32_low16. exact Hhalf. }
  assert (Hlow : bv_extract 0 2
      (@subrange_vec_dec 32 (ram_word32 ram (sail_pc s0)) 15 0) <> Z_to_bv 2 3).
  { rewrite Hword.
    unfold is_compressed in Hcomp.
    apply Bool.negb_true_iff in Hcomp.
    apply bool_decide_eq_false_1 in Hcomp.
    intro Heq. apply Hcomp.
    apply (f_equal bv_unsigned) in Heq.
    vm_compute in Heq. exact Heq. }
  assert (Hcm_irq : sail_misa_c_enabled sI).
  { unfold sI. apply sail_misa_c_enabled_quiescent_irq_state. exact Hcm. }
  assert (Hcm0 : sail_misa_c_enabled s0).
  { unfold s0. apply sail_misa_c_enabled_sample. exact Hcm_irq. }
  assert (Hpriv0 : ST.register_lookup sail_priv_reg s0 = ST.Machine).
  { unfold s0, sI, sail_priv_reg, quiescent_irq_state.
    rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity.
    exact Hpriv. }
  assert (Hmt : ST.register_lookup sail_mtime_reg sI =
      ST.register_lookup sail_mtime_reg s).
  { unfold sI, quiescent_irq_state.
    now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. }
  rewrite <- Hmt.
  destruct (sail_fetch_rvc_bare_machine base size s0 ram r
    Hpriv0 Hrange0 Hrem0 Hclint0 Hsig0 Hhtif0 Hmatch0 Hexec0 Hpmp0 Hlow Hcm0)
    as [tf Hfetch0].
  rewrite Hword in Hfetch0.
  exists ic.
  refine (@rvc_alu_macro_from_matching_fetch H cfg irqs mtime h s sI
    base size ram step_no exit_wait half ins body rd
    [ram_read_txn ram RFetch (hart_pc h, W2)] (hart_tlb h) ic false
    tu ti te tf
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - exact Hdecode.
  - exact Hlower.
  - exact Hpc.
  - exact Hx.
  - exact Hc.
  - exact Hinh.
  - exact Hcy.
  - exact Hir.
  - exact Hactive.
  - exact Hnone.
  - exact Help.
  - exact Hcm_irq.
  - exact Hempty.
  - exact Hwait.
  - exact Hint.
  - exact Hf.
  - exact Hb.
  - exact Hupdate.
  - exact Hdispatch.
  - exact Hreenter.
  - exact Hfetch0.
Qed.
Theorem c_addi_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (half : word16) (imm : bv 6) (rd : reg_id) r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  sail_misa_c_enabled s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let pc := hart_pc h in
  ram_half ram pc = half ->
  rvc_ci_fields half imm rd ->
  ST.Regidx rd <> ST.Regidx rvc_x0 ->
  bv_bit pc 0 = false ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  range_contains base size pc W2 = true ->
  let s0 := sample_retirement_state (quiescent_irq_state s) in
  range_contains base size (sail_pc s0) W4 = true ->
  Z.rem (bv_unsigned (sail_pc s0)) 4 = 0 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned (sail_pc s0) + 4 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned (sail_pc s0) + 4 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s0 = None ->
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s0)
    (ST.Physaddr (sail_pc s0)) 4 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s0) i) =
    Z_to_bv 2 0) ->
  exists ic s' tr,
    let h' := retire_c_addi h (hart_tlb h) ic imm rd in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      [ram_read_txn ram RFetch (hart_pc h, W2)] h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hw Hint Hc Hpriv pc Hhalf Hfields Hrd.
  pose (body := BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd).
  assert (Hvm : decode16 half = Some (vm_base_alu body rd)).
  { unfold body. cbn [vm_base_alu]. rewrite <- sext64_sign_extend12.
    now apply vm_decode_c_ci. }
  pose proof (@rvc_alu_bare_quiescent_macro_full H cfg irqs mtime h s
    base size ram step_no exit_wait half (ST.C_ADDI (imm, ST.Regidx rd)) (RvcBaseALU body) rd r
    Hinit Hirq Hempty Hw Hint Hc Hpriv Hhalf (rvc_fields_compressed half imm rd Hfields)
    Hvm (fun sd Hcd => sail_decode_c_addi_runs reject_effects sd half imm rd Hcd Hfields Hrd)
    (sail_execute_c_addi imm rd)) as Hmacro.
  cbn zeta in *.
  unfold body, retire_rvc_body in Hmacro.
  cbn [rvc_body_value base_alu_value] in Hmacro.
  rewrite <- sext64_sign_extend12 in Hmacro.
  exact Hmacro.
Qed.
