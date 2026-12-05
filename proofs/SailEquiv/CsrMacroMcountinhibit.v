From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode PMP Sv39.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailWordOps Bitfield XRegBridge PCBridge
  RamReadAdapter ClockBridge CounterCsrWrite StoreBuffer SeqMacro SailMacro
  TryStepSuccess BareFetch SailEarlyReturn CsrBodyMcountinhibit CsrExecCore
  ActiveOpImm FetchWordAgreement CsrComposition CsrDecodeMcountinhibit.
From RocqVMProofs.SailEquiv Require SailPostlude SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.

Local Instance csr_macro_regidx_eq_dec : EqDecision ST.regidx := ST.Decidable_eq_regidx.
Local Instance csr_macro_access_eq_dec : EqDecision ST.CSRAccessType :=
  ST.Decidable_eq_CSRAccessType.

Definition csrrwi_mcountinhibit_csr : csr_addr :=
  counter_csr_address WriteMcountinhibit.

Definition csrrwi_mcountinhibit_inc_cy (cs' : CsrState) : bool :=
  negb (bv_bit (csr_mcountinhibit cs') 0).

Definition csrrwi_mcountinhibit_inc_ir (h : HartState) : bool :=
  negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2).

Definition csrrwi_mcountinhibit_post
    (h : HartState) (cs' : CsrState) (tlb : TlbState) (ic : ICacheState) : HartState :=
  retire_csr_to (hart_csr h) csrrwi_mcountinhibit_csr true
    (set_csr (set_icache (set_tlb h tlb) ic) cs')
    (bv_add_Z (hart_pc h) 4).

Lemma csrrwi_mcountinhibit_post_csr h cs' tlb ic :
  hart_csr (csrrwi_mcountinhibit_post h cs' tlb ic) =
  bump_counters_with (csrrwi_mcountinhibit_inc_cy cs')
    (csrrwi_mcountinhibit_inc_ir h) cs'.
Proof.
  unfold csrrwi_mcountinhibit_post, csrrwi_mcountinhibit_csr,
    csrrwi_mcountinhibit_inc_cy, csrrwi_mcountinhibit_inc_ir.
  unfold retire_csr_to.
  cbn [set_csr set_pc set_icache set_tlb].
  assert (Hnot : bool_decide
      (bv_unsigned (counter_csr_address WriteMcountinhibit) = 0xB02) = false)
    by (vm_compute; reflexivity).
  rewrite Hnot. cbn [andb negb]. reflexivity.
Qed.

Lemma csrrwi_mcountinhibit_post_pc h cs' tlb ic :
  hart_pc (csrrwi_mcountinhibit_post h cs' tlb ic) =
  bv_add_Z (hart_pc h) 4.
Proof.
  unfold csrrwi_mcountinhibit_post, retire_csr_to.
  cbn [set_csr set_pc set_icache set_tlb]. reflexivity.
Qed.

Lemma csrrwi_mcountinhibit_post_xregs h cs' tlb ic :
  hart_xregs (csrrwi_mcountinhibit_post h cs' tlb ic) = hart_xregs h.
Proof.
  unfold csrrwi_mcountinhibit_post, retire_csr_to.
  cbn [set_csr set_pc set_icache set_tlb]. reflexivity.
Qed.

Lemma csrrwi_mcountinhibit_post_priv h cs' tlb ic :
  hart_priv (csrrwi_mcountinhibit_post h cs' tlb ic) = hart_priv h.
Proof.
  unfold csrrwi_mcountinhibit_post, retire_csr_to.
  cbn [set_csr set_pc set_icache set_tlb]. reflexivity.
Qed.

Lemma csrrwi_mcountinhibit_post_sbuf h cs' tlb ic :
  hart_sbuf (csrrwi_mcountinhibit_post h cs' tlb ic) = hart_sbuf h.
Proof.
  unfold csrrwi_mcountinhibit_post, retire_csr_to.
  cbn [set_csr set_pc set_icache set_tlb]. reflexivity.
Qed.

Lemma write_xreg_x0_eq (h : HartState) v : write_xreg h rvc_x0 v = h.
Proof.
  unfold write_xreg, rvc_x0. vm_compute. reflexivity.
Qed.

Lemma add_vec_int_4 (x : word64) : @add_vec_int 64 x 4 = bv_add_Z x 4.
Proof.
  change (bv_add x (Z_to_bv 64 4) = bv_add_Z x 4).
  apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity.
Qed.

Lemma sail_zero_extend_uimm (uimm : reg_id) :
  @Sail.zero_extend' 5 64 uimm = zext64 uimm.
Proof. reflexivity. Qed.

Lemma encode_csr_imm_low_two csr uimm rd op :
  bv_extract 0 2 (encode_csr_imm csr uimm rd op) = Z_to_bv 2 3.
Proof.
  unfold encode_csr_imm, encode_csr_raw.
  rewrite (extract_concat_low 12%N 20%N) by lia.
  rewrite (extract_concat_low 5%N 15%N) by lia.
  rewrite (extract_concat_low 3%N 12%N) by lia.
  rewrite (extract_concat_low 5%N 7%N) by lia.
  apply bv_eq. vm_compute. reflexivity.
Qed.

Lemma encode_csr_inhibit_word :
  encode_csr_imm csrrwi_mcountinhibit_csr (Z_to_bv 5 4) rvc_x0 ST.CSRRW =
  Z_to_bv 32 0x32025073.
Proof. vm_compute. reflexivity. Qed.

Local Lemma aligned4_bit0 (pc : word64) :
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_bit pc 0 = false.
Proof.
  intro Hrem.
  assert (Hmod : bv_unsigned pc mod 4 = 0).
  { rewrite Z.rem_mod_nonneg in Hrem by (pose proof (bv_unsigned_in_range 64 pc); lia).
    exact Hrem. }
  unfold bv_bit. cbn [Z.of_N].
  rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 2 0) by lia.
  change (2 ^ 2) with 4. rewrite Hmod. reflexivity.
Qed.

Lemma write_mcountinhibit_state_lookup_other r s v :
  ST.register_beq r sail_mcountinhibit_reg = false ->
  ST.register_lookup r (write_mcountinhibit_state s v) = ST.register_lookup r s.
Proof. apply register_lookup_set_other. Qed.

Lemma nextpc_lookup_other r s v :
  ST.register_beq r sail_nextpc_reg = false ->
  ST.register_lookup r (put_sail_nextpc s v) = ST.register_lookup r s.
Proof.
  intro H. unfold put_sail_nextpc. apply register_lookup_set_other. exact H.
Qed.

Lemma set_sbuf_nil_of_empty h :
  hart_sbuf h = [] -> set_sbuf h [] = h.
Proof.
  intro H. destruct h. cbn in *. subst. reflexivity.
Qed.

(* Initial relation package for the selected CSR instruction. *)
Record R_csrrwi_mcountinhibit_initial (h : HartState) (s : ST.regstate) : Prop := {
  csrw_pc : R_pc h s;
  csrw_xregs : R_xregs h s;
  csrw_counters : R_counters (hart_csr h) s;
  csrw_inhibit : R_counter_inhibit (hart_csr h) s;
  csrw_cy_filter :
    Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
      (ST.register_lookup sail_priv_reg s) = ('b"0");
  csrw_ir_filter :
    Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s)
      (ST.register_lookup sail_priv_reg s) = ('b"0");
  csrw_priv : ST.register_lookup sail_priv_reg s = ST.Machine;
  csrw_active : ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt;
  csrw_no_trigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None;
  csrw_no_landing_pad : ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0")
}.

Local Lemma quiescent_irq_xread s r :
  sail_xread (quiescent_irq_state s) r = sail_xread s r.
Proof.
  unfold sail_xread. destruct (sail_xreg r) as [x|] eqn:Hx; [|reflexivity].
  apply sail_xreg_ordinal_range in Hx.
  unfold quiescent_irq_state.
  rewrite SailIrqUpdate.update_mip_state_lookup_other; [reflexivity |].
  cbn [SailIrqUpdate.r_mip ST.register_beq]. apply Z.eqb_neq.
  lazymatch goal with
  | |- ?ord <> ?dst =>
    let n := eval vm_compute in dst in change (ord <> n); lia
  end.
Qed.

Lemma R_csrrwi_mcountinhibit_initial_quiescent h s :
  R_csrrwi_mcountinhibit_initial h s ->
  R_csrrwi_mcountinhibit_initial h (quiescent_irq_state s).
Proof.
  intros [Hp Hx Hc Hinh Hcy Hir Hpriv Ha Hn Help].
  unfold quiescent_irq_state.
  constructor.
  - unfold R_pc, sail_pc in *.
    assert (Hneq : ST.register_beq sail_pc_reg SailIrqUpdate.r_mip = false)
      by (vm_compute; reflexivity).
    rewrite (SailIrqUpdate.update_mip_state_lookup_other sail_pc_reg s Hneq). exact Hp.
  - intro r. rewrite quiescent_irq_xread. apply Hx.
  - unfold R_counters in *. destruct Hc as [Hcyc Hinst]. split.
    + assert (Hneq : ST.register_beq sail_mcycle_reg SailIrqUpdate.r_mip = false)
        by (vm_compute; reflexivity).
      rewrite (SailIrqUpdate.update_mip_state_lookup_other sail_mcycle_reg s Hneq). exact Hcyc.
    + assert (Hneq : ST.register_beq sail_minstret_reg SailIrqUpdate.r_mip = false)
        by (vm_compute; reflexivity).
      rewrite (SailIrqUpdate.update_mip_state_lookup_other sail_minstret_reg s Hneq). exact Hinst.
  - unfold R_counter_inhibit in *.
    assert (Hneq : ST.register_beq sail_mcountinhibit_reg SailIrqUpdate.r_mip = false)
      by (vm_compute; reflexivity).
    rewrite (SailIrqUpdate.update_mip_state_lookup_other sail_mcountinhibit_reg s Hneq).
    exact Hinh.
  - assert (Hneq : ST.register_beq (ST.R_bitvector_64 ST.mcyclecfg)
      SailIrqUpdate.r_mip = false) by (vm_compute; reflexivity).
    rewrite (SailIrqUpdate.update_mip_state_lookup_other
      (ST.R_bitvector_64 ST.mcyclecfg) s Hneq).
    assert (Hneqp : ST.register_beq sail_priv_reg SailIrqUpdate.r_mip = false)
      by (vm_compute; reflexivity).
    rewrite (SailIrqUpdate.update_mip_state_lookup_other sail_priv_reg s Hneqp).
    exact Hcy.
  - assert (Hneq : ST.register_beq (ST.R_bitvector_64 ST.minstretcfg)
      SailIrqUpdate.r_mip = false) by (vm_compute; reflexivity).
    rewrite (SailIrqUpdate.update_mip_state_lookup_other
      (ST.R_bitvector_64 ST.minstretcfg) s Hneq).
    assert (Hneqp : ST.register_beq sail_priv_reg SailIrqUpdate.r_mip = false)
      by (vm_compute; reflexivity).
    rewrite (SailIrqUpdate.update_mip_state_lookup_other sail_priv_reg s Hneqp).
    exact Hir.
  - assert (Hneq : ST.register_beq sail_priv_reg SailIrqUpdate.r_mip = false)
      by (vm_compute; reflexivity).
    rewrite (SailIrqUpdate.update_mip_state_lookup_other sail_priv_reg s Hneq). exact Hpriv.
  - assert (Hneq : ST.register_beq SailPostlude.sail_hart_state_reg
      SailIrqUpdate.r_mip = false) by (vm_compute; reflexivity).
    rewrite (SailIrqUpdate.update_mip_state_lookup_other
      SailPostlude.sail_hart_state_reg s Hneq). exact Ha.
  - assert (Hneq : ST.register_beq SailPostlude.sail_written_trigger_index_reg
      SailIrqUpdate.r_mip = false) by (vm_compute; reflexivity).
    rewrite (SailIrqUpdate.update_mip_state_lookup_other
      SailPostlude.sail_written_trigger_index_reg s Hneq). exact Hn.
  - assert (Hneq : ST.register_beq (ST.R_bitvector_1 ST.elp)
      SailIrqUpdate.r_mip = false) by (vm_compute; reflexivity).
    rewrite (SailIrqUpdate.update_mip_state_lookup_other
      (ST.R_bitvector_1 ST.elp) s Hneq). exact Help.
Qed.

Lemma R_csrrwi_mcountinhibit_initial_sample h s :
  R_csrrwi_mcountinhibit_initial h s ->
  R_csrrwi_mcountinhibit_initial h (sample_retirement_state s).
Proof.
  intros [Hp Hx Hc Hinh Hcy Hir Hpriv Ha Hn Help].
  constructor.
  - unfold R_pc, sail_pc.
    assert (Hneq : ST.register_beq sail_pc_reg sail_minstret_increment_reg = false)
      by (vm_compute; reflexivity).
    rewrite (sample_retirement_lookup_other sail_pc_reg s Hneq). exact Hp.
  - intro r. rewrite sample_retirement_preserves_xread. apply Hx.
  - unfold R_counters in *. destruct Hc as [Hcyc Hinst].
    split.
    + assert (Hneq : ST.register_beq sail_mcycle_reg sail_minstret_increment_reg = false)
        by (vm_compute; reflexivity).
      rewrite (sample_retirement_lookup_other sail_mcycle_reg s Hneq). exact Hcyc.
    + assert (Hneq : ST.register_beq sail_minstret_reg sail_minstret_increment_reg = false)
        by (vm_compute; reflexivity).
      rewrite (sample_retirement_lookup_other sail_minstret_reg s Hneq). exact Hinst.
  - unfold R_counter_inhibit in *.
    assert (Hneq : ST.register_beq sail_mcountinhibit_reg sail_minstret_increment_reg = false)
      by (vm_compute; reflexivity).
    rewrite (sample_retirement_lookup_other sail_mcountinhibit_reg s Hneq). exact Hinh.
  - assert (Hneq : ST.register_beq (ST.R_bitvector_64 ST.mcyclecfg)
      sail_minstret_increment_reg = false) by (vm_compute; reflexivity).
    rewrite (sample_retirement_lookup_other (ST.R_bitvector_64 ST.mcyclecfg) s Hneq).
    assert (Hneqp : ST.register_beq sail_priv_reg sail_minstret_increment_reg = false)
      by (vm_compute; reflexivity).
    rewrite (sample_retirement_lookup_other sail_priv_reg s Hneqp). exact Hcy.
  - assert (Hneq : ST.register_beq (ST.R_bitvector_64 ST.minstretcfg)
      sail_minstret_increment_reg = false) by (vm_compute; reflexivity).
    rewrite (sample_retirement_lookup_other (ST.R_bitvector_64 ST.minstretcfg) s Hneq).
    assert (Hneqp : ST.register_beq sail_priv_reg sail_minstret_increment_reg = false)
      by (vm_compute; reflexivity).
    rewrite (sample_retirement_lookup_other sail_priv_reg s Hneqp). exact Hir.
  - assert (Hneq : ST.register_beq sail_priv_reg sail_minstret_increment_reg = false)
      by (vm_compute; reflexivity).
    rewrite (sample_retirement_lookup_other sail_priv_reg s Hneq). exact Hpriv.
  - assert (Hneq : ST.register_beq SailPostlude.sail_hart_state_reg
      sail_minstret_increment_reg = false) by (vm_compute; reflexivity).
    rewrite (sample_retirement_lookup_other SailPostlude.sail_hart_state_reg s Hneq). exact Ha.
  - assert (Hneq : ST.register_beq SailPostlude.sail_written_trigger_index_reg
      sail_minstret_increment_reg = false) by (vm_compute; reflexivity).
    rewrite (sample_retirement_lookup_other SailPostlude.sail_written_trigger_index_reg s Hneq).
    exact Hn.
  - assert (Hneq : ST.register_beq (ST.R_bitvector_1 ST.elp)
      sail_minstret_increment_reg = false) by (vm_compute; reflexivity).
    rewrite (sample_retirement_lookup_other (ST.R_bitvector_1 ST.elp) s Hneq). exact Help.
Qed.

Lemma R_csrrwi_mcountinhibit_initial_nextpc h s v :
  R_csrrwi_mcountinhibit_initial h s ->
  R_csrrwi_mcountinhibit_initial h (put_sail_nextpc s v).
Proof.
  intros [Hp Hx Hc Hinh Hcy Hir Hpriv Ha Hn Help].
  constructor.
  - unfold R_pc, sail_pc in *.
    assert (Hneq : ST.register_beq sail_pc_reg sail_nextpc_reg = false)
      by (vm_compute; reflexivity).
    rewrite (nextpc_lookup_other sail_pc_reg s v Hneq). exact Hp.
  - intro r. rewrite nextpc_write_preserves_xread. apply Hx.
  - unfold R_counters in *. destruct Hc as [Hcyc Hinst].
    split.
    + assert (Hneq : ST.register_beq sail_mcycle_reg sail_nextpc_reg = false)
        by (vm_compute; reflexivity).
      rewrite (nextpc_lookup_other sail_mcycle_reg s v Hneq). exact Hcyc.
    + assert (Hneq : ST.register_beq sail_minstret_reg sail_nextpc_reg = false)
        by (vm_compute; reflexivity).
      rewrite (nextpc_lookup_other sail_minstret_reg s v Hneq). exact Hinst.
  - unfold R_counter_inhibit in *.
    assert (Hneq : ST.register_beq sail_mcountinhibit_reg sail_nextpc_reg = false)
      by (vm_compute; reflexivity).
    rewrite (nextpc_lookup_other sail_mcountinhibit_reg s v Hneq). exact Hinh.
  - assert (Hneq : ST.register_beq (ST.R_bitvector_64 ST.mcyclecfg)
      sail_nextpc_reg = false) by (vm_compute; reflexivity).
    rewrite (nextpc_lookup_other (ST.R_bitvector_64 ST.mcyclecfg) s v Hneq).
    assert (Hneqp : ST.register_beq sail_priv_reg sail_nextpc_reg = false)
      by (vm_compute; reflexivity).
    rewrite (nextpc_lookup_other sail_priv_reg s v Hneqp). exact Hcy.
  - assert (Hneq : ST.register_beq (ST.R_bitvector_64 ST.minstretcfg)
      sail_nextpc_reg = false) by (vm_compute; reflexivity).
    rewrite (nextpc_lookup_other (ST.R_bitvector_64 ST.minstretcfg) s v Hneq).
    assert (Hneqp : ST.register_beq sail_priv_reg sail_nextpc_reg = false)
      by (vm_compute; reflexivity).
    rewrite (nextpc_lookup_other sail_priv_reg s v Hneqp). exact Hir.
  - assert (Hneq : ST.register_beq sail_priv_reg sail_nextpc_reg = false)
      by (vm_compute; reflexivity).
    rewrite (nextpc_lookup_other sail_priv_reg s v Hneq). exact Hpriv.
  - assert (Hneq : ST.register_beq SailPostlude.sail_hart_state_reg sail_nextpc_reg = false)
      by (vm_compute; reflexivity).
    rewrite (nextpc_lookup_other SailPostlude.sail_hart_state_reg s v Hneq). exact Ha.
  - assert (Hneq : ST.register_beq SailPostlude.sail_written_trigger_index_reg
      sail_nextpc_reg = false) by (vm_compute; reflexivity).
    rewrite (nextpc_lookup_other SailPostlude.sail_written_trigger_index_reg s v Hneq).
    exact Hn.
  - assert (Hneq : ST.register_beq (ST.R_bitvector_1 ST.elp) sail_nextpc_reg = false)
      by (vm_compute; reflexivity).
    rewrite (nextpc_lookup_other (ST.R_bitvector_1 ST.elp) s v Hneq). exact Help.
Qed.

Local Lemma bare_fetch_profile_setup_csr s pc r :
  sail_bare_fetch_profile s pc r ->
  sail_bare_fetch_profile (sample_retirement_state (quiescent_irq_state s)) pc r.
Proof.
  intros [Hpriv Hclint Hsig Hhtif Hmatch Hexec Hpmp].
  constructor;
    unfold quiescent_irq_state;
    rewrite ?sample_retirement_lookup_other, ?SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity;
    assumption.
Qed.

(* Matching-fetch macro theorem for [csrrwi x0, mcountinhibit, uimm].  The
   Sail decode, physical fetch, and quiescent interrupt runs are supplied;
   the CSR body, VM write, retirement state, counters, and non-clock frames
   are discharged.  The two sampled states [s0] and [s_pre] are explicit so
   this file does not depend on the in-progress decoder/CSR composition. *)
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

Theorem csrrwi_x0_mcountinhibit_macro_from_matching_fetch
    `{FloatOps} cfg irqs mtime h s s_irq base size ram step_no exit_wait
    word uimm txns tlb ic reentrant t_update t_irq t_reenter t_fetch
    (cs' : CsrState) (s0 s_pre : ST.regstate) :
  R_csrrwi_mcountinhibit_initial h s_irq ->
  hart_priv h = PrivM ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns
    (FetchOk 4 word (Some (I_CSRImm CsrRW rvc_x0 uimm
      csrrwi_mcountinhibit_csr)) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  Sail.ext_decode word =
    ST.returnM (ST.CSRImm (csrrwi_mcountinhibit_csr, uimm,
      ST.Regidx rvc_x0, ST.CSRRW)) ->
  csr_write (hart_csr h) PrivM csrrwi_mcountinhibit_csr (zext64 uimm) = Some cs' ->
  s0 = sample_retirement_state s_irq ->
  s_pre = put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 4) ->
  R_csrrwi_mcountinhibit_initial h s_pre ->
  ST.register_lookup sail_minstret_increment_reg s_pre =
    retire_gate s_pre (ST.register_lookup sail_priv_reg s_pre) ->
  ST.register_lookup sail_mtime_reg s_pre = ST.register_lookup sail_mtime_reg s ->
  ST.register_lookup sail_mtime_reg s_irq =
    ST.register_lookup sail_mtime_reg s ->
  sail_run (registers_and_ram_reads base size) (Sail.update_mip tt)
    (s, ram) tt (s_irq, ram) t_update ->
  let p := ST.register_lookup sail_priv_reg s0 in
  sail_run (registers_and_ram_reads base size) (Sail.dispatchInterrupt p)
    (s0, ram) None (s0, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint p)
    (s0, ram) reentrant (s0, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s0, ram) (ST.F_Base word) (s0, ram) t_fetch ->
  exists h' s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s_irq) 1.
Proof.
  intros Hinit Hvm_priv Hempty Hwait Hint Hfetch Hb Hdecode Hwrite Hs0 Hs_pre
    Hinit_pre Hlatch_pre Hmtime_pre Hmtime_irq Hupdate p Hdispatch Hreenter Hfetch_sail.
  subst s0.
  destruct Hinit as [Hpc Hx Hc Hinh Hcy Hir Hpriv Hactive Hnone Help].
  destruct Hinit_pre as [Hpc_pre Hx_pre Hc_pre Hinh_pre Hcy_pre Hir_pre Hpriv_pre
    Hactive_pre Hnone_pre Help_pre].
  assert (Hwrite_sail : csr_write (hart_csr h) PrivM csrrwi_mcountinhibit_csr
      (@Sail.zero_extend' 5 64 uimm) = Some cs').
  { rewrite sail_zero_extend_uimm. exact Hwrite. }
  set (s_body := write_mcountinhibit_state s_pre
    (@Sail.zero_extend' 5 64 uimm)).
  destruct (doCSR_csrrw_x0_mcountinhibit_exact reject_effects s_pre
    (hart_csr h) cs' (@Sail.zero_extend' 5 64 uimm)
    Hpriv_pre Hc_pre Hinh_pre Hwrite_sail)
    as (texec0 & Hbody & Hc_body & Hinh_body & Hlatch_body & Hpc_body).
  fold s_body in Hbody, Hc_body, Hinh_body, Hlatch_body, Hpc_body.
  assert (Hx_body : R_xregs h s_body).
  { intro r. unfold s_body. rewrite (write_mcountinhibit_state_preserves_xread s_pre
      (@Sail.zero_extend' 5 64 uimm) r). apply Hx_pre. }
  assert (Hacc : Sail.csr_access_type ST.CSRRW
      (Instances.generic_eq (ST.Regidx rvc_x0) Sail.zreg)
      (eq_vec (@to_sail_word 5 uimm) (Sail.zeros' 5)) = ST.CSRWrite).
  { apply csr_access_type_csrrw_x0. }
  rewrite <- Hacc in Hbody.
  destruct (execute_csr_imm_from_doCSR reject_effects s_pre
    csrrwi_mcountinhibit_csr (@to_sail_word 5 uimm) rvc_x0 ST.CSRRW
    s_body texec0 Hbody) as [texec Hexec].
  assert (Hvm0 : hart_step cfg irqs mtime h (HBus txns)
    (retire_csr_to (hart_csr h) csrrwi_mcountinhibit_csr true
      (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) cs') rvc_x0
        (Z_to_bv 64 0))
      (bv_add_Z (hart_pc h) 4))).
  { eapply hart_csr_imm_step with (op := CsrRW) (rd := rvc_x0)
      (uimm := uimm) (csr := csrrwi_mcountinhibit_csr)
      (do_read := false) (do_write := true)
      (old_v := Z_to_bv 64 0).
    - exact Hwait.
    - exact Hint.
    - exact Hfetch.
    - reflexivity.
    - vm_compute; reflexivity.
    - reflexivity.
    - cbn. rewrite Hvm_priv. exact Hwrite. }
  set (h' := csrrwi_mcountinhibit_post h cs' tlb ic).
  assert (Hvm : hart_step cfg irqs mtime h (HBus txns) h').
  { unfold h', csrrwi_mcountinhibit_post.
    rewrite (write_xreg_x0_eq
      (set_csr (set_icache (set_tlb h tlb) ic) cs')
      (Z_to_bv 64 0)) in Hvm0.
    exact Hvm0. }
  assert (Hsbuf' : hart_sbuf h' = []).
  { unfold h'. rewrite csrrwi_mcountinhibit_post_sbuf. exact Hempty. }
  assert (Hseq0 : hart_seq_macro_step cfg irqs mtime (ram_bus_step base size)
      h ram (hart_event_txns (HBus txns) ++ map drain_txn (hart_sbuf h'))
      (set_sbuf h' []) ram).
  { refine (SeqMacro (H := H) cfg irqs mtime (ram_bus_step base size) translate_addr
      h ram (HBus txns) h' ram ram _ _ _ _).
    - exact Hempty.
    - eapply BoundaryBus. exact Hvm.
    - exact Hb.
    - cbn [map]. rewrite Hsbuf'. constructor. }
  assert (Hseq : hart_seq_macro_step cfg irqs mtime (ram_bus_step base size)
      h ram txns h' ram).
  { rewrite Hsbuf' in Hseq0.
    cbn [hart_event_txns map] in Hseq0.
    rewrite app_nil_r in Hseq0.
    rewrite (set_sbuf_nil_of_empty h' Hsbuf') in Hseq0.
    exact Hseq0. }
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg s_body =
      ST.HART_ACTIVE tt).
  { unfold s_body. rewrite (write_mcountinhibit_state_lookup_other
      SailPostlude.sail_hart_state_reg s_pre (@Sail.zero_extend' 5 64 uimm)) by reflexivity.
    exact Hactive_pre. }
  assert (Hnone_body : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body =
      None).
  { unfold s_body. rewrite (write_mcountinhibit_state_lookup_other
      SailPostlude.sail_written_trigger_index_reg s_pre (@Sail.zero_extend' 5 64 uimm)) by reflexivity.
    exact Hnone_pre. }
  assert (Hpriv_body : ST.register_lookup sail_priv_reg s_body = ST.Machine).
  { unfold s_body. rewrite (write_mcountinhibit_state_preserves_priv s_pre (@Sail.zero_extend' 5 64 uimm)).
    exact Hpriv_pre. }
  assert (Hcy_body : Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_body)
      (ST.register_lookup sail_priv_reg s_body) = ('b"0")).
  { unfold s_body. rewrite (write_mcountinhibit_state_preserves_priv s_pre (@Sail.zero_extend' 5 64 uimm)).
    rewrite (write_mcountinhibit_state_lookup_other
      (ST.R_bitvector_64 ST.mcyclecfg) s_pre (@Sail.zero_extend' 5 64 uimm)) by reflexivity.
    exact Hcy_pre. }
  assert (Hir_body : Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_body)
      (ST.register_lookup sail_priv_reg s_body) = ('b"0")).
  { unfold s_body. rewrite (write_mcountinhibit_state_preserves_priv s_pre (@Sail.zero_extend' 5 64 uimm)).
    rewrite (write_mcountinhibit_state_lookup_other
      (ST.R_bitvector_64 ST.minstretcfg) s_pre (@Sail.zero_extend' 5 64 uimm)) by reflexivity.
    exact Hir_pre. }
  assert (Hnext : sail_nextpc s_body = hart_pc h').
  { unfold s_body. rewrite (write_mcountinhibit_state_preserves_nextpc s_pre (@Sail.zero_extend' 5 64 uimm)).
    assert (Hpc0 : hart_pc h = sail_pc (sample_retirement_state s_irq)).
    { transitivity (sail_pc s_pre); [exact Hpc_pre |].
      rewrite Hs_pre. apply sail_pc_put_nextpc. }
    rewrite Hs_pre, sail_nextpc_put_nextpc, add_vec_int_4, <- Hpc0.
    unfold h'. rewrite csrrwi_mcountinhibit_post_pc. reflexivity. }
  assert (Hx_body' : R_xregs h' s_body).
  { intro r. unfold read_xreg, h'.
    rewrite csrrwi_mcountinhibit_post_xregs. exact (Hx_body r). }
  assert (Hcy_gate : clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
      csrrwi_mcountinhibit_inc_cy cs').
  { apply clock_gate_agrees; [exact Hinh_body | exact Hcy_body]. }
  assert (Hir_latch : ST.register_lookup sail_minstret_increment_reg s_body =
      csrrwi_mcountinhibit_inc_ir h).
  { rewrite Hlatch_body, Hlatch_pre. unfold csrrwi_mcountinhibit_inc_ir.
    apply retire_gate_agrees; [exact Hinh_pre | exact Hir_pre]. }
  assert (Hcsr : hart_csr h' = bump_counters_with (csrrwi_mcountinhibit_inc_cy cs')
      (csrrwi_mcountinhibit_inc_ir h) cs').
  { unfold h'. apply csrrwi_mcountinhibit_post_csr. }
  assert (Hmtime_body : ST.register_lookup sail_mtime_reg s_body =
      ST.register_lookup sail_mtime_reg s).
  { unfold s_body. rewrite (write_mcountinhibit_state_lookup_other sail_mtime_reg s_pre
      (@Sail.zero_extend' 5 64 uimm)) by reflexivity.
    exact Hmtime_pre. }
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hexec)
    as Hexec_ram.
  rewrite Hs_pre in Hexec_ram.
  destruct (sail_csr_macro_from_execution base size ram step_no exit_wait s s_irq
    word (ST.CSRImm (csrrwi_mcountinhibit_csr, uimm, ST.Regidx rvc_x0, ST.CSRRW))
    reentrant t_update t_irq t_reenter t_fetch s_body texec
    (csrrwi_mcountinhibit_inc_cy cs') (csrrwi_mcountinhibit_inc_ir h) h' cs'
    Hactive Help Hdecode Hupdate Hdispatch Hreenter Hfetch_sail Hexec_ram
    Hactive_body Hnone_body Hnext Hx_body' Hc_body Hcy_gate Hir_latch Hcsr Hmtime_body)
    as (s' & tr & Hsm & HP & HX & HC & HT).
  rewrite <- Hmtime_irq in HT.
  exists h', s', tr. split; [exact Hseq |]. split; [exact Hsm |].
  split; [exact (registered_ram_reads_run_sound base size _ _ _ _ _ _ Hsm) |].
  split; [exact HP | split; [exact HX | split; [exact HC | exact HT]]].
Qed.

(* Bare quiescent wrapper: from a related initial state, build the VM fetch,
   Sail fetch, update_mip, interrupt selection/reentrance runs, and the
   sampled-state relations, then apply the matching-fetch macro theorem. *)
Theorem csrrwi_x0_mcountinhibit_bare_quiescent_macro
    `{FloatOps} cfg irqs mtime h s base size ram step_no exit_wait
    (uimm : reg_id) (r : ST.PMA_Region) :
  R_csrrwi_mcountinhibit_initial h s ->
  hart_priv h = PrivM ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_csr_imm csrrwi_mcountinhibit_csr uimm rvc_x0 ST.CSRRW in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  sail_bare_fetch_profile s pc r ->
  exists h' s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hvm_priv Hirq Hempty Hwait Hint pc hi word Hword Hrem
    Hbare Hp0 Hp1 Hr4 Hr2 Hrhi Hprof.
  assert (Hwrite : exists cs', csr_write (hart_csr h) PrivM
      csrrwi_mcountinhibit_csr (zext64 uimm) = Some cs').
  { eexists. reflexivity. }
  destruct Hwrite as [cs' Hwrite].
  destruct Hirq as [Hmip Hmie Hmsip Hsigq Htm Hstce].
  assert (Hinit_irq : R_csrrwi_mcountinhibit_initial h
      (quiescent_irq_state s)).
  { apply R_csrrwi_mcountinhibit_initial_quiescent. exact Hinit. }
  destruct (SailIrqUpdate.update_mip_no_irq reject_effects s
    Hmip Hmsip Hsigq Htm Hstce) as [tu Hu].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hu)
    as Hu'.
  set (s_irq := quiescent_irq_state s).
  set (s0 := sample_retirement_state s_irq).
  set (s_pre := put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 4)).
  assert (Hinit0 : R_csrrwi_mcountinhibit_initial h s0).
  { unfold s0. apply R_csrrwi_mcountinhibit_initial_sample. exact Hinit_irq. }
  assert (Hinit_pre : R_csrrwi_mcountinhibit_initial h s_pre).
  { unfold s_pre. apply R_csrrwi_mcountinhibit_initial_nextpc. exact Hinit0. }
  destruct Hinit as [Hpc0 Hx0 Hc0 Hinh0 Hcy0 Hir0 Hpriv0 Hactive0 Hnone0 Help0].
  assert (Hpc : sail_pc s0 = pc).
  { unfold s0, s_irq, quiescent_irq_state, sail_pc, pc.
    rewrite sample_retirement_lookup_other by (vm_compute; reflexivity).
    rewrite SailIrqUpdate.update_mip_state_lookup_other by (vm_compute; reflexivity).
    symmetry. unfold R_pc in Hpc0. exact Hpc0. }
  assert (Hmt0 : ST.register_lookup sail_mtime_reg s0 =
      ST.register_lookup sail_mtime_reg s_irq).
  { unfold s0.
    assert (Hneq : ST.register_beq sail_mtime_reg sail_minstret_increment_reg = false)
      by (vm_compute; reflexivity).
    apply (sample_retirement_lookup_other sail_mtime_reg s_irq Hneq). }
  assert (Hmt_pre : ST.register_lookup sail_mtime_reg s_pre =
      ST.register_lookup sail_mtime_reg s0).
  { unfold s_pre.
    assert (Hneq : ST.register_beq sail_mtime_reg sail_nextpc_reg = false)
      by (vm_compute; reflexivity).
    apply (nextpc_lookup_other sail_mtime_reg s0
      (@add_vec_int 64 (sail_pc s0) 4) Hneq). }
  assert (Hmt_irq : ST.register_lookup sail_mtime_reg s_irq =
      ST.register_lookup sail_mtime_reg s).
  { unfold s_irq, quiescent_irq_state.
    apply SailIrqUpdate.update_mip_state_preserves_mtime. }
  assert (Hmtime_pre : ST.register_lookup sail_mtime_reg s_pre =
      ST.register_lookup sail_mtime_reg s).
  { rewrite Hmt_pre, Hmt0, Hmt_irq. reflexivity. }
  assert (Hlatch0 : ST.register_lookup sail_minstret_increment_reg s0 =
      retire_gate s_irq (ST.register_lookup sail_priv_reg s_irq)).
  { unfold s0. apply sample_retirement_latch. }
  assert (Hrg0 : retire_gate s0 (ST.register_lookup sail_priv_reg s0) =
      retire_gate s_irq (ST.register_lookup sail_priv_reg s_irq)).
  { unfold s0, retire_gate.
    rewrite !sample_retirement_lookup_other by (vm_compute; reflexivity).
    reflexivity. }
  assert (Hrg_pre : retire_gate s_pre (ST.register_lookup sail_priv_reg s_pre) =
      retire_gate s0 (ST.register_lookup sail_priv_reg s0)).
  { unfold s_pre, retire_gate.
    rewrite !nextpc_lookup_other by (vm_compute; reflexivity).
    reflexivity. }
  assert (Hlatch_pre : ST.register_lookup sail_minstret_increment_reg s_pre =
      retire_gate s_pre (ST.register_lookup sail_priv_reg s_pre)).
  { assert (Hl : ST.register_lookup sail_minstret_increment_reg s_pre =
        ST.register_lookup sail_minstret_increment_reg s0).
    { unfold s_pre.
      assert (Hneq : ST.register_beq sail_minstret_increment_reg sail_nextpc_reg = false)
        by (vm_compute; reflexivity).
      apply (nextpc_lookup_other sail_minstret_increment_reg s0
        (@add_vec_int 64 (sail_pc s0) 4) Hneq). }
    rewrite Hl, Hlatch0. symmetry. rewrite Hrg_pre, Hrg0. reflexivity. }
  assert (Hmie0 : ST.register_lookup SailIrqUpdate.r_mie s0 =
      SailIrqUpdate.sail_zero64).
  { unfold s0, s_irq, quiescent_irq_state.
    rewrite sample_retirement_lookup_other,
      SailIrqUpdate.update_mip_state_lookup_other by (vm_compute; reflexivity).
    exact Hmie. }
  set (p := ST.register_lookup sail_priv_reg s0).
  destruct (SailIrqUpdate.dispatchInterrupt_quiescent_machine_runs
    base size s0 ram p Hmie0) as [ti Hi].
  destruct (SailIrqUpdate.prevent_reentrance_breakpoint_runs_ram
    base size s0 ram p) as [te He].
  assert (Hlow : bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3).
  { unfold pc, word in Hword. unfold pc. rewrite Hword.
    apply encode_csr_imm_low_two. }
  assert (Hnc : is_compressed (ram_half ram pc) = false).
  { apply ram_word32_not_compressed. exact Hlow. }
  assert (Halign : bv_bit pc 0 = false).
  { apply (aligned4_bit0 pc Hrem). }
  destruct (fetch32_bare_ram cfg h ram base size Halign Hnc Hbare
    Hp0 Hp1 Hr2 Hrhi) as (ic & Hf & Hb).
  assert (Hdecode_vm : decode32 (ram_word32 ram pc) =
      Some (I_CSRImm CsrRW rvc_x0 uimm csrrwi_mcountinhibit_csr)).
  { unfold pc, word in Hword. unfold pc. rewrite Hword.
    change (decode32 (encode_csr_imm csrrwi_mcountinhibit_csr uimm rvc_x0
      ST.CSRRW) = Some (I_CSRImm CsrRW rvc_x0 uimm csrrwi_mcountinhibit_csr)).
    apply vm_decode_csr_imm. }
  unfold pc in Hf, Hdecode_vm.
  rewrite Hdecode_vm in Hf.
  assert (Hdecode_sail : Sail.ext_decode (ram_word32 ram pc) =
      ST.returnM (ST.CSRImm (csrrwi_mcountinhibit_csr, uimm,
        ST.Regidx rvc_x0, ST.CSRRW))).
  { unfold pc, word in Hword. unfold pc. rewrite Hword.
    exact (sail_decode_csrwi_mcountinhibit_imm uimm). }
  destruct (bare_fetch_profile_setup_csr s pc r Hprof)
    as [Hprivp Hclint Hsigp Hhtif Hmatch Hexecp Hpmp].
  assert (Hfetch_sail : exists tf, sail_run (registers_and_ram_reads base size)
      (Sail.fetch tt) (s0, ram) (ST.F_Base (ram_word32 ram pc)) (s0, ram) tf).
  { pose proof (sail_fetch_base_bare_machine base size s0 ram r) as Hfb.
    rewrite Hpc in Hfb.
    apply Hfb; try assumption. }
  destruct Hfetch_sail as [tf Hfetch_sail].
  destruct (csrrwi_x0_mcountinhibit_macro_from_matching_fetch cfg irqs mtime h s s_irq
    base size ram step_no exit_wait (ram_word32 ram pc) uimm
    (fetch32_txns ram pc) (hart_tlb h) ic false tu ti te tf cs' s0 s_pre
    Hinit_irq Hvm_priv Hempty Hwait Hint Hf Hb Hdecode_sail Hwrite
    eq_refl eq_refl Hinit_pre Hlatch_pre Hmtime_pre Hmt_irq Hu' Hi He Hfetch_sail)
    as (h' & s' & tr & Hseq & Hsm & Hreads & HP & HX & HC & HT).
  rewrite Hmt_irq in HT.
  exists h', s', tr.
  split; [exact Hseq |]. split; [exact Hsm |].
  split; [exact Hreads |].
  split; [exact HP | split; [exact HX | split; [exact HC | exact HT]]].
Qed.

(* The familiar immediate-4 encoding as a corollary of the symbolic macro. *)
Corollary csrrwi_x0_mcountinhibit_bare_quiescent_4
    `{FloatOps} cfg irqs mtime h s base size ram step_no exit_wait
    (r : ST.PMA_Region) :
  R_csrrwi_mcountinhibit_initial h s ->
  hart_priv h = PrivM ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  ram_word32 ram pc = Z_to_bv 32 0x32025073 ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  sail_bare_fetch_profile s pc r ->
  exists h' s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hvm_priv Hirq Hempty Hwait Hint pc hi Hword Hrem Hbare
    Hp0 Hp1 Hr4 Hr2 Hrhi Hprof.
  eapply (csrrwi_x0_mcountinhibit_bare_quiescent_macro cfg irqs mtime h s
    base size ram step_no exit_wait (Z_to_bv 5 4) r
    Hinit Hvm_priv Hirq Hempty Hwait Hint).
  - rewrite encode_csr_inhibit_word. exact Hword.
  - exact Hrem.
  - exact Hbare.
  - exact Hp0.
  - exact Hp1.
  - exact Hr4.
  - exact Hr2.
  - exact Hrhi.
  - exact Hprof.
Qed.
