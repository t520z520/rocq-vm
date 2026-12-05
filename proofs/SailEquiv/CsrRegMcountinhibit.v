From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions list.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode PMP Sv39.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailWordOps Bitfield XRegBridge PCBridge
  RamReadAdapter ClockBridge CounterCsrWrite StoreBuffer SeqMacro SailMacro
  TryStepSuccess BareFetch SailEarlyReturn CsrBodyMcountinhibit CsrExecCore
  ActiveOpImm FetchWordAgreement CsrComposition CsrDecodeMcountinhibit
  CsrMacroMcountinhibit.
From RocqVMProofs.SailEquiv Require SailPostlude SailIrqUpdate.

Import ListNotations.
Open Scope Z_scope.

Local Instance csr_reg_regidx_eq_dec : EqDecision ST.regidx := ST.Decidable_eq_regidx.
Local Instance csr_reg_access_eq_dec : EqDecision ST.CSRAccessType :=
  ST.Decidable_eq_CSRAccessType.
Local Instance csr_reg_instruction_eq_dec : EqDecision ST.instruction :=
  ST.Decidable_eq_instruction.

(* ------------------------------------------------------------------ *)
(* Symbolic register-form decoder for [csrrw x0, mcountinhibit, rs1]   *)
(* ------------------------------------------------------------------ *)

(* The register source field is 5 bits.  As in CsrDecodeMcountinhibit.v we
   check the 32 possible encodings rather than peeling the large generated
   decoder prefix symbolically. *)

Definition csrrw_word (rs1 : bv 5) : word32 :=
  encode_csr_reg (Z_to_bv 12 0x320) rs1 rvc_x0 ST.CSRRW.

Definition csrrw_ins (rs1 : bv 5) : ST.instruction :=
  ST.CSRReg (Z_to_bv 12 0x320, ST.Regidx rs1, ST.Regidx rvc_x0, ST.CSRRW).

Definition csrrw_ok (rs1 : bv 5) : bool :=
  match Sail.ext_decode (csrrw_word rs1) with
  | ST.Interface.Ret ins => bool_decide (ins = csrrw_ins rs1)
  | _ => false
  end.

Lemma csrrw_ok_sound rs1 :
  csrrw_ok rs1 = true ->
  Sail.ext_decode (csrrw_word rs1) = ST.returnM (csrrw_ins rs1).
Proof.
  unfold csrrw_ok.
  destruct (Sail.ext_decode (csrrw_word rs1)) as [ins|T oc k] eqn:H.
  - intro Hok. apply bool_decide_eq_true in Hok. subst ins. reflexivity.
  - discriminate.
Qed.

Definition csrrw_P (z : Z) : Prop := csrrw_ok (Z_to_bv 5 z) = true.

Lemma csrrw_chunk_0 : Forall csrrw_P (seqZ 0 8).
Proof.
  change (Forall csrrw_P
    [0%Z; 1%Z; 2%Z; 3%Z; 4%Z; 5%Z; 6%Z; 7%Z]).
  repeat constructor; vm_compute; reflexivity.
Qed.

Lemma csrrw_chunk_8 : Forall csrrw_P (seqZ 8 8).
Proof.
  change (Forall csrrw_P
    [8%Z; 9%Z; 10%Z; 11%Z; 12%Z; 13%Z; 14%Z; 15%Z]).
  repeat constructor; vm_compute; reflexivity.
Qed.

Lemma csrrw_chunk_16 : Forall csrrw_P (seqZ 16 8).
Proof.
  change (Forall csrrw_P
    [16%Z; 17%Z; 18%Z; 19%Z; 20%Z; 21%Z; 22%Z; 23%Z]).
  repeat constructor; vm_compute; reflexivity.
Qed.

Lemma csrrw_chunk_24 : Forall csrrw_P (seqZ 24 8).
Proof.
  change (Forall csrrw_P
    [24%Z; 25%Z; 26%Z; 27%Z; 28%Z; 29%Z; 30%Z; 31%Z]).
  repeat constructor; vm_compute; reflexivity.
Qed.

Lemma csrrw_ok_all (rs1 : bv 5) : csrrw_ok rs1 = true.
Proof.
  pose proof (bv_unsigned_in_range 5 rs1) as Hb.
  change (0 <= bv_unsigned rs1 < 32) in Hb.
  rewrite <- (Z_to_bv_bv_unsigned 5 rs1).
  destruct (Z.lt_ge_cases (bv_unsigned rs1) 8) as [H8|H8].
  - exact (proj1 (Forall_seqZ csrrw_P 0 8) csrrw_chunk_0
             (bv_unsigned rs1) ltac:(lia)).
  - destruct (Z.lt_ge_cases (bv_unsigned rs1) 16) as [H16|H16].
    + exact (proj1 (Forall_seqZ csrrw_P 8 8) csrrw_chunk_8
               (bv_unsigned rs1) ltac:(lia)).
    + destruct (Z.lt_ge_cases (bv_unsigned rs1) 24) as [H24|H24].
      * exact (proj1 (Forall_seqZ csrrw_P 16 8) csrrw_chunk_16
                 (bv_unsigned rs1) ltac:(lia)).
      * exact (proj1 (Forall_seqZ csrrw_P 24 8) csrrw_chunk_24
                 (bv_unsigned rs1) ltac:(lia)).
Qed.

Theorem sail_decode_csrrw_mcountinhibit (rs1 : bv 5) :
  Sail.ext_decode (csrrw_word rs1) = ST.returnM (csrrw_ins rs1).
Proof. apply csrrw_ok_sound, csrrw_ok_all. Qed.

Corollary sail_decode_csrrw_mcountinhibit_reg (rs1 : bv 5) :
  Sail.ext_decode (encode_csr_reg (Z_to_bv 12 0x320) rs1 rvc_x0 ST.CSRRW) =
  ST.returnM (ST.CSRReg
    (Z_to_bv 12 0x320, ST.Regidx rs1, ST.Regidx rvc_x0, ST.CSRRW)).
Proof. apply sail_decode_csrrw_mcountinhibit. Qed.

(* ------------------------------------------------------------------ *)
(* Register-form matching-fetch macro                                 *)
(* ------------------------------------------------------------------ *)

Definition csrrw_mcountinhibit_csr : csr_addr :=
  counter_csr_address WriteMcountinhibit.

Definition csrrw_mcountinhibit_inc_cy (cs' : CsrState) : bool :=
  negb (bv_bit (csr_mcountinhibit cs') 0).

Definition csrrw_mcountinhibit_inc_ir (h : HartState) : bool :=
  negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2).

Definition csrrw_mcountinhibit_post
    (h : HartState) (cs' : CsrState) (tlb : TlbState) (ic : ICacheState) : HartState :=
  retire_csr_to (hart_csr h) csrrw_mcountinhibit_csr true
    (set_csr (set_icache (set_tlb h tlb) ic) cs')
    (bv_add_Z (hart_pc h) 4).

Lemma csrrw_mcountinhibit_post_csr h cs' tlb ic :
  hart_csr (csrrw_mcountinhibit_post h cs' tlb ic) =
  bump_counters_with (csrrw_mcountinhibit_inc_cy cs')
    (csrrw_mcountinhibit_inc_ir h) cs'.
Proof.
  unfold csrrw_mcountinhibit_post, csrrw_mcountinhibit_csr,
    csrrw_mcountinhibit_inc_cy, csrrw_mcountinhibit_inc_ir.
  unfold retire_csr_to.
  cbn [set_csr set_pc set_icache set_tlb].
  assert (Hnot : bool_decide
      (bv_unsigned (counter_csr_address WriteMcountinhibit) = 0xB02) = false)
    by (vm_compute; reflexivity).
  rewrite Hnot. cbn [andb negb]. reflexivity.
Qed.

Lemma csrrw_mcountinhibit_post_pc h cs' tlb ic :
  hart_pc (csrrw_mcountinhibit_post h cs' tlb ic) =
  bv_add_Z (hart_pc h) 4.
Proof.
  unfold csrrw_mcountinhibit_post, retire_csr_to.
  cbn [set_csr set_pc set_icache set_tlb]. reflexivity.
Qed.

Lemma csrrw_mcountinhibit_post_xregs h cs' tlb ic :
  hart_xregs (csrrw_mcountinhibit_post h cs' tlb ic) = hart_xregs h.
Proof.
  unfold csrrw_mcountinhibit_post, retire_csr_to.
  cbn [set_csr set_pc set_icache set_tlb]. reflexivity.
Qed.

Lemma csrrw_mcountinhibit_post_priv h cs' tlb ic :
  hart_priv (csrrw_mcountinhibit_post h cs' tlb ic) = hart_priv h.
Proof.
  unfold csrrw_mcountinhibit_post, retire_csr_to.
  cbn [set_csr set_pc set_icache set_tlb]. reflexivity.
Qed.

Lemma csrrw_mcountinhibit_post_sbuf h cs' tlb ic :
  hart_sbuf (csrrw_mcountinhibit_post h cs' tlb ic) = hart_sbuf h.
Proof.
  unfold csrrw_mcountinhibit_post, retire_csr_to.
  cbn [set_csr set_pc set_icache set_tlb]. reflexivity.
Qed.

Lemma encode_csr_reg_low_two csr rs1 rd op :
  bv_extract 0 2 (encode_csr_reg csr rs1 rd op) = Z_to_bv 2 3.
Proof.
  unfold encode_csr_reg, encode_csr_raw.
  rewrite (extract_concat_low 12%N 20%N) by lia.
  rewrite (extract_concat_low 5%N 15%N) by lia.
  rewrite (extract_concat_low 3%N 12%N) by lia.
  rewrite (extract_concat_low 5%N 7%N) by lia.
  apply bv_eq. vm_compute. reflexivity.
Qed.

(* The corresponding helpers in CsrMacroMcountinhibit.v are local there. *)
Local Lemma csrrw_aligned4_bit0 (pc : word64) :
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

Local Lemma csrrw_bare_fetch_profile_setup_csr s pc r :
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

Local Lemma csrrw_registered_ram_reads_run_sound base size A (m : ST.M A) st v st' tr :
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

(* The initial-state package is the same relation bundle as the immediate
   proof; only the instruction shape and the source value differ. *)
Notation R_csrrw_mcountinhibit_initial := R_csrrwi_mcountinhibit_initial.

Theorem csrrw_x0_mcountinhibit_macro_from_matching_fetch
    `{FloatOps} cfg irqs mtime h s s_irq base size ram step_no exit_wait
    word rs1 txns tlb ic reentrant t_update t_irq t_reenter t_fetch
    (cs' : CsrState) (s0 s_pre : ST.regstate) :
  R_csrrw_mcountinhibit_initial h s_irq ->
  hart_priv h = PrivM ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns
    (FetchOk 4 word (Some (I_CSRReg CsrRW rvc_x0 rs1
      csrrw_mcountinhibit_csr)) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  Sail.ext_decode word =
    ST.returnM (ST.CSRReg (csrrw_mcountinhibit_csr, ST.Regidx rs1,
      ST.Regidx rvc_x0, ST.CSRRW)) ->
  csr_write (hart_csr h) PrivM csrrw_mcountinhibit_csr
    (read_xreg h rs1) = Some cs' ->
  s0 = sample_retirement_state s_irq ->
  s_pre = put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 4) ->
  R_csrrw_mcountinhibit_initial h s_pre ->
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
  set (s_body := write_mcountinhibit_state s_pre (sail_xread s_pre rs1)).
  assert (Hwrite_sail : csr_write (hart_csr h) PrivM csrrw_mcountinhibit_csr
      (sail_xread s_pre rs1) = Some cs').
  { rewrite <- (Hx_pre rs1). exact Hwrite. }
  destruct (doCSR_csrrw_x0_mcountinhibit_exact reject_effects s_pre
    (hart_csr h) cs' (sail_xread s_pre rs1)
    Hpriv_pre Hc_pre Hinh_pre Hwrite_sail)
    as (tbody & Hbody & Hc_body & Hinh_body & Hlatch_body & Hpc_body).
  fold s_body in Hbody, Hc_body, Hinh_body, Hlatch_body, Hpc_body.
  assert (Hx_body : R_xregs h s_body).
  { intro r. unfold s_body.
    rewrite (write_mcountinhibit_state_preserves_xread s_pre
      (sail_xread s_pre rs1) r). apply Hx_pre. }
  assert (Hacc : Sail.csr_access_type ST.CSRRW
      (Instances.generic_eq (ST.Regidx rvc_x0) Sail.zreg)
      (Instances.generic_eq (ST.Regidx rs1) Sail.zreg) = ST.CSRWrite)
    by apply csr_access_type_csrrw_x0.
  rewrite <- Hacc in Hbody.
  destruct (execute_csr_reg_from_doCSR reject_effects s_pre
    csrrw_mcountinhibit_csr rs1 rvc_x0 ST.CSRRW s_body tbody Hbody)
    as [texec Hexec].
  assert (Hvm0 : hart_step cfg irqs mtime h (HBus txns)
    (retire_csr_to (hart_csr h) csrrw_mcountinhibit_csr true
      (write_xreg (set_csr (set_icache (set_tlb h tlb) ic) cs') rvc_x0
        (Z_to_bv 64 0))
      (bv_add_Z (hart_pc h) 4))).
  { eapply hart_csr_reg_step with (op := CsrRW) (rd := rvc_x0)
      (rs1 := rs1) (csr := csrrw_mcountinhibit_csr)
      (do_read := false) (do_write := true)
      (old_v := Z_to_bv 64 0) (src_v := read_xreg h rs1).
    - exact Hwait.
    - exact Hint.
    - exact Hfetch.
    - reflexivity.
    - reflexivity.
    - vm_compute; reflexivity.
    - reflexivity.
    - cbn. rewrite Hvm_priv. exact Hwrite. }
  set (h' := csrrw_mcountinhibit_post h cs' tlb ic).
  assert (Hvm : hart_step cfg irqs mtime h (HBus txns) h').
  { unfold h', csrrw_mcountinhibit_post.
    rewrite (write_xreg_x0_eq
      (set_csr (set_icache (set_tlb h tlb) ic) cs')
      (Z_to_bv 64 0)) in Hvm0.
    exact Hvm0. }
  assert (Hsbuf' : hart_sbuf h' = []).
  { unfold h'. rewrite csrrw_mcountinhibit_post_sbuf. exact Hempty. }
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
      SailPostlude.sail_hart_state_reg s_pre (sail_xread s_pre rs1)) by reflexivity.
    exact Hactive_pre. }
  assert (Hnone_body : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body =
      None).
  { unfold s_body. rewrite (write_mcountinhibit_state_lookup_other
      SailPostlude.sail_written_trigger_index_reg s_pre (sail_xread s_pre rs1)) by reflexivity.
    exact Hnone_pre. }
  assert (Hpriv_body : ST.register_lookup sail_priv_reg s_body = ST.Machine).
  { unfold s_body. rewrite (write_mcountinhibit_state_preserves_priv s_pre (sail_xread s_pre rs1)).
    exact Hpriv_pre. }
  assert (Hcy_body : Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_body)
      (ST.register_lookup sail_priv_reg s_body) = ('b"0")).
  { unfold s_body. rewrite (write_mcountinhibit_state_preserves_priv s_pre (sail_xread s_pre rs1)).
    rewrite (write_mcountinhibit_state_lookup_other
      (ST.R_bitvector_64 ST.mcyclecfg) s_pre (sail_xread s_pre rs1)) by reflexivity.
    exact Hcy_pre. }
  assert (Hir_body : Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_body)
      (ST.register_lookup sail_priv_reg s_body) = ('b"0")).
  { unfold s_body. rewrite (write_mcountinhibit_state_preserves_priv s_pre (sail_xread s_pre rs1)).
    rewrite (write_mcountinhibit_state_lookup_other
      (ST.R_bitvector_64 ST.minstretcfg) s_pre (sail_xread s_pre rs1)) by reflexivity.
    exact Hir_pre. }
  assert (Hnext : sail_nextpc s_body = hart_pc h').
  { unfold s_body. rewrite (write_mcountinhibit_state_preserves_nextpc s_pre (sail_xread s_pre rs1)).
    assert (Hpc0 : hart_pc h = sail_pc (sample_retirement_state s_irq)).
    { transitivity (sail_pc s_pre); [exact Hpc_pre |].
      rewrite Hs_pre. apply sail_pc_put_nextpc. }
    rewrite Hs_pre, sail_nextpc_put_nextpc, add_vec_int_4, <- Hpc0.
    unfold h'. rewrite csrrw_mcountinhibit_post_pc. reflexivity. }
  assert (Hx_body' : R_xregs h' s_body).
  { intro r. unfold read_xreg, h'.
    rewrite csrrw_mcountinhibit_post_xregs. exact (Hx_body r). }
  assert (Hcy_gate : clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
      csrrw_mcountinhibit_inc_cy cs').
  { apply clock_gate_agrees; [exact Hinh_body | exact Hcy_body]. }
  assert (Hir_latch : ST.register_lookup sail_minstret_increment_reg s_body =
      csrrw_mcountinhibit_inc_ir h).
  { rewrite Hlatch_body, Hlatch_pre. unfold csrrw_mcountinhibit_inc_ir.
    apply retire_gate_agrees; [exact Hinh_pre | exact Hir_pre]. }
  assert (Hcsr : hart_csr h' = bump_counters_with (csrrw_mcountinhibit_inc_cy cs')
      (csrrw_mcountinhibit_inc_ir h) cs').
  { unfold h'. apply csrrw_mcountinhibit_post_csr. }
  assert (Hmtime_body : ST.register_lookup sail_mtime_reg s_body =
      ST.register_lookup sail_mtime_reg s).
  { unfold s_body. rewrite (write_mcountinhibit_state_lookup_other sail_mtime_reg s_pre
      (sail_xread s_pre rs1)) by reflexivity.
    exact Hmtime_pre. }
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hexec)
    as Hexec_ram.
  rewrite Hs_pre in Hexec_ram.
  destruct (sail_csr_reg_macro_from_active cfg irqs mtime h s s_irq
    base size ram step_no exit_wait word csrrw_mcountinhibit_csr rs1 rvc_x0 ST.CSRRW
    txns tlb ic reentrant t_update t_irq t_reenter t_fetch s_body texec
    (csrrw_mcountinhibit_inc_cy cs') (csrrw_mcountinhibit_inc_ir h) h' cs'
    Hpc Hx Hactive Hnone Help Hempty Hwait Hint Hfetch Hb Hdecode Hupdate
    Hdispatch Hreenter Hfetch_sail Hexec_ram Hactive_body Hnone_body Hnext
    Hx_body' Hc_body Hcy_gate Hir_latch Hcsr Hmtime_body)
    as (s' & tr & Hsm & HP & HX & HC & HT).
  rewrite <- Hmtime_irq in HT.
  exists h', s', tr. split; [exact Hseq |]. split; [exact Hsm |].
  split; [exact (csrrw_registered_ram_reads_run_sound base size _ _ _ _ _ _ Hsm) |].
  split; [exact HP | split; [exact HX | split; [exact HC | exact HT]]].
Qed.

(* ------------------------------------------------------------------ *)
(* Bare quiescent register-form wrapper                               *)
(* ------------------------------------------------------------------ *)

Theorem csrrw_x0_mcountinhibit_bare_quiescent_macro
    `{FloatOps} cfg irqs mtime h s base size ram step_no exit_wait
    (rs1 : reg_id) (r : ST.PMA_Region) :
  R_csrrw_mcountinhibit_initial h s ->
  hart_priv h = PrivM ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_csr_reg csrrw_mcountinhibit_csr rs1 rvc_x0 ST.CSRRW in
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
      csrrw_mcountinhibit_csr (read_xreg h rs1) = Some cs').
  { eexists. reflexivity. }
  destruct Hwrite as [cs' Hwrite].
  destruct Hirq as [Hmip Hmie Hmsip Hsigq Htm Hstce].
  assert (Hinit_irq : R_csrrw_mcountinhibit_initial h
      (quiescent_irq_state s)).
  { apply R_csrrwi_mcountinhibit_initial_quiescent. exact Hinit. }
  destruct (SailIrqUpdate.update_mip_no_irq reject_effects s
    Hmip Hmsip Hsigq Htm Hstce) as [tu Hu].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hu)
    as Hu'.
  set (s_irq := quiescent_irq_state s).
  set (s0 := sample_retirement_state s_irq).
  set (s_pre := put_sail_nextpc s0 (@add_vec_int 64 (sail_pc s0) 4)).
  assert (Hinit0 : R_csrrw_mcountinhibit_initial h s0).
  { unfold s0. apply R_csrrwi_mcountinhibit_initial_sample. exact Hinit_irq. }
  assert (Hinit_pre : R_csrrw_mcountinhibit_initial h s_pre).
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
    apply encode_csr_reg_low_two. }
  assert (Hnc : is_compressed (ram_half ram pc) = false).
  { apply ram_word32_not_compressed. exact Hlow. }
  assert (Halign : bv_bit pc 0 = false).
  { apply (csrrw_aligned4_bit0 pc Hrem). }
  destruct (fetch32_bare_ram cfg h ram base size Halign Hnc Hbare
    Hp0 Hp1 Hr2 Hrhi) as (ic & Hf & Hb).
  assert (Hdecode_vm : decode32 (ram_word32 ram pc) =
      Some (I_CSRReg CsrRW rvc_x0 rs1 csrrw_mcountinhibit_csr)).
  { unfold pc, word in Hword. unfold pc. rewrite Hword.
    change (decode32 (encode_csr_reg csrrw_mcountinhibit_csr rs1 rvc_x0
      ST.CSRRW) = Some (I_CSRReg CsrRW rvc_x0 rs1 csrrw_mcountinhibit_csr)).
    apply vm_decode_csr_reg. }
  unfold pc in Hf, Hdecode_vm.
  rewrite Hdecode_vm in Hf.
  assert (Hdecode_sail : Sail.ext_decode (ram_word32 ram pc) =
      ST.returnM (ST.CSRReg (csrrw_mcountinhibit_csr, ST.Regidx rs1,
        ST.Regidx rvc_x0, ST.CSRRW))).
  { unfold pc, word in Hword. unfold pc. rewrite Hword.
    exact (sail_decode_csrrw_mcountinhibit_reg rs1). }
  destruct (csrrw_bare_fetch_profile_setup_csr s pc r Hprof)
    as [Hprivp Hclint Hsigp Hhtif Hmatch Hexecp Hpmp].
  assert (Hfetch_sail : exists tf, sail_run (registers_and_ram_reads base size)
      (Sail.fetch tt) (s0, ram) (ST.F_Base (ram_word32 ram pc)) (s0, ram) tf).
  { pose proof (sail_fetch_base_bare_machine base size s0 ram r) as Hfb.
    rewrite Hpc in Hfb.
    apply Hfb; try assumption. }
  destruct Hfetch_sail as [tf Hfetch_sail].
  destruct (csrrw_x0_mcountinhibit_macro_from_matching_fetch cfg irqs mtime h s s_irq
    base size ram step_no exit_wait (ram_word32 ram pc) rs1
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
