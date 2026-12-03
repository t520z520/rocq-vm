From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart Decode FloatOps IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailWordOps Bitfield FetchWordAgreement BareFetch SailFetchControl
  SailFetchPhysical SailBareTranslate SailCheckedRamRead PCBridge ClockBridge
  RamReadAdapter JumpAlignment DecodedBaseALU RvcDecode RvcFetch
  XRegBridge SailPostlude SailMacro TryStepSuccess SeqMacro StoreBuffer
  SailIrqUpdate HalfwordJumpComposition.

Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Local copies of the active-step tacticals from ActiveOpImm.v.       *)
(* ------------------------------------------------------------------ *)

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

(* ------------------------------------------------------------------ *)
(* The concrete C.NOP shape.                                           *)
(* ------------------------------------------------------------------ *)

Definition c_nop_half : word16 := Z_to_bv 16 1.
Definition c_nop_imm : bv 6 := Z_to_bv 6 0.

Lemma rvc_fields_c_nop : rvc_ci_fields c_nop_half c_nop_imm rvc_x0.
Proof.
  unfold c_nop_half, c_nop_imm.
  constructor; vm_compute; reflexivity.
Qed.

Definition active_c_nop_body_state (s : ST.regstate) : ST.regstate :=
  put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 2).

Definition active_c_nop_instruction_info (s : ST.regstate) (reentrant : bool)
    : ST.instr_info :=
  {| ST.instr_info_fetch_privilege := ST.register_lookup sail_priv_reg s;
     ST.instr_info_fetch_trigger_reentrance := reentrant;
     ST.instr_info_fetched_instruction := ST.C_NOP c_nop_imm;
     ST.instr_info_executed_instruction := Some (ST.C_NOP c_nop_imm);
     ST.instr_info_instbits := @Sail.zero_extend' 16 32 c_nop_half;
     ST.instr_info_compressed := true |}.

Definition c_nop_vm_instr : Instr :=
  I_OpImm AluADD rvc_x0 rvc_x0 (Z_to_bv 64 0).

Definition retire_c_nop (h : HartState) (tlb : TlbState) (ic : ICacheState) : HartState :=
  retire_to
    (write_xreg (set_icache (set_tlb h tlb) ic) rvc_x0
      (eval_alu64 AluADD (read_xreg h rvc_x0) (Z_to_bv 64 0)))
    (bv_add_Z (hart_pc h) 2).

Lemma hart_c_nop_step `{FloatOps} cfg irqs mtime h tlb ic txns :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns
    (FetchOk 2 (BitOps.zext32 c_nop_half) (Some c_nop_vm_instr) tlb ic) ->
  hart_step cfg irqs mtime h (HBus txns) (retire_c_nop h tlb ic).
Proof.
  intros Hw Hint Hf.
  eapply Step_IntALU; [exact Hw | exact Hint | exact Hf |].
  left. exists AluADD, rvc_x0, (Z_to_bv 64 0). split; [reflexivity |].
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Actual F_RVC C.NOP path through run_hart_active.                    *)
(* ------------------------------------------------------------------ *)

Theorem sail_run_hart_active_c_nop base size h s ram step_no reentrant
    t_irq t_reenter t_fetch :
  R_xregs h s ->
  sail_misa_c_enabled s ->
  sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, ram) None (s, ram) t_irq ->
  sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, ram) reentrant (s, ram) t_reenter ->
  sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_RVC c_nop_half) (s, ram) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.run_hart_active step_no)
    (s, ram)
    (ST.Step_Execute (ST.Retire_Success tt, active_c_nop_instruction_info s reentrant))
    (active_c_nop_body_state s, ram) tr.
Proof.
  intros Hx Hc Hirq Hreenter Hfetch Help.
  destruct (sail_decode_c_nop_runs reject_effects s c_nop_half c_nop_imm
    Hc rvc_fields_c_nop) as [td Hd].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hd)
    as Hdec.
  destruct (sail_zca_check_runs reject_effects s Hc) as [tz Hz].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hz)
    as Hzca.
  set (s_pc := active_c_nop_body_state s).
  assert (Hlanding : exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.is_landing_pad_expected tt) (s, ram) false (s, ram) tr).
  { eexists. unfold Sail.is_landing_pad_expected.
    econstructor; [reflexivity |]. cbn beta. rewrite Help. constructor. }
  destruct Hlanding as [tlp Hlp].
  assert (Hexec : exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.execute (ST.C_NOP c_nop_imm)) (s_pc, ram)
    (Sail.RETIRE_SUCCESS) (s_pc, ram) tr).
  { destruct (sail_execute_c_nop_body reject_effects s_pc c_nop_imm) as [te He].
    exists te. exact (register_run_embeds_into_ram_reads base size ram
      _ _ _ _ _ _ He). }
  destruct Hexec as [te He].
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
  active_step He.
  constructor.
Qed.

(* ------------------------------------------------------------------ *)
(* Local helpers copied from ActiveOpImm/HalfwordBranchComposition.    *)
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

Local Lemma active_c_nop_body_lookup q s :
  ST.register_beq q sail_nextpc_reg = false ->
  ST.register_lookup q (active_c_nop_body_state s) = ST.register_lookup q s.
Proof.
  intros Hpc. unfold active_c_nop_body_state, put_sail_nextpc.
  now apply register_lookup_set_other.
Qed.

(* ------------------------------------------------------------------ *)
(* Paired macro: the actual F_RVC C.NOP active step, try_step + tick,  *)
(* and the handwritten Hart macro with a length-2 retirement.          *)
(* ------------------------------------------------------------------ *)

Theorem c_nop_macro_from_matching_fetch `{FloatOps} cfg irqs mtime h s s_irq
    base size ram step_no exit_wait txns tlb ic reentrant
    t_update t_irq t_reenter t_fetch :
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
    (FetchOk 2 (BitOps.zext32 c_nop_half) (Some c_nop_vm_instr) tlb ic) ->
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
    (s0, ram) (ST.F_RVC c_nop_half) (s0, ram) t_fetch ->
  let h' := retire_c_nop h tlb ic in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s_irq) 1.
Proof.
  intros Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help Hcm Hempty Hw Hint Hf Hb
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
  destruct (sail_run_hart_active_c_nop base size h s0 ram step_no reentrant
    t_irq t_reenter t_fetch Hx0 Hcm0 Hdispatch Hreenter Hfetch Help0) as [ta Hbody].
  set (s_body := active_c_nop_body_state s0) in *.
  assert (Hbuf : hart_sbuf h' = []).
  { unfold h', retire_c_nop, retire_to, write_xreg, set_csr, set_pc, set_tlb, set_icache.
    cbn. exact Hempty. }
  assert (Hmacro : hart_seq_macro_step cfg irqs mtime (ram_bus_step base size)
      h ram txns h' ram).
  { pose proof (hart_c_nop_step cfg irqs mtime h tlb ic txns Hw Hint Hf) as Hstep.
    replace h' with (set_sbuf h' []) at 1.
    2: { destruct h'; cbn in Hbuf; now subst. }
    replace txns with (hart_event_txns (HBus txns) ++ map drain_txn (hart_sbuf h'))
      by now rewrite Hbuf, app_nil_r.
    eapply SeqMacro with (b1 := ram); eauto using BoundaryBus.
    rewrite Hbuf. constructor. }
  assert (Hbody_pc : sail_nextpc s_body = hart_pc h').
  { unfold s_body, active_c_nop_body_state, h', retire_c_nop, retire_to, write_xreg,
      set_csr, set_pc, set_tlb, set_icache.
    cbn. rewrite sail_nextpc_put_nextpc.
    unfold R_pc in Hpc0. rewrite Hpc0.
    change (bv_add (sail_pc s0) (Z_to_bv 64 2) = bv_add_Z (sail_pc s0) 2).
    apply bv_eq. rewrite bv_add_unsigned, bv_add_Z_unsigned. reflexivity. }
  assert (Hbody_x : R_xregs h' s_body).
  { intro r. unfold s_body, active_c_nop_body_state, h', retire_c_nop, retire_to,
      write_xreg, set_csr, set_pc, set_tlb, set_icache, read_xreg. cbn.
    rewrite nextpc_write_preserves_xread. apply Hx0. }
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg s_body =
      ST.HART_ACTIVE tt).
  { unfold s_body, s0. now rewrite active_c_nop_body_lookup,
      sample_retirement_lookup_other by solve_active_frame. }
  assert (Hnone_body : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body =
      None).
  { unfold s_body, s0. now rewrite active_c_nop_body_lookup,
      sample_retirement_lookup_other by solve_active_frame. }
  assert (Hc_body : R_counters (hart_csr h) s_body).
  { unfold R_counters, s_body, s0. destruct Hc as [Hcyc Hinst].
    split; rewrite active_c_nop_body_lookup, sample_retirement_lookup_other
      by solve_active_frame; assumption. }
  assert (Hcy_body : clock_gate s_body (ST.register_lookup sail_priv_reg s_body) =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 0)).
  { unfold s_body, s0, clock_gate.
    rewrite !active_c_nop_body_lookup, !sample_retirement_lookup_other
      by solve_active_frame.
    exact (clock_gate_agrees (hart_csr h) s_irq (ST.register_lookup sail_priv_reg s_irq)
      Hinh Hcy). }
  assert (Hir_body : ST.register_lookup sail_minstret_increment_reg s_body =
    negb (bv_bit (csr_mcountinhibit (hart_csr h)) 2)).
  { unfold s_body, s0. rewrite active_c_nop_body_lookup by solve_active_frame.
    rewrite sample_retirement_latch. now apply retire_gate_agrees. }
  assert (Hcsr : hart_csr h' = bump_counters true (hart_csr h)).
  { unfold h', retire_c_nop, retire_to, write_xreg. cbn. reflexivity. }
  destruct (sail_macro_retired_boundary_from_active
    (with_plain_ram_reads base size reject_effects) step_no exit_wait
    s ram s_irq s_body (active_c_nop_instruction_info s0 reentrant) t_update ta
    (hart_csr h) _ _ h'
    (strict_run_under_registers base size _ _ _ _ _ _ Hupdate) Hactive
    (strict_run_under_registers base size _ _ _ _ _ _ Hbody)
    Hactive_body Hnone_body Hbody_pc Hbody_x Hc_body Hcy_body Hir_body Hcsr)
    as (s' & tr & Hsail & HP & HX & HC & HT).
  unfold s_body, s0 in HT.
  rewrite active_c_nop_body_lookup, sample_retirement_lookup_other in HT by
    solve_active_frame.
  exists s', tr. split; [exact Hmacro |]. split; [exact Hsail |].
  split; [|exact (conj HP (conj HX (conj HC HT)))].
  exact (registered_ram_reads_run_sound base size _ _ _ _ _ _ Hsail).
Qed.

(* The same paired macro with the actual F_RVC fetch derived from symbolic
   RAM rather than taken as a premise.  The profile is the Bare machine
   profile already used by RvcFetch.sail_fetch_rvc_bare_machine. *)
Corollary c_nop_macro_from_bare_fetch `{FloatOps} cfg irqs mtime h s s_irq s0
    base size ram step_no exit_wait txns tlb ic reentrant
    t_update t_irq t_reenter r :
  s0 = sample_retirement_state s_irq ->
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
    (FetchOk 2 (BitOps.zext32 c_nop_half) (Some c_nop_vm_instr) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  sail_run (registers_and_ram_reads base size) (Sail.update_mip tt)
    (s, ram) tt (s_irq, ram) t_update ->
  let p := ST.register_lookup sail_priv_reg s0 in
  sail_run (registers_and_ram_reads base size) (Sail.dispatchInterrupt p)
    (s0, ram) None (s0, ram) t_irq ->
  sail_run (registers_and_ram_reads base size) (Sail.prevent_reentrance ST.TA_Breakpoint p)
    (s0, ram) reentrant (s0, ram) t_reenter ->
  @subrange_vec_dec 32 (ram_word32 ram (sail_pc s0)) 15 0 = c_nop_half ->
  bv_extract 0 2 (@subrange_vec_dec 32 (ram_word32 ram (sail_pc s0)) 15 0) <>
    Z_to_bv 2 3 ->
  ST.register_lookup sail_priv_reg s0 = ST.Machine ->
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
  let h' := retire_c_nop h tlb ic in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s_irq) 1.
Proof.
  intros Hs0 Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help Hcm Hempty Hw Hint Hf Hb
    Hupdate p Hdispatch Hreenter Hword Hlow Hpriv Hrange Hrem Hclint Hsig Hhtif
    Hmatch Hexec Hpmp h'.
  subst s0.
  assert (Hcm0 : sail_misa_c_enabled (sample_retirement_state s_irq)).
  { apply sail_misa_c_enabled_sample. exact Hcm. }
  destruct (sail_fetch_rvc_bare_machine base size (sample_retirement_state s_irq) ram r
    Hpriv Hrange Hrem Hclint Hsig Hhtif Hmatch Hexec Hpmp Hlow Hcm0) as [tf Hfetch].
  rewrite Hword in Hfetch.
  apply (c_nop_macro_from_matching_fetch cfg irqs mtime h s s_irq
    base size ram step_no exit_wait txns tlb ic reentrant t_update t_irq t_reenter tf
    Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help Hcm Hempty Hw Hint Hf Hb Hupdate
    Hdispatch Hreenter Hfetch).
Qed.

