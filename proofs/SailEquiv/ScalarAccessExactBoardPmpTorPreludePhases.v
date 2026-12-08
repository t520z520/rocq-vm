(** * Aligned exact-board rounds for the three TOR setup instructions *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge TryStepSuccess MacroSchedule
  CsrComposition CsrEquiv_DecodeMscratch BareFetch SailIrqUpdate IrqEquivTimerProfile
  XRegBridge PrivEquiv_MretSret ScalarAccessEpcWrite
  ScalarAccessPmpcfgCsrWrite ScalarAccessPmpcfgRegisterWrite ScalarAccessPmpcfgCsrRelation
  ScalarAccessPmpaddrIndexedCsr ScalarAccessPmpaddrWriteExact ScalarAccessPmpaddrWriteRelation
  ScalarAccessExactBoardBareFetchSlot16Trace ScalarAccessUpdateMipRegisterFrame
  ScalarAccessExactBoardAlignedPhaseWitnesses ScalarAccessExactBoardPmpCsrCertifiedReplay
  ScalarAccessExactBoardRamFetchRegisterFrame ScalarAccessCsrPreludeExecute
  ScalarAccessExactBoardEpcWriteObservedPhases ScalarAccessBoardExactPmaObservedEpcWrite.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Inductive scalar_tor_prelude_write :=
| TorPreludeAddress
| TorPreludeConfig
| TorPreludeTarget.

Definition scalar_tor_prelude_csr k :=
  match k with
  | TorPreludeAddress => scalar_pmpaddr_indexed_csr 0
  | TorPreludeConfig => scalar_pmpcfg_csr_addr false
  | TorPreludeTarget => scalar_epc_addr false
  end.

Definition scalar_tor_prelude_operand k : reg_id :=
  Z_to_bv 5 (match k with TorPreludeConfig => 12 | _ => 5 end).

Definition scalar_tor_prelude_immediate k :=
  match k with TorPreludeConfig => true | _ => false end.

Definition scalar_tor_prelude_word k :=
  encode_csr_raw (scalar_tor_prelude_csr k) (scalar_tor_prelude_operand k)
    (Z_to_bv 5 0) (scalar_tor_prelude_immediate k) ST.CSRRW.

Definition scalar_tor_prelude_body k s :=
  match k with
  | TorPreludeAddress => scalar_sail_pmpaddr_write_state s 0 (sail_xread s (Z_to_bv 5 5))
  | TorPreludeConfig => scalar_pmpcfg_register_write_state false s (Z_to_bv 64 12)
  | TorPreludeTarget => scalar_epc_set s false (legalize_epc (sail_xread s (Z_to_bv 5 5)))
  end.

Lemma sail_execute_scalar_tor_prelude board mem k s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (k = TorPreludeTarget ->
   epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg s) (scalar_epc_lookup s false)) ->
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.execute (sail_csr_decoded (scalar_tor_prelude_csr k) (scalar_tor_prelude_operand k)
      (Z_to_bv 5 0) (scalar_tor_prelude_immediate k) ST.CSRRW))
    (s, mem) Sail.RETIRE_SUCCESS (scalar_tor_prelude_body k s, mem) trace.
Proof.
  intros Hpriv Halign. destruct k.
  - exact (sail_execute_pmpaddr_csrrw_x0 board mem s 0%nat (Z_to_bv 5 5) ltac:(lia) Hpriv).
  - exact (sail_execute_pmpcfg_csrrwi_x0 board mem s false (Z_to_bv 5 12) Hpriv).
  - exact (sail_execute_mepc_csrrw_x0 board mem s (Z_to_bv 5 5) Hpriv (Halign eq_refl)).
Qed.

Lemma scalar_tor_prelude_body_frame k s r :
  ST.register_beq r scalar_sail_pmpaddr_reg = false ->
  ST.register_beq r scalar_sail_pmpcfg_reg = false ->
  ST.register_beq r (ST.R_bitvector_64 ST.mepc) = false ->
  ST.register_lookup r (scalar_tor_prelude_body k s) = ST.register_lookup r s.
Proof.
  intros Haddr Hcfg Hmepc. destruct k; cbn [scalar_tor_prelude_body].
  - now apply scalar_sail_pmpaddr_write_lookup_other.
  - now apply scalar_pmpcfg_register_write_state_other.
  - unfold scalar_epc_set, scalar_epc_reg. now apply register_lookup_set_other.
Qed.

Theorem scalar_exact_board_tor_prelude_round cs i s rom ram k :
  let board := sail_rva20s64_board_config 0x80000000 in
  let mem := mkSailPhysicalMemory rom ram in
  let effects := sail_scalar_physical_effects board in
  input_tick i = (fun _ => true) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s = None ->
  ST.register_lookup r_mie s = sail_zero64 ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  Z.rem (bv_unsigned (sail_pc s)) 4 = 0 ->
  ram_word32 ram (sail_pc s) = scalar_tor_prelude_word k ->
  scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs PrivM s ram ->
  (k = TorPreludeTarget ->
   epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg s) (scalar_epc_lookup s false)) ->
  scalar_exact_board_csr_round_phases 0x80000000 i s mem (scalar_tor_prelude_csr k)
    (scalar_tor_prelude_operand k) (Z_to_bv 5 0) (scalar_tor_prelude_immediate k) ST.CSRRW /\
  exists s_irq ti trace,
    let sampled := sample_retirement_state s_irq in
    let entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4) in
    let body := scalar_tor_prelude_body k entry in
    sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti /\
    sail_macro_step effects (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem false (tick_clock_state (successful_try_step_state body)) mem trace.
Proof.
  cbn zeta.
  intros Htick HS Hpriv Hactive Htrigger Hmie Help Hpc Hram Hdomain Halign.
  set (board := sail_rva20s64_board_config 0x80000000).
  set (mem := mkSailPhysicalMemory rom ram) in *.
  destruct (scalar_exact_board_quiescent_aligned_base_phases cs PrivM s rom ram
    (scalar_tor_prelude_word k) HS Hpriv Hmie Hpc Hram Hdomain)
    as (s_irq & ti & td & reentrant & tf & Hupdate & Hdispatch & Hreenter & Hfetch).
  set (sampled := sample_retirement_state s_irq).
  set (entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)).
  assert (Hsample_frame : forall r,
    ST.register_beq r r_mip = false -> ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_lookup r sampled = ST.register_lookup r s).
  { intros r Hmip Hretire. exact (sail_scalar_sample_after_update_mip_register_frame
      board s mem s_irq ti r HS Hmip Hretire Hupdate). }
  assert (Hentry_frame : forall r,
    ST.register_beq r r_mip = false -> ST.register_beq r sail_minstret_increment_reg = false ->
    ST.register_beq r sail_nextpc_reg = false ->
    ST.register_lookup r entry = ST.register_lookup r s).
  { intros r Hmip Hretire Hnext. unfold entry, put_sail_nextpc.
    rewrite register_lookup_set_other by assumption. now apply Hsample_frame. }
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { specialize (Hsample_frame SailPostlude.sail_hart_state_reg eq_refl eq_refl).
    unfold sampled in Hsample_frame.
    rewrite sample_retirement_lookup_other in Hsample_frame by reflexivity.
    exact (eq_trans Hsample_frame Hactive). }
  assert (Hpriv_entry : ST.register_lookup sail_priv_reg entry = ST.Machine)
    by (rewrite Hentry_frame by reflexivity; exact Hpriv).
  assert (Halign_entry : k = TorPreludeTarget ->
    epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg entry) (scalar_epc_lookup entry false)).
  { intros Hk. unfold scalar_epc_lookup, scalar_epc_reg.
    rewrite !Hentry_frame by reflexivity. exact (Halign Hk). }
  destruct (sail_execute_scalar_tor_prelude board mem k entry Hpriv_entry Halign_entry)
    as (tex & Hexec).
  set (body := scalar_tor_prelude_body k entry) in *.
  assert (Hbody_active : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt)
    by (unfold body; rewrite scalar_tor_prelude_body_frame, Hentry_frame by reflexivity; exact Hactive).
  assert (Hbody_trigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None)
    by (unfold body; rewrite scalar_tor_prelude_body_frame, Hentry_frame by reflexivity; exact Htrigger).
  assert (Hmachine_domain : scalar_exact_board_ram_fetch_domain 0x80000000 cs s ram).
  { destruct Hdomain as (Hsize & Hrel & Hlegal & _ & _ & Htable & Hhtif & Hpart).
    exact (conj Hsize (conj Hrel (conj Hlegal (conj Htable (conj Hhtif Hpart))))). }
  split.
  - exists cs, s_irq, sampled, mem, body, mem, reentrant, ti, td, [], tf, tex.
    assert (Htick_once : macro_ticks_once i) by (intro waiting; now rewrite Htick).
    exact (conj Htick_once (conj HS (conj Hupdate (conj Hactive_irq (conj Hpriv
      (conj Hdispatch (conj Hreenter (conj Hfetch (conj Hmachine_domain
      (conj Help (conj Hexec (conj Hbody_active Hbody_trigger)))))))))))).
  - destruct (sail_scalar_exact_board_csr_fixed_tick_endpoint cs rom ram i s s_irq
      sampled mem body mem (scalar_tor_prelude_csr k) (scalar_tor_prelude_operand k)
      (Z_to_bv 5 0) (scalar_tor_prelude_immediate k) ST.CSRRW reentrant ti td [] tf tex
      HS Hupdate Hactive_irq Hpriv Hdispatch Hreenter Hfetch Hmachine_domain Help Hexec
      Hbody_active Hbody_trigger) as (trace & Hrun).
    exists s_irq, ti, trace. rewrite Htick. exact (conj Hupdate Hrun).
Qed.

Lemma scalar_tor_prelude_postlude_frame r s :
  ST.register_beq r sail_mtime_reg = false ->
  ST.register_beq r sail_mcycle_reg = false ->
  ST.register_beq r SailPostlude.sail_written_event_index_reg = false ->
  ST.register_beq r sail_minstret_reg = false ->
  ST.register_beq r sail_pc_reg = false ->
  ST.register_lookup r (tick_clock_state (successful_try_step_state s)) =
    ST.register_lookup r s.
Proof.
  intros Htime Hcycle Hevent Hretire Hpc.
  rewrite tick_clock_lookup_other by assumption.
  unfold successful_try_step_state, put_sail_pc.
  rewrite SailPostlude.sail_postlude_dispatch_lookup_other by assumption.
  rewrite retire_counter_lookup_other by assumption.
  now rewrite register_lookup_set_other.
Qed.

Lemma scalar_tor_prelude_endpoint_pc k s :
  let entry := put_sail_nextpc s (@add_vec_int 64 (sail_pc s) 4) in
  sail_pc (tick_clock_state (successful_try_step_state (scalar_tor_prelude_body k entry))) =
  @add_vec_int 64 (sail_pc s) 4.
Proof.
  intros entry.
  change (sail_pc (SailPostlude.account_dispatch_state true
    (put_sail_pc (scalar_tor_prelude_body k entry) (sail_nextpc (scalar_tor_prelude_body k entry)))) =
    @add_vec_int 64 (sail_pc s) 4).
  rewrite SailPostlude.account_dispatch_preserves_pc, sail_pc_put_pc.
  unfold sail_nextpc. rewrite scalar_tor_prelude_body_frame by reflexivity.
  change (sail_nextpc entry = @add_vec_int 64 (sail_pc s) 4).
  unfold entry. apply sail_nextpc_put_nextpc.
Qed.

Lemma scalar_exact_board_tor_prelude_phase_admission k i s mem :
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  scalar_exact_board_csr_round_phases 0x80000000 i s mem (scalar_tor_prelude_csr k)
    (scalar_tor_prelude_operand k) (Z_to_bv 5 0) (scalar_tor_prelude_immediate k) ST.CSRRW ->
  scalar_exact_board_pmp_csr_round_phases 0x80000000 i s mem \/
  scalar_exact_board_observed_epc_write_input i s mem.
Proof.
  intros Hexit Htick Hphase. destruct k.
  - left. right. exists 0%nat, (Z_to_bv 5 5), (Z_to_bv 5 0), false, None.
    split; [lia|exact Hphase].
  - left. left. exists false, (Z_to_bv 5 12), (Z_to_bv 5 0), true, None.
    exact Hphase.
  - right.
    assert (Hdecode : decode32 (encode_csr_raw (scalar_epc_addr false) (Z_to_bv 5 5)
      (Z_to_bv 5 0) false ST.CSRRW) =
      Some (scalar_epc_source_insn false (Z_to_bv 5 5) (Z_to_bv 5 0) false)).
    { vm_compute. f_equal. f_equal; apply bv_eq; reflexivity. }
    exact (proj1 (scalar_exact_board_epc_write_from_phases i s mem
      false (Z_to_bv 5 5) (Z_to_bv 5 0) false Hexit Htick Hphase Hdecode)).
Qed.
