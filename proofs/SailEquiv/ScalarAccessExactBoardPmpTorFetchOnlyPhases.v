(** * Fetch-only replay admission for the six reset TOR rounds *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro MacroSchedule
  SailPhysicalBus SailScalarPhysicalBus ClockBridge
  ScalarAccessBoardExactPmaObservedFetchOnlyMatchers
  ScalarAccessBoardExactPmaObservedPmpaddrIndexedWriteFetch
  ScalarAccessBoardExactPmaObservedPmpcfgWriteFetch
  ScalarAccessBoardExactPmaObservedEpcWrite ScalarAccessBoardExactPmaObservedXret
  ScalarAccessBoardExactPmaUpperSchedule ScalarAccessBoardExactPmaObservedPrivPmpFault
  ScalarAccessPmpcfgWriteBody ScalarAccessPmpaddrIndexedCsr ScalarAccessPmpaddrIndexedWriteBody
  ScalarAccessEpcWrite ScalarAccessBoardEpcWrite CsrComposition
  ScalarAccessExactBoardEpcWriteObservedPhases
  ScalarAccessExactBoardPmpCsrCertifiedReplay ScalarAccessExactBoardPmpCsrObservedPhases
  ScalarAccessExactBoardPmpTorPreludePhases ScalarAccessExactBoardMepcCsrrwCertificate
  ScalarAccessExactBoardPrivilegeDeniedPmpRoundCertificate
  ScalarAccessExactBoardPrivilegeDeniedPmpObservedPhase
  ScalarAccessExactBoardPrivilegeDeniedPmpLabelledPhase ScalarAccessUpdateMipRegisterFrame.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.

Definition scalar_exact_board_tor_fetch_only_input i s mem : Prop :=
  scalar_exact_board_observed_upper_input i s mem \/
  scalar_exact_board_observed_machine_pmpaddr_indexed_csrrw_input 0%nat i s mem \/
  scalar_exact_board_observed_machine_pmpcfg_csrrw_input i s mem \/
  scalar_exact_board_observed_epc_write_input i s mem \/
  scalar_exact_board_observed_xret_input i s mem \/
  scalar_exact_board_observed_illegal_priv_pmp_input i s mem.

Theorem scalar_exact_board_tor_fetch_only_matcher `{FloatOps} initial_ram disk sectors :
  scalar_exact_board_fetch_only_outcome_matcher initial_ram disk sectors scalar_exact_board_tor_fetch_only_input.
Proof.
  unfold scalar_exact_board_tor_fetch_only_input.
  apply scalar_exact_board_fetch_only_outcome_matcher_union.
  - apply scalar_exact_board_observed_upper_fetch_only_matcher.
  - apply scalar_exact_board_fetch_only_outcome_matcher_union.
    + apply scalar_exact_board_observed_machine_pmpaddr_indexed_csrrw_fetch_only_matcher. lia.
    + apply scalar_exact_board_fetch_only_outcome_matcher_union.
      * apply scalar_exact_board_observed_machine_pmpcfg_csrrw_fetch_only_matcher.
      * apply scalar_exact_board_fetch_only_outcome_matcher_union.
        -- apply scalar_exact_board_observed_epc_write_fetch_only_matcher.
        -- apply scalar_exact_board_fetch_only_outcome_matcher_union.
           ++ apply scalar_exact_board_observed_xret_fetch_only_matcher.
           ++ apply scalar_exact_board_observed_illegal_priv_pmp_fetch_only_matcher.
Qed.

Lemma scalar_exact_board_tor_prelude_fetch_only_input k i s mem :
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  scalar_exact_board_csr_round_phases 0x80000000 i s mem (scalar_tor_prelude_csr k)
    (scalar_tor_prelude_operand k) (Z_to_bv 5 0) (scalar_tor_prelude_immediate k) ST.CSRRW ->
  scalar_exact_board_tor_fetch_only_input i s mem.
Proof.
  intros Hexit Htick Hphase.
  unfold scalar_exact_board_tor_fetch_only_input.
  destruct k.
  - right. left.
    split; [discriminate|].
    destruct (scalar_exact_board_csr_phases_supply_observation _ _ _ _ _ _ _ _ _ Hphase)
      as (Hpriv & Hobserve).
    refine (conj Hexit (conj Htick (conj Hpriv _))).
    intros waiting final final_mem trace Hrun.
    destruct (Hobserve waiting final final_mem trace Hrun) as (info & Hobs & HC & Hbits).
    exists info, (Z_to_bv 5 5), (Z_to_bv 5 0), false.
    refine (conj Hobs (conj HC _)).
    apply (proj2 (scalar_pmpaddr_indexed_csrrw_decode_iff 0%nat _ _ _ _)). exact Hbits.
  - right. right. left.
    destruct (scalar_exact_board_csr_phases_supply_observation _ _ _ _ _ _ _ _ _ Hphase)
      as (Hpriv & Hobserve).
    refine (conj Hexit (conj Htick (conj Hpriv _))).
    intros waiting final final_mem trace Hrun.
    destruct (Hobserve waiting final final_mem trace Hrun) as (info & Hobs & HC & Hbits).
    exists info, false, (Z_to_bv 5 12), (Z_to_bv 5 0), true.
    refine (conj Hobs (conj HC _)).
    apply (proj2 (scalar_pmpcfg_csrrw_decode_iff _ _ _ _ _)). exact Hbits.
  - right. right. right. left.
    assert (Hdecode : decode32 (encode_csr_raw (scalar_epc_addr false) (Z_to_bv 5 5)
      (Z_to_bv 5 0) false ST.CSRRW) =
      Some (scalar_epc_source_insn false (Z_to_bv 5 5) (Z_to_bv 5 0) false)).
    { vm_compute. f_equal. f_equal; apply bv_eq; reflexivity. }
    exact (proj1 (scalar_exact_board_epc_write_from_phases i s mem
      false (Z_to_bv 5 5) (Z_to_bv 5 0) false Hexit Htick Hphase Hdecode)).
Qed.

Lemma scalar_exact_board_denied_pmp_fetch_only_input i s mem :
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  scalar_exact_board_privilege_denied_pmp_bare_round_phases i s mem ->
  scalar_exact_board_observed_illegal_priv_pmp_input i s mem.
Proof.
  destruct mem as [rom ram].
  intros Hexit Htick (cs & s_irq & fetched & fetched_mem & pm & target & operand & rd & immediate &
    op & reentrant & ti & t_dispatch & t_reenter & t_fetch & dest & Htarget & HS & Hinitial &
    Hupdate & Htrigger_initial & Hpriv & Hdispatch & Hreenter & Hfetch & Hdomain & Help & Hvec).
  assert (Hactive : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_hart_state_reg s_irq eq_refl).
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s
      (mkSailPhysicalMemory rom ram) s_irq ti SailPostlude.sail_hart_state_reg HS
      eq_refl eq_refl Hupdate).
    exact Hinitial. }
  assert (Htrigger : ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_written_trigger_index_reg s_irq eq_refl).
    rewrite (sail_scalar_sample_after_update_mip_register_frame board s
      (mkSailPhysicalMemory rom ram) s_irq ti SailPostlude.sail_written_trigger_index_reg HS
      eq_refl eq_refl Hupdate).
    exact Htrigger_initial. }
  destruct (sail_scalar_certify_exact_board_privilege_denied_pmp_bare_round_from_phases
    0x80000000 cs rom ram i s s_irq fetched fetched_mem pm target operand rd immediate op
    reentrant ti t_dispatch t_reenter t_fetch dest Htick Htarget HS Hupdate Hactive
    Htrigger Hpriv Hdispatch Hreenter Hfetch Hdomain Help Hvec) as ((tb & Hbody) & _).
  eapply scalar_exact_board_privilege_denied_pmp_active_phase_supplies_observation; eassumption.
Qed.
