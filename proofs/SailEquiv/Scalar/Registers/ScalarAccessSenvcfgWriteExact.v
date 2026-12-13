(** * Exact Machine write_CSR execution for FIOM-only senvcfg *)
From Stdlib Require Import List ZArith Program.Equality Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  ClockBridge PCBridge SailBareTranslate SailIrqUpdate BoardSenvcfgSsePreservation CsrEquiv_TrapCsrs CsrEquiv_SupervisorRw
  CsrEquiv_SupervisorVecSatp CsrEquiv_PlainRw ScalarAccessReadRunInversion
  ScalarAccessMachineSenvcfgRead ScalarAccessSenvcfgWriteMask.

Import ListNotations.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardControls ScalarAccessBoardExactPmaTranslationReflect.

Open Scope Z_scope.

Local Lemma senvcfg_readback_runs fallback s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  bv_bit (scalar_senvcfg_lookup s) 3 = false ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_senvcfg tt) s (scalar_senvcfg_lookup s) s tr.
Proof.
  intros Hpriv Hclear.
  destruct (sail_read_senvcfg_machine_exact fallback s Hpriv Hclear) as [tr Hread].
  change (sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.read_senvcfg tt)
      (fun result => ST.returnM (@subrange_vec_dec 64 result (Z.sub Sail.xlen 1) 0)))
    s (scalar_senvcfg_lookup s) s tr) in Hread.
  destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hread)
    as (intermediate & result & prefix & suffix & Hcapture & Hret & _).
  cbn beta in Hret. rewrite slice_full64_xlen in Hret.
  change (sail_run (with_registers fallback) (SI.Ret result)
    intermediate (scalar_senvcfg_lookup s) s suffix) in Hret.
  dependent destruction Hret.
  now exists prefix.
Qed.

Theorem sail_write_senvcfg_fiom_exact fallback s value :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  senvcfg_fiom_only (ST.register_lookup sup_senvcfg_reg s) ->
  let new := bv_and value senvcfg_writable_mask in
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR sup_senvcfg_addr value) s (@Values.Ok word64 unit new)
    (ST.register_set sup_senvcfg_reg new s) tr.
Proof.
  intros Hpriv Hold new.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sup_senvcfg_reg) (fun old =>
      ST.Defs.bind (Sail.legalize_senvcfg old (@Sail.zero_extend' 64 64 value)) (fun proposed =>
        ST.Defs.bind
          (ST.Defs.and_boolM (Sail.inVirtualPrivilege tt)
            (ST.Defs.bind (Sail.read_henvcfg tt)
              (fun hcfg => ST.returnM (@eq_vec 1 (Sail._get_HEnvcfg_SSE hcfg) (Z_to_bv 1 0)))))
          (fun blocked =>
            ST.Defs.bind (if blocked then
              ST.Defs.bind (ST.Defs.read_reg sup_senvcfg_reg)
                (fun current => ST.returnM
                  (Sail._update_SEnvcfg_SSE proposed (Sail._get_SEnvcfg_SSE current)))
              else ST.returnM proposed) (fun selected =>
              ST.Defs.bind (ST.Defs.write_reg sup_senvcfg_reg selected) (fun _ =>
                ST.Defs.bind (Sail.read_senvcfg tt) (fun result =>
                  ST.returnM (@Values.Ok word64 unit
                    (@subrange_vec_dec 64 result (Z.sub Sail.xlen 1) 0)))))))))
    s (@Values.Ok word64 unit new) (ST.register_set sup_senvcfg_reg new s) tr).
  destruct (sail_read_reg_runs fallback s sup_senvcfg_reg) as [told Hread].
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tpriv Hread_priv].
  destruct (SailIrqUpdate.write_reg_runs fallback s sup_senvcfg_reg new) as [twrite Hwrite].
  set (updated := ST.register_set sup_senvcfg_reg new s).
  assert (Hnew : scalar_senvcfg_lookup updated = new).
  { exact (register_lookup_set_same sup_senvcfg_reg new s). }
  assert (Hpriv_new : ST.register_lookup sail_priv_reg updated = ST.Machine).
  { exact (eq_trans (register_lookup_set_other sup_senvcfg_reg sail_priv_reg new s eq_refl) Hpriv). }
  assert (Hsse_new : bv_bit (scalar_senvcfg_lookup updated) 3 = false).
  { rewrite Hnew. unfold new. rewrite senvcfg_source_mask_fiom.
    destruct (bv_bit value 0); reflexivity. }
  destruct (senvcfg_readback_runs fallback updated Hpriv_new Hsse_new) as [trb Hreadback].
  rewrite Hnew in Hreadback.
  exists (told ++ ([] ++ (((tpriv ++ []) ++ []) ++ (twrite ++ trb ++ []))))%list.
  eapply sail_run_bind; [exact Hread |].
  cbn beta. rewrite zero_extend_64_id. rewrite sail_legalize_senvcfg_fiom_agrees by exact Hold.
  eapply sail_run_bind; [exact (@SailRunRet _ (with_registers fallback) word64 new s) |].
  eapply sail_run_bind.
  - unfold ST.Defs.and_boolM, Sail.inVirtualPrivilege.
    eapply sail_run_bind.
    + eapply sail_run_bind; [exact Hread_priv |].
      cbn beta. rewrite Hpriv, privLevel_is_virtual_machine. constructor.
    + constructor.
  - cbn beta iota zeta. try rewrite bind_returnM_m. cbn beta.
    eapply sail_run_bind; [exact Hwrite |].
    cbn beta. eapply sail_run_bind; [exact Hreadback |].
    cbn beta. rewrite slice_full64_xlen. constructor.
Qed.

Theorem source_and_sail_senvcfg_write_agree fallback cs s value :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  ST.register_lookup sup_senvcfg_reg s = csr_senvcfg cs ->
  senvcfg_fiom_only (csr_senvcfg cs) ->
  exists cs' tr,
    csr_write cs PrivM sup_senvcfg_addr value = Some cs' /\
    sail_run (with_registers fallback)
      (Sail.write_CSR sup_senvcfg_addr value) s (@Values.Ok word64 unit (csr_senvcfg cs'))
      (ST.register_set sup_senvcfg_reg (csr_senvcfg cs') s) tr.
Proof.
  intros Hpriv Hrel Hold.
  destruct (source_csr_write_senvcfg_fiom cs value) as (cs' & Hwrite & Hresult & _).
  assert (Hold_generated : senvcfg_fiom_only (ST.register_lookup sup_senvcfg_reg s))
    by now rewrite Hrel.
  destruct (sail_write_senvcfg_fiom_exact fallback s value Hpriv Hold_generated) as [tr Hrun].
  exists cs', tr. split; [exact Hwrite | now rewrite Hresult].
Qed.

Theorem reachable_board_hart_senvcfg_fiom_only `{FloatOps}
    board pc dtb ram disk sectors sys hid h :
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (init_sys_state board pc dtb ram disk sectors) sys ->
  sys_harts sys !! hid = Some h ->
  senvcfg_fiom_only (csr_senvcfg (hart_csr h)).
Proof.
  intros Hreach Hlookup.
  eapply (reachable_board_hart_senvcfg_satisfies senvcfg_fiom_only);
    [|left; reflexivity | exact Hreach | exact Hlookup].
  intro value. rewrite senvcfg_source_mask_fiom.
  destruct (bv_bit value 0); [right | left]; reflexivity.
Qed.


(** The existing control frame compares the full register, so a change
    to FIOM has to be represented by an update-aware board round. *)
Theorem senvcfg_write_control_frame_requires_unchanged s value :
  scalar_board_controls_preserved s
    (ST.register_set sup_senvcfg_reg (bv_and value senvcfg_writable_mask) s) ->
  bv_and value senvcfg_writable_mask = ST.register_lookup sup_senvcfg_reg s.
Proof.
  intro Hframe.
  assert (Hin : In sup_senvcfg_reg scalar_board_control_registers).
  { unfold sup_senvcfg_reg, scalar_board_control_registers. cbn. tauto. }
  pose proof (Hframe sup_senvcfg_reg Hin) as Hvalue.
  rewrite register_lookup_set_same in Hvalue.
  exact Hvalue.
Qed.


Theorem senvcfg_fiom_write_preserves_sv39_controls ram_size s value :
  scalar_exact_board_sv39_controls ram_size s ->
  scalar_exact_board_sv39_controls ram_size
    (ST.register_set sup_senvcfg_reg (bv_and value senvcfg_writable_mask) s).
Proof.
  intros [Hpma Hhtif _ Hsse Hpbmt]. constructor.
  - rewrite register_lookup_set_other by reflexivity. exact Hpma.
  - rewrite register_lookup_set_other by reflexivity. exact Hhtif.
  - change (Sail._get_SEnvcfg_UKTE
      (ST.register_lookup sup_senvcfg_reg
        (ST.register_set sup_senvcfg_reg (bv_and value senvcfg_writable_mask) s)) =
      MachineWord.N_to_word 1 0).
    rewrite register_lookup_set_same, senvcfg_source_mask_fiom.
    destruct (bv_bit value 0); reflexivity.
  - rewrite register_lookup_set_other by reflexivity. exact Hsse.
  - rewrite register_lookup_set_other by reflexivity. exact Hpbmt.
Qed.
