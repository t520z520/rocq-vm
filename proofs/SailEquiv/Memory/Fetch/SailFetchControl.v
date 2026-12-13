From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  PCBridge RamReadAdapter.

Open Scope Z_scope.

Lemma sail_ziccif_enabled : Sail.currentlyEnabled ST.Ext_Ziccif = ST.returnM true.
Proof. vm_compute. reflexivity. Qed.

Local Ltac fetch_control_reg :=
  eapply run_lift_then_catch; [intros; reflexivity |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Local Ltac fetch_control_reg3 :=
  eapply run_lift_then_catch3; [intros; reflexivity |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

(* Derive the actual effectful fetch control, including its initial PC
   reads. A monadic equality to [fetch_bytes] alone would erase these. *)
Theorem sail_fetch_aligned_base_from_bytes base size s s' ram (word : word32) tb :
  let pc := sail_pc s in
  @neq_vec 1 (@access_vec_dec 64 pc 0) ('b"0") = false ->
  @neq_vec 1 (@access_vec_dec 64 pc 1) ('b"0") = false ->
  Sail.is_aligned_vaddr (ST.Virtaddr pc) 4 = true ->
  Sail.isRVC (@subrange_vec_dec 32 word 15 0) = ST.returnM false ->
  sail_run (registers_and_ram_reads base size)
    (Sail.fetch_bytes pc pc 4) (s, ram) (ST.FetchBytes_Success (width := 4) word)
    (s', ram) tb ->
  exists tr, sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
    (s, ram) (ST.F_Base word) (s', ram) tr.
Proof.
  intros pc Hb0 Hb1 Halign Hbase Hread.
  unfold pc, sail_pc, sail_pc_reg in *.
  unfold Sail.fetch. cbn [Sail.get_config_rvfi].
  eexists.
  fetch_control_reg. fetch_control_reg.
  cbn [Sail.ext_fetch_check_pc]. rewrite mr_seq_return.
  unfold ST.Defs.or_boolM, ST.Defs.and_boolM.
  fetch_control_reg3. rewrite Hb0, mr_bind_return.
  cbn beta iota zeta.
  fetch_control_reg3. rewrite Hb1, mr_bind_return, mr_bind_returnm.
  cbn beta iota zeta.
  fetch_control_reg3. rewrite Halign, mr_bind_return.
  rewrite sail_ziccif_enabled, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  fetch_control_reg. fetch_control_reg.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hread |].
  cbn beta iota zeta.
  assert (Hrvc : sail_run (registers_and_ram_reads base size)
    (Sail.isRVC (@subrange_vec_dec 32 word 15 0)) (s', ram) false (s', ram) nil).
  { rewrite Hbase. constructor. }
  eapply run_lift_then_catch; [intros; reflexivity | exact Hrvc | constructor].
Qed.
