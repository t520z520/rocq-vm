From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailWordOps Bitfield RamReadAdapter PCBridge JumpAlignment RvcFetch
  RvcComposition HalfwordJumpComposition.

Import ListNotations.
Open Scope Z_scope.

Local Ltac fetch_control_reg :=
  eapply run_lift_then_catch; [intros; reflexivity |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

Local Ltac fetch_control_reg3 :=
  eapply run_lift_then_catch3; [intros; reflexivity |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

(* ------------------------------------------------------------------ *)
(* Non-wide Ziccif path: PC = 2 mod 4, so the aligned-four branch is   *)
(* not taken.  The alignment guard itself reads misa.C because bit 1   *)
(* is set; the Ziccif check short-circuits on the false alignment.     *)
(* ------------------------------------------------------------------ *)

Theorem sail_fetch_halfword_rvc_from_bytes base size s s' ram (ilo : word16) tb trv :
  let pc := sail_pc s in
  @neq_vec 1 (@access_vec_dec 64 pc 0) ('b"0") = false ->
  @neq_vec 1 (@access_vec_dec 64 pc 1) ('b"0") = true ->
  Sail.is_aligned_vaddr (ST.Virtaddr pc) 4 = false ->
  sail_misa_c_enabled s ->
  sail_run (registers_and_ram_reads base size)
    (Sail.isRVC ilo) (s', ram) true (s', ram) trv ->
  sail_run (registers_and_ram_reads base size)
    (Sail.fetch_bytes pc pc 2) (s, ram)
    (ST.FetchBytes_Success (width := 2) ilo) (s', ram) tb ->
  exists tr,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s, ram) (ST.F_RVC ilo) (s', ram) tr.
Proof.
  intros pc Hb0 Hb1 Halign Hcm Hrvc Hread.
  destruct (sail_zca_check_runs reject_effects s Hcm) as [tz Hz].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hz)
    as Hzca.
  unfold pc, sail_pc, sail_pc_reg in *.
  unfold Sail.fetch. cbn [Sail.get_config_rvfi].
  eexists.
  fetch_control_reg. fetch_control_reg.
  cbn [Sail.ext_fetch_check_pc]. rewrite mr_seq_return.
  unfold ST.Defs.or_boolM, ST.Defs.and_boolM.
  fetch_control_reg3. rewrite Hb0, mr_bind_return.
  cbn beta iota zeta.
  fetch_control_reg3. rewrite Hb1, mr_bind_return.
  cbn beta iota zeta.
  eapply run_lift_then_catch2; [intros; reflexivity | exact Hzca |].
  cbn beta iota zeta.
  change (sail_riscv_types.not true) with false.
  rewrite mr_bind_return.
  cbn beta iota zeta.
  fetch_control_reg3. rewrite Halign, mr_bind_return.
  cbn beta iota zeta.
  fetch_control_reg. fetch_control_reg.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hread |].
  cbn beta iota zeta.
  eapply run_lift_then_catch; [intros; reflexivity | exact Hrvc |].
  cbn beta iota zeta.
  constructor.
Qed.

(* Discharge the isRVC run from the actual misa.C check. *)
Lemma sail_fetch_halfword_rvc_bare_machine base size s s' ram (ilo : word16) tb :
  let pc := sail_pc s in
  @neq_vec 1 (@access_vec_dec 64 pc 0) ('b"0") = false ->
  @neq_vec 1 (@access_vec_dec 64 pc 1) ('b"0") = true ->
  Sail.is_aligned_vaddr (ST.Virtaddr pc) 4 = false ->
  sail_misa_c_enabled s ->
  sail_misa_c_enabled s' ->
  bv_extract 0 2 ilo <> Z_to_bv 2 3 ->
  sail_run (registers_and_ram_reads base size)
    (Sail.fetch_bytes pc pc 2) (s, ram)
    (ST.FetchBytes_Success (width := 2) ilo) (s', ram) tb ->
  exists tr,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s, ram) (ST.F_RVC ilo) (s', ram) tr.
Proof.
  intros pc Hb0 Hb1 Halign Hcm Hcm' Hlo Hread.
  destruct (sail_isRVC_rvc_runs reject_effects s' ilo Hcm' Hlo) as [trv Hrvc0].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hrvc0)
    as Hrvc.
  exact (sail_fetch_halfword_rvc_from_bytes base size s s' ram ilo tb trv
    Hb0 Hb1 Halign Hcm Hrvc Hread).
Qed.

(* Canonical C.NOP instance: the actual non-wide Sail fetch. *)
Lemma sail_fetch_c_nop_halfword_pc base size s ram tf :
  let pc := sail_pc s in
  @neq_vec 1 (@access_vec_dec 64 pc 0) ('b"0") = false ->
  @neq_vec 1 (@access_vec_dec 64 pc 1) ('b"0") = true ->
  Sail.is_aligned_vaddr (ST.Virtaddr pc) 4 = false ->
  sail_misa_c_enabled s ->
  sail_run (registers_and_ram_reads base size)
    (Sail.fetch_bytes pc pc 2) (s, ram)
    (ST.FetchBytes_Success (width := 2) c_nop_half) (s, ram) tf ->
  exists tr,
    sail_run (registers_and_ram_reads base size) (Sail.fetch tt)
      (s, ram) (ST.F_RVC c_nop_half) (s, ram) tr.
Proof.
  intros pc Hb0 Hb1 Halign Hcm Hread.
  assert (Hlo : bv_extract 0 2 c_nop_half <> Z_to_bv 2 3).
  { unfold c_nop_half. vm_compute. discriminate 1. }
  exact (sail_fetch_halfword_rvc_bare_machine base size s s ram c_nop_half tf
    Hb0 Hb1 Halign Hcm Hcm Hlo Hread).
Qed.

