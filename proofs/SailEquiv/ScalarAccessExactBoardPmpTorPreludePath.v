(** * Three actual consecutive exact-board TOR CSR steps *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailRun SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule BareFetch PCBridge XRegBridge
  PrivEquiv_MretSret ScalarAccessEpcWrite ScalarAccessExactBoardPmpCsrCertifiedReplay
  ScalarAccessExactBoardResetPmpTorSetup ScalarAccessExactBoardPmpTorPreludePhases
  ScalarAccessExactBoardPmpTorPreludeEndpoint ScalarAccessExactBoardPmpTorPreludeReady
  ScalarAccessExactBoardPmpTorPreludeRun.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_tor_exact_prelude_round k i s mem final : Prop :=
  scalar_exact_board_csr_round_phases 0x80000000 i s mem (scalar_tor_prelude_csr k)
    (scalar_tor_prelude_operand k) (Z_to_bv 5 0) (scalar_tor_prelude_immediate k) ST.CSRRW /\
  exists trace, sail_macro_step
    (sail_scalar_physical_effects (sail_rva20s64_board_config 0x80000000))
    (input_step_no i) (input_exit_wait i) (input_tick i) s mem false final mem trace.

Definition scalar_tor_pre_mret_controls : list ST.register :=
  [ST.R_bitvector_64 ST.misa; ST.R_bitvector_64 ST.mstatus;
   ST.R_bitvector_64 ST.satp; ST.R_bitvector_64 ST.medeleg; ST.R_bitvector_64 ST.mtvec].

Definition scalar_tor_pre_mret_frame s final : Prop :=
  forall r, In r scalar_tor_pre_mret_controls ->
    ST.register_lookup r final = ST.register_lookup r s.

Local Lemma scalar_tor_ep_pre_mret_frame board k s mem s_irq ti :
  forall cs, scalar_tor_machine_ready cs s ->
  sail_run (sail_scalar_physical_effects board) (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  scalar_tor_pre_mret_frame s (scalar_tor_prelude_endpoint k s_irq).
Proof.
  intros cs Hready Hupdate;
    pose proof (scalar_tor_machine_ready_misa _ _ Hready) as HS;
    intros r Hr; cbn [scalar_tor_pre_mret_controls In] in Hr;
    repeat (destruct Hr as [<-|Hr];
      [apply (scalar_tor_prelude_endpoint_register_frame board k s mem s_irq ti _ HS Hupdate);
        reflexivity|]);
    contradiction.
Qed.

Theorem scalar_exact_board_tor_three_csr_steps cs1 cs2 cs3 i1 i2 i3 s rom ram :
  let mem := mkSailPhysicalMemory rom ram in
  input_tick i1 = (fun _ => true) ->
  input_tick i2 = (fun _ => true) ->
  input_tick i3 = (fun _ => true) ->
  scalar_tor_machine_ready init_csr_state s ->
  sail_pc s = Z_to_bv 64 0x80000004 ->
  sail_xread s (Z_to_bv 5 5) = scalar_reset_pmp_user_entry ->
  scalar_epc_lookup s false = Z_to_bv 64 0 ->
  ram_word32 ram (Z_to_bv 64 0x80000004) = scalar_tor_prelude_word TorPreludeAddress ->
  ram_word32 ram (Z_to_bv 64 0x80000008) = scalar_tor_prelude_word TorPreludeConfig ->
  ram_word32 ram (Z_to_bv 64 0x8000000c) = scalar_tor_prelude_word TorPreludeTarget ->
  csr_write init_csr_state PrivM (scalar_tor_prelude_csr TorPreludeAddress)
    scalar_reset_pmp_user_entry = Some cs1 ->
  csr_write cs1 PrivM (scalar_tor_prelude_csr TorPreludeConfig) scalar_reset_pmp_tor_x = Some cs2 ->
  csr_write cs2 PrivM (scalar_tor_prelude_csr TorPreludeTarget)
    scalar_reset_pmp_user_entry = Some cs3 ->
  pmp_check (csr_pmp cs1) PrivM (Z_to_bv 64 0x80000008) W4 AccFetch = true ->
  pmp_check (csr_pmp cs2) PrivM (Z_to_bv 64 0x8000000c) W4 AccFetch = true ->
  exists s1 s2 final,
    scalar_tor_exact_prelude_round TorPreludeAddress i1 s mem s1 /\
    scalar_tor_exact_prelude_round TorPreludeConfig i2 s1 mem s2 /\
    scalar_tor_exact_prelude_round TorPreludeTarget i3 s2 mem final /\
    scalar_tor_machine_ready cs3 final /\
    sail_pc final = Z_to_bv 64 0x80000010 /\
    scalar_epc_lookup final false = scalar_reset_pmp_user_entry /\
    scalar_tor_pre_mret_frame s final.
Proof.
  intros mem Htick1 Htick2 Htick3 Hready Hpc Hx5 Hepc Hw1 Hw2 Hw3 Hwr1 Hwr2 Hwr3 Hpmp2 Hpmp3.
  destruct (scalar_exact_board_tor_ready_round init_csr_state cs1 TorPreludeAddress
    i1 s rom ram Htick1 Hready
    ltac:(cbn [scalar_tor_prelude_value]; now rewrite Hx5)
    ltac:(rewrite Hpc; reflexivity) ltac:(now rewrite Hpc)
    eq_refl ltac:(rewrite Hpc; reflexivity) ltac:(rewrite Hpc; reflexivity)
    ltac:(discriminate))
    as (Hphase1 & irq1 & ti1 & tr1 & Hupdate1 & Hrun1 & Hready1 & Hpc1 & Hx51 & Hepc1).
  set (s1 := scalar_tor_prelude_endpoint TorPreludeAddress irq1) in *.
  assert (Hpc1' : sail_pc s1 = Z_to_bv 64 0x80000008).
  { rewrite Hpc1, Hpc. apply bv_eq. vm_compute. reflexivity. }
  destruct (scalar_exact_board_tor_ready_round cs1 cs2 TorPreludeConfig
    i2 s1 rom ram Htick2 Hready1 Hwr2
    ltac:(rewrite Hpc1'; reflexivity) ltac:(now rewrite Hpc1')
    eq_refl ltac:(rewrite Hpc1'; reflexivity) ltac:(now rewrite Hpc1')
    ltac:(discriminate))
    as (Hphase2 & irq2 & ti2 & tr2 & Hupdate2 & Hrun2 & Hready2 & Hpc2 & Hx52 & Hepc2).
  set (s2 := scalar_tor_prelude_endpoint TorPreludeConfig irq2) in *.
  assert (Hpc2' : sail_pc s2 = Z_to_bv 64 0x8000000c).
  { rewrite Hpc2, Hpc1'. apply bv_eq. vm_compute. reflexivity. }
  assert (Hx52' : sail_xread s2 (Z_to_bv 5 5) = scalar_reset_pmp_user_entry)
    by now rewrite Hx52, Hx51.
  assert (Hepc2' : scalar_epc_lookup s2 false = Z_to_bv 64 0)
    by now rewrite Hepc2, Hepc1.
  destruct (scalar_exact_board_tor_ready_round cs2 cs3 TorPreludeTarget
    i3 s2 rom ram Htick3 Hready2
    ltac:(cbn [scalar_tor_prelude_value]; now rewrite Hx52')
    ltac:(rewrite Hpc2'; reflexivity) ltac:(now rewrite Hpc2')
    eq_refl ltac:(rewrite Hpc2'; reflexivity) ltac:(now rewrite Hpc2')
    ltac:(intro; rewrite Hepc2'; unfold epc_aligned; split; [reflexivity|intros; reflexivity]))
    as (Hphase3 & irq3 & ti3 & tr3 & Hupdate3 & Hrun3 & Hready3 & Hpc3 & Hx53 & Hepc3).
  set (final := scalar_tor_prelude_endpoint TorPreludeTarget irq3) in *.
  exists s1, s2, final.
  refine (conj (conj Hphase1 (ex_intro _ tr1 Hrun1))
    (conj (conj Hphase2 (ex_intro _ tr2 Hrun2))
      (conj (conj Hphase3 (ex_intro _ tr3 Hrun3)) (conj Hready3 (conj _ (conj _ _)))))).
  - rewrite Hpc3, Hpc2'. apply bv_eq. vm_compute. reflexivity.
  - rewrite Hepc3, Hx52'. apply bv_eq. vm_compute. reflexivity.
  - intros r Hr.
    pose proof (scalar_tor_ep_pre_mret_frame _ TorPreludeAddress s mem irq1 ti1
      init_csr_state Hready Hupdate1 r Hr) as Hf1.
    pose proof (scalar_tor_ep_pre_mret_frame _ TorPreludeConfig s1 mem irq2 ti2
      cs1 Hready1 Hupdate2 r Hr) as Hf2.
    pose proof (scalar_tor_ep_pre_mret_frame _ TorPreludeTarget s2 mem irq3 ti3
      cs2 Hready2 Hupdate3 r Hr) as Hf3.
    exact (eq_trans Hf3 (eq_trans Hf2 Hf1)).
Qed.
