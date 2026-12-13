(** * Sail paging selection for ordinary RV64 scalar accesses *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  SailBareTranslate SailScalarPhysicalBus ScalarAccessPmaRangeComposition.
From RocqVMProofs.SailEquiv Require CsrEquiv_SupervisorRw Sv39Equiv.

Import ListNotations.
Open Scope Z_scope.

(** Machine accesses do not consult any supervisor registers. For supervisor
    and user accesses, the shared profile uses RV64 and admits Bare and Sv39. *)
Definition scalar_paging_registers cs eff s : Prop :=
  eff <> PrivM ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs /\
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) s))
    (MachineWord.N_to_word 1 1) = true /\
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 /\
  (satp_mode (csr_satp cs) = 0 \/ satp_mode (csr_satp cs) = 8).

Local Lemma scalar_satp_mode_rv64_runs fallback s satp priv mode bits :
  Instances.generic_eq priv ST.Machine = false ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = satp ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup (ST.R_bitvector_64 ST.misa) s))
    (MachineWord.N_to_word 1 1) = true ->
  Sail._get_Mstatus_SXL (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) =
    MachineWord.N_to_word 2 2 ->
  Sail._get_Satp64_Mode (Sail.Mk_Satp64 satp) = bits ->
  Sail.satpMode_of_bits ST.RV64 bits = ST.returnM (Some mode) ->
  exists tr, sail_run (with_registers fallback) (Sail.satp_mode priv) s mode s tr.
Proof.
  intros Hnonmachine Hsatp Hmisa Hsxl Hbits Hdec.
  destruct (CsrEquiv_SupervisorRw.Ext_S_true_runs_sup fallback s
    (ST.register_lookup (ST.R_bitvector_64 ST.misa) s) eq_refl Hmisa)
    as [t_s Hs].
  assert (Hor : forall m : ST.M bool,
    ST.Defs.or_boolM (ST.returnM false) m = m) by reflexivity.
  unfold Sail.satp_mode. rewrite Hnonmachine, Hor.
  eexists. eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hs | constructor].
  - cbn beta iota. unfold Sail.architecture.
    eapply SailRunNext; [reflexivity |]. cbn beta.
    rewrite Hsxl. cbn beta iota.
    eapply SailRunNext; [reflexivity |]. cbn beta.
    rewrite Hsatp, Hbits. cbn [ST.returnM ST.Defs.returnm ST.Interface.iMon_bind].
    rewrite Hdec. constructor.
Qed.

Theorem sail_scalar_satp_mode_agrees fallback cs eff s :
  scalar_paging_registers cs eff s ->
  exists tr, sail_run (with_registers fallback) (Sail.satp_mode (pmp_sail_priv eff))
    s (if translation_active cs eff then ST.Sv39 else ST.Bare) s tr.
Proof.
  intro Hprofile.
  destruct (decide (eff = PrivM)) as [-> | Hnonmachine].
  { change (exists tr, sail_run (with_registers fallback) (Sail.satp_mode ST.Machine)
      s ST.Bare s tr).
    rewrite satp_mode_machine. exists []; constructor. }
  destruct (Hprofile Hnonmachine) as (Hsatp & Hmisa & Hsxl & Hmode).
  assert (Hnonmachine_sail : Instances.generic_eq (pmp_sail_priv eff) ST.Machine = false)
    by (destruct eff; [reflexivity | reflexivity | contradiction]).
  unfold translation_active. rewrite bool_decide_eq_false_2 by exact Hnonmachine.
  cbn [negb andb].
  assert (Hbits : bv_unsigned (Sail._get_Satp64_Mode (Sail.Mk_Satp64 (csr_satp cs))) =
    satp_mode (csr_satp cs)).
  { exact (Sv39Equiv.Sv39Equiv.sail_satp_mode_eq (csr_satp cs)). }
  destruct Hmode as [Hbare | Hsv39].
  - rewrite Hbare.
    eapply scalar_satp_mode_rv64_runs with (satp := csr_satp cs)
      (bits := MachineWord.N_to_word 4 0); try eassumption.
    + apply bv_eq. now rewrite Hbits, Hbare.
    + reflexivity.
  - rewrite Hsv39.
    eapply scalar_satp_mode_rv64_runs with (satp := csr_satp cs)
      (bits := MachineWord.N_to_word 4 8); try eassumption.
    + apply bv_eq. now rewrite Hbits, Hsv39.
    + reflexivity.
Qed.

Theorem sail_scalar_is_vmem_active_agrees fallback cs eff s :
  scalar_paging_registers cs eff s ->
  exists tr, sail_run (with_registers fallback)
    (Sail.is_vmem_active (pmp_sail_priv eff)) s (translation_active cs eff) s tr.
Proof.
  intro Hprofile.
  destruct (sail_scalar_satp_mode_agrees fallback cs eff s Hprofile) as [t_mode Hmode].
  assert (Hordinary : Sail.privLevel_is_virtual (pmp_sail_priv eff) = false)
    by (destruct eff; reflexivity).
  unfold Sail.is_vmem_active. rewrite Hordinary.
  exists (t_mode ++ [])%list.
  eapply sail_run_bind; [exact Hmode |].
  destruct (translation_active cs eff); constructor.
Qed.

Theorem sail_scalar_is_vmem_active_board bcfg mem cs eff s :
  scalar_paging_registers cs eff s ->
  exists tr, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.is_vmem_active (pmp_sail_priv eff)) (s, mem) (translation_active cs eff) (s, mem) tr.
Proof.
  intro Hprofile.
  destruct (sail_scalar_is_vmem_active_agrees reject_effects cs eff s Hprofile) as [tr Hrun].
  exists tr.
  exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg mem _ _ _ _ _ _ Hrun).
Qed.
