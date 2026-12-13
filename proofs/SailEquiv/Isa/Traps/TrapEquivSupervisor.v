From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate
  TrapEquivEntry PrivEquiv_MretSret.

Import ListNotations.
Open Scope Z_scope.

Definition sail_stvec_reg : ST.register := ST.R_bitvector_64 ST.stvec.

Lemma prepare_trap_vector_supervisor_runs fallback s cause target :
  Sail.tvec_addr (ST.register_lookup sail_stvec_reg s) cause = Some target ->
  exists tr, sail_run (with_registers fallback)
    (Sail.prepare_trap_vector ST.Supervisor cause) s target s tr.
Proof.
  intro Htarget.
  destruct (read_reg_runs fallback s sail_stvec_reg) as [tr Hread].
  exists (tr ++ [])%list.
  unfold Sail.prepare_trap_vector.
  eapply sail_run_bind; [exact Hread |].
  cbn beta iota zeta. rewrite Htarget. constructor.
Qed.

Lemma track_trap_supervisor_runs fallback s is_irq cause :
  exists tr, sail_run (with_registers fallback)
    (Sail.track_trap ST.Supervisor is_irq cause) s tt s tr.
Proof.
  eexists. eapply run_sail_sound with (fuel := 100%nat).
  vm_compute. reflexivity.
Qed.

Definition supervisor_trap_mstatus_pre (ms : word64) (priv : PrivilegeMode) : word64 :=
  let saved := bv_set_bit ms mstatus_SPIE_bit (bv_bit ms mstatus_SIE_bit) in
  let disabled := bv_set_bit saved mstatus_SIE_bit false in
  bv_set_bit disabled mstatus_SPP_bit (bool_decide (priv = PrivS)).

Lemma supervisor_trap_mstatus_preserves_sd ms priv :
  mstatus_sync_sd ms = ms ->
  mstatus_sync_sd (supervisor_trap_mstatus_pre ms priv) =
    supervisor_trap_mstatus_pre ms priv.
Proof.
  intro Hsd. apply mstatus_sync_sd_preserves with (ms := ms).
  - exact Hsd.
  - unfold supervisor_trap_mstatus_pre, mstatus_SPIE_bit, mstatus_SIE_bit, mstatus_SPP_bit.
    now rewrite !bv_extract_13_2_set_bit by lia.
  - unfold supervisor_trap_mstatus_pre, mstatus_SPIE_bit, mstatus_SIE_bit,
      mstatus_SPP_bit, mstatus_SD_bit.
    now rewrite !bv_bit_bv_set_bit by lia.
Qed.

Lemma take_delegated_trap_fields cs priv pc (is_irq : bool) code value :
  priv <> PrivM ->
  bv_bit (if is_irq then csr_mideleg cs else csr_medeleg cs) (Z.to_N code) = true ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  let '(mode, target, next_cs) := take_trap cs priv pc is_irq code value in
  mode = PrivS /\
  target = trap_vector_pc (csr_stvec cs) is_irq code /\
  csr_mstatus next_cs = supervisor_trap_mstatus_pre (csr_mstatus cs) priv /\
  csr_sepc next_cs = legalize_epc pc /\
  csr_scause next_cs =
    (if is_irq then bv_or (Z_to_bv 64 (Z.shiftl 1 63)) (Z_to_bv 64 code)
     else Z_to_bv 64 code) /\
  csr_stval next_cs = value.
Proof.
  intros Hpriv Hdeleg Hsd.
  unfold take_trap. cbn beta zeta.
  rewrite (bool_decide_eq_false_2 _ Hpriv), Hdeleg.
  cbn beta iota zeta. repeat split.
  now apply supervisor_trap_mstatus_preserves_sd.
Qed.
