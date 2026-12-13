(** Certify an encoded compressed ALU program using fixed RAM and PMP, then
    construct its source path with the actual register and cache updates. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Decode Sv39 PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailIrqUpdate
  BareFetch RamChunks RvcAddiComposition RvcEquiv_AluMacro SeqMacroOutcome
  Sv39EquivPmpScan ScalarAccessExactBoardResetRegisterSuccessorFetch
  ScalarAccessExactBoardBareRvcRamSchedule.

Import ListNotations.
Open Scope Z_scope.

Fixpoint scalar_bare_rvc_ram_program ram pmp pc
    (code : list (ST.instruction * RvcIntegerBody * reg_id)) : Prop :=
  match code with
  | [] => True
  | (insn, body, rd) :: rest =>
      rvc_alu_encoding (ram_half ram pc) insn body rd /\
      scalar_bare_rvc_ram_fetch_ok pmp pc /\
      scalar_bare_rvc_ram_program ram pmp (bv_add_Z pc 2) rest
  end.

Lemma scalar_bare_rvc_ram_next_fields ram h body rd :
  let h1 := scalar_bare_rvc_ram_next ram h body rd in
  hart_pc h1 = bv_add_Z (hart_pc h) 2 /\
  hart_wait h1 = hart_wait h /\
  hart_priv h1 = hart_priv h /\
  csr_pmp (hart_csr h1) = csr_pmp (hart_csr h) /\
  csr_mie (hart_csr h1) = csr_mie (hart_csr h).
Proof.
  cbv zeta.
  unfold scalar_bare_rvc_ram_next, retire_rvc_body, retire_to, write_xreg,
    bump_counters, bump_counters_with, set_counters.
  destruct (bool_decide (bv_unsigned rd = 0));
    repeat split; reflexivity.
Qed.

Theorem scalar_bare_rvc_ram_program_path ram code :
  forall h,
    hart_wait h = false ->
    hart_priv h = PrivM ->
    csr_mie (hart_csr h) = sail_zero64 ->
    sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
    scalar_bare_rvc_ram_program ram (csr_pmp (hart_csr h)) (hart_pc h) code ->
    exists observations hf,
      scalar_bare_rvc_ram_path ram h observations hf /\ length observations = length code.
Proof.
  induction code as [|[[insn body] rd] code IH]; intros h Hwait Hpriv Hmie Hlegal Hcode.
  - exists [], h. split; [constructor|reflexivity].
  - cbn [scalar_bare_rvc_ram_program] in Hcode.
    destruct Hcode as (Hencoding & Hchecks & Htail).
    set (h1 := scalar_bare_rvc_ram_next ram h body rd).
    pose proof (scalar_bare_rvc_ram_next_fields ram h body rd) as Hfields.
    change (hart_pc h1 = bv_add_Z (hart_pc h) 2 /\
      hart_wait h1 = hart_wait h /\ hart_priv h1 = hart_priv h /\
      csr_pmp (hart_csr h1) = csr_pmp (hart_csr h) /\
      csr_mie (hart_csr h1) = csr_mie (hart_csr h)) in Hfields.
    destruct Hfields as (Hpc1 & Hwait1 & Hpriv1 & Hpmp1 & Hmie1).
    assert (Hprogram1 : scalar_bare_rvc_ram_program ram (csr_pmp (hart_csr h1))
      (hart_pc h1) code) by (rewrite Hpmp1, Hpc1; exact Htail).
    destruct (IH h1 (eq_trans Hwait1 Hwait) (eq_trans Hpriv1 Hpriv)
      (eq_trans Hmie1 Hmie) ltac:(rewrite Hpmp1; exact Hlegal) Hprogram1)
      as (observations & hf & Hpath & Hlength).
    exists (mkHartMacroObservation HRetired [ram_read_txn ram RFetch (hart_pc h, W2)] ::
      observations), hf.
    split.
    + eapply ScalarBareRvcRamNext with (insn := insn) (body := body) (rd := rd).
      * exact Hwait.
      * intros. now apply scalar_source_select_pending_none_mie_zero.
      * exact Hpriv.
      * exact Hencoding.
      * rewrite Hpriv. reflexivity.
      * exact Hlegal.
      * exact Hchecks.
      * exact Hpath.
    + simpl. now rewrite Hlength.
Qed.
