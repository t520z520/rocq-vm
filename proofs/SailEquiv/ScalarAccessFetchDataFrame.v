(** * Register frame after a matched fetch and next-PC update *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv XRegBridge IrqEquivTimerProfile PmpEquiv Sv39EquivPmpScan MemComposition RamChunks
  ScalarAccessLoadMacro ScalarAccessLoadState ScalarAccessPointerMask ScalarAccessSetupPmm
  ScalarAccessAlignedVirtualLoad ScalarAccessPaging ScalarMstatusModePreservation
  ScalarAccessReadRam ScalarAccessSailPma TryStepSuccess ScalarAccessGeometry
  ScalarAccessAlignedLoadMacro ScalarAccessCounterGates PrivEquiv_MretSretMacro FenceEquiv MisaPreservation.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSampledNoIrq IrqEquivSourceMipBridge IrqEquivSelect.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessDataPmaAccess.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_fetch_data_hart_frame_at (offset : Z) h s_irq fetched translated tlb ic :
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) offset) in
  let h_read := set_icache (set_tlb h tlb) ic in
  R_hart h s_irq ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched =
    ST.register_lookup r (sample_retirement_state s_irq)) ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body) ->
  R_hart h body /\
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") /\
  R_hart h_read translated /\
  sail_nextpc translated = bv_add_Z (hart_pc h) offset /\
  scalar_fetch_data_reg_frame (sample_retirement_state s_irq) translated.
Proof.
  intros initial_body h_read Hirq_rel Hfetch_frame Htranslate_frame.
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  pose proof (R_hart_frame_tlb _ _ _ Hsample Hfetch_frame) as Hfetched.
  pose proof (R_hart_no_landing_pad _ _ Hfetched) as Hlanding.
  assert (Hbody : R_hart h initial_body) by now apply R_hart_put_sail_nextpc.
  assert (Hread_cache : R_hart h_read initial_body).
  { destruct Hbody as [Hpc Hx Hp Hmc Hsc Hextra Hcnt Hci Hf Hfcsr Hpmp Hactive' Hb].
    destruct Hb. constructor; try assumption. constructor; assumption. }
  pose proof (R_hart_frame_tlb _ _ _ Hread_cache Htranslate_frame) as Htranslated.
  assert (Hnext : sail_nextpc translated = bv_add_Z (hart_pc h) offset).
  { unfold sail_nextpc. rewrite Htranslate_frame by discriminate. fold (sail_nextpc initial_body).
    unfold initial_body. rewrite sail_nextpc_put_nextpc, sail_scalar_address_offset.
    now rewrite (R_hart_pc _ _ Hfetched). }
  assert (Hframe : scalar_fetch_data_reg_frame (sample_retirement_state s_irq) translated).
  { eapply scalar_fetch_data_reg_frame_trans with (s' := fetched).
    - intros r Htlb _. exact (Hfetch_frame r Htlb).
    - eapply scalar_fetch_data_reg_frame_trans with (s' := initial_body).
      + apply scalar_fetch_data_reg_frame_nextpc.
      + intros r Htlb _. exact (Htranslate_frame r Htlb). }
  repeat match goal with |- _ /\ _ => split end; assumption.
Qed.
