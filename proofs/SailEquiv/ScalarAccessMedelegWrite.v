(** * Machine exception delegation writes. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts Instances.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge PCBridge
  ClockBridge FenceEquiv ScalarAccessLoadState CsrExecCore CsrComposition CsrEquiv_TrapCsrs
  CsrEquiv_PlainRw CsrEquiv_DecodeMscratch MachineRegisterEquiv FloatEquiv_Freg
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition MisaPreservation
  ScalarAccessMscratchWriteback IrqEquivSelect IrqEquivMtiComposition PrivEquiv_MretSret.

Import ListNotations.
Open Scope Z_scope.

Local Lemma medeleg_same_field (word : word64) (bit : N) (field : bv 1) :
  (bit < 64)%N ->
  bv_extract bit 1 word = field ->
  bv_set_field word bit field = word.
Proof.
  intros Hbit <-.
  apply bv64_eq_by_testbit. intros j Hj.
  rewrite bv_bit_bv_set_field by lia.
  destruct (N.leb_spec bit j); destruct (N.ltb_spec j (bit + 1)%N); try reflexivity.
  replace j with bit by lia.
  rewrite N.sub_diag, bv_bit_extract_gen by lia.
  now rewrite N.add_0_r.
Qed.

Local Lemma medeleg_zero_field value (bit : N) :
  (bit < 64)%N -> bv_bit medeleg_mask bit = false ->
  bv_extract bit 1 (bv_and value medeleg_mask) = Z_to_bv 1 0.
Proof.
  intros Hbit Hmask.
  assert (Hb : bv_bit (bv_and value medeleg_mask) bit = false).
  { rewrite bv_bit_and_64 by lia. now rewrite Hmask, Bool.andb_false_r. }
  change (bv_extract bit 1 (bv_and value medeleg_mask) = ('b"0")).
  apply bv1_eq_of_bit. rewrite bv_bit_extract_gen by lia. now rewrite N.add_0_r, Hb.
Qed.

Theorem sail_legalize_medeleg_agrees (old value : word64) :
  Sail.legalize_medeleg old value = ST.returnM (bv_and value medeleg_mask).
Proof.
  assert (HH : Sail.currentlyEnabled ST.Ext_H = ST.returnM false)
    by (vm_compute; reflexivity).
  assert (HT : Sail.currentlyEnabled ST.Ext_Sdtrig = ST.returnM false)
    by (vm_compute; reflexivity).
  assert (HM : Sail.plat_medeleg_delegatable_bits = medeleg_mask)
    by (apply bv_eq; vm_compute; reflexivity).
  unfold Sail.legalize_medeleg. rewrite HH, HT, HM.
  cbn [ST.Defs.and_boolM ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
  unfold Sail.Mk_Medeleg, Sail._update_Medeleg_Breakpoint, Sail._update_Medeleg_MEnvCall,
    Sail._update_Medeleg_Double_Trap, Sail._update_Medeleg_VSEnvCall,
    Sail._update_Medeleg_Fetch_GPage_Fault, Sail._update_Medeleg_Load_GPage_Fault,
    Sail._update_Medeleg_Virtual_Instr, Sail._update_Medeleg_SAMO_GPage_Fault,
    Sail._get_Medeleg_Breakpoint, update_subrange_vec_dec, subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx.
  rewrite !MachineWord.cast_idx_refl.
  change (ST.returnM (MachineWord.update_slice
    (MachineWord.update_slice
      (MachineWord.update_slice
        (MachineWord.update_slice
          (MachineWord.update_slice
            (MachineWord.update_slice
              (MachineWord.update_slice
                (MachineWord.update_slice (bv_and value medeleg_mask) 23%N (Z_to_bv 1 0))
                22%N (Z_to_bv 1 0))
              21%N (Z_to_bv 1 0))
            20%N (Z_to_bv 1 0))
          10%N (Z_to_bv 1 0))
        16%N (Z_to_bv 1 0))
      11%N (Z_to_bv 1 0))
    3%N (bv_extract 3 1 (bv_and value medeleg_mask))) =
    ST.returnM (bv_and value medeleg_mask)).
  rewrite !update_slice_eq_bv_set_field by lia.
  assert (Hclear : forall bit : N,
      (bit < 64)%N -> bv_bit medeleg_mask bit = false ->
      bv_set_field (bv_and value medeleg_mask) bit (Z_to_bv 1 0) =
      bv_and value medeleg_mask).
  { intros bit Hbit Hmask. apply medeleg_same_field; [exact Hbit|].
    now apply medeleg_zero_field. }
  do 7 (rewrite Hclear by (first [reflexivity | lia])).
  rewrite medeleg_same_field by (first [reflexivity | lia]).
  reflexivity.
Qed.

Theorem sail_write_medeleg_agrees fallback cs s value :
  exists cs' trace,
    csr_write cs PrivM trap_medeleg_addr value = Some cs' /\
    sail_run (with_registers fallback) (Sail.write_CSR trap_medeleg_addr value) s
      (@Values.Ok word64 unit (csr_medeleg cs'))
      (ST.register_set trap_medeleg_reg (csr_medeleg cs') s) trace.
Proof.
  assert (Hsource : exists cs',
    csr_write cs PrivM trap_medeleg_addr value = Some cs' /\
    csr_medeleg cs' = bv_and value medeleg_mask).
  { eexists. split; reflexivity. }
  destruct Hsource as (cs' & Hwrite & Hvalue).
  destruct (sail_write_medeleg_exact fallback s value (bv_and value medeleg_mask))
    as [trace Hrun].
  { rewrite sail_legalize_medeleg_agrees. exists []; constructor. }
  exists cs', trace. split; [exact Hwrite | now rewrite Hvalue].
Qed.
