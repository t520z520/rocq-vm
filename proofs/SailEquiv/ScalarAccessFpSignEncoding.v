(** * Symbolic FSGNJ encoding and generated floating-point enable checks *)
From Stdlib Require Import Bool List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords TypeCasts Values MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Ast CSR Decode Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPostlude
  SailWordOps Bitfield MemComposition HartStateEquiv
  MachineRegisterEquiv FloatEquiv_Freg FloatEquiv_Dirty ScalarAccessFpSignState.

Open Scope Z_scope.

Definition fp_sign_funct7 (fmt : FpWidth) : bv 7 :=
  Z_to_bv 7 (match fmt with Fp32 => 0x10 | Fp64 => 0x11 end).
Definition fp_sign_funct3 (op : FpSgnjOp) : bv 3 :=
  Z_to_bv 3 (match op with FpSGNJ => 0 | FpSGNJN => 1 | FpSGNJX => 2 end).
Definition encode_fp_sign fmt op (rd rs1 rs2 : freg_id) : word32 :=
  bv_concat 32 (fp_sign_funct7 fmt)
    (bv_concat 25 rs2 (bv_concat 20 rs1 (bv_concat 15 (fp_sign_funct3 op)
      (bv_concat 12 rd (Z_to_bv 7 0x53))))).

Local Ltac fp_sign_low n m := rewrite (extract_concat_low n m) by lia.
Local Ltac fp_sign_high n m := rewrite (extract_concat_high n m); apply extract_all.

Lemma encode_fp_sign_opcode fmt op rd rs1 rs2 :
  bv_extract 0 7 (encode_fp_sign fmt op rd rs1 rs2) = Z_to_bv 7 0x53.
Proof.
  unfold encode_fp_sign. fp_sign_low 7%N 25%N. fp_sign_low 5%N 20%N.
  fp_sign_low 5%N 15%N. fp_sign_low 3%N 12%N. fp_sign_low 5%N 7%N. apply extract_all.
Qed.

Lemma encode_fp_sign_funct7 fmt op rd rs1 rs2 :
  bv_extract 25 7 (encode_fp_sign fmt op rd rs1 rs2) = fp_sign_funct7 fmt.
Proof. unfold encode_fp_sign. fp_sign_high 7%N 25%N. Qed.

Lemma encode_fp_sign_funct3 fmt op rd rs1 rs2 :
  bv_extract 12 3 (encode_fp_sign fmt op rd rs1 rs2) = fp_sign_funct3 op.
Proof.
  unfold encode_fp_sign. fp_sign_low 7%N 25%N.
  fp_sign_low 5%N 20%N. fp_sign_low 5%N 15%N. fp_sign_high 3%N 12%N.
Qed.

Lemma encode_fp_sign_rs1 fmt op rd rs1 rs2 :
  bv_extract 15 5 (encode_fp_sign fmt op rd rs1 rs2) = rs1.
Proof.
  unfold encode_fp_sign. fp_sign_low 7%N 25%N. fp_sign_low 5%N 20%N. fp_sign_high 5%N 15%N.
Qed.

Lemma encode_fp_sign_rs2 fmt op rd rs1 rs2 :
  bv_extract 20 5 (encode_fp_sign fmt op rd rs1 rs2) = rs2.
Proof. unfold encode_fp_sign. fp_sign_low 7%N 25%N. fp_sign_high 5%N 20%N. Qed.

Lemma encode_fp_sign_rd fmt op rd rs1 rs2 :
  bv_extract 7 5 (encode_fp_sign fmt op rd rs1 rs2) = rd.
Proof.
  unfold encode_fp_sign. fp_sign_low 7%N 25%N.
  fp_sign_low 5%N 20%N. fp_sign_low 5%N 15%N. fp_sign_low 3%N 12%N. fp_sign_high 5%N 7%N.
Qed.

Local Lemma encode_fp_sign_funct5 fmt op rd rs1 rs2 :
  bv_extract 27 5 (encode_fp_sign fmt op rd rs1 rs2) = Z_to_bv 5 4.
Proof.
  pose proof (MemComposition.bv_extract_extract 2 5 25 7 32
    (encode_fp_sign fmt op rd rs1 rs2) ltac:(lia)) as H.
  change (bv_extract 2 5 (bv_extract 25 7 (encode_fp_sign fmt op rd rs1 rs2)) =
    bv_extract 27 5 (encode_fp_sign fmt op rd rs1 rs2)) in H.
  rewrite <- H, encode_fp_sign_funct7.
  destruct fmt; reflexivity.
Qed.

Local Lemma encode_fp_sign_fmt fmt op rd rs1 rs2 :
  bv_extract 25 2 (encode_fp_sign fmt op rd rs1 rs2) =
  Z_to_bv 2 (match fmt with Fp32 => 0 | Fp64 => 1 end).
Proof.
  pose proof (MemComposition.bv_extract_extract 0 2 25 7 32
    (encode_fp_sign fmt op rd rs1 rs2) ltac:(lia)) as H.
  change (bv_extract 0 2 (bv_extract 25 7 (encode_fp_sign fmt op rd rs1 rs2)) =
    bv_extract 25 2 (encode_fp_sign fmt op rd rs1 rs2)) in H.
  rewrite <- H, encode_fp_sign_funct7. destruct fmt; apply bv_eq; vm_compute; reflexivity.
Qed.

Lemma vm_decode_fp_sign fmt op rd rs1 rs2 :
  decode32 (encode_fp_sign fmt op rd rs1 rs2) = Some (I_FSgnj fmt op rd rs1 rs2).
Proof.
  unfold decode32. cbn beta zeta. rewrite encode_fp_sign_opcode.
  change (bv_unsigned (Z_to_bv 7 0x53)) with 0x53.
  cbn beta iota zeta.
  rewrite encode_fp_sign_fmt, encode_fp_sign_funct5, encode_fp_sign_funct3,
    encode_fp_sign_rd, encode_fp_sign_rs1, encode_fp_sign_rs2.
  destruct fmt, op; reflexivity.
Qed.

Definition scalar_fp_sign_guard (fmt : FpWidth) : ST.M bool :=
  match fmt with
  | Fp32 => Sail.haveSingleFPU tt
  | Fp64 => ST.Defs.and_boolM (Sail.haveDoubleFPU tt) (ST.returnM true)
  end.

Local Lemma scalar_fp_mstatus_fs_guard cs :
  fp_enabled cs = true ->
  @neq_vec 2 (Sail._get_Mstatus_FS (csr_mstatus cs)) ('b"00") = true.
Proof.
  unfold fp_enabled, mstatus_fs.
  intro H. apply Bool.negb_true_iff in H. apply bool_decide_eq_false in H.
  unfold neq_vec. apply Bool.negb_true_iff, eq_vec_false_iff.
  intro E. apply H. unfold Sail._get_Mstatus_FS in E.
  assert (Hs : @subrange_vec_dec 64 (csr_mstatus cs) 14 13 = bv_extract 13 2 (csr_mstatus cs)).
  { unfold subrange_vec_dec. rewrite autocast_refl. unfold to_word_idx.
    rewrite MachineWord.cast_idx_refl. reflexivity. }
  rewrite Hs in E. rewrite E. reflexivity.
Qed.

Local Lemma scalar_fp_currently_enabled_F_shape :
  Sail.currentlyEnabled ST.Ext_F =
    ST.Defs.bind (ST.Defs.read_reg SailPostlude.sail_misa_reg) (fun misa =>
      if @eq_vec 1 (Sail._get_Misa_F misa) ('b"1") then
        ST.Defs.bind (ST.Defs.read_reg fp_mstatus_reg) (fun ms =>
          if @neq_vec 2 (Sail._get_Mstatus_FS ms) ('b"00") then
            ST.Defs.bind (ST.Defs.read_reg fp_priv_reg) (fun priv =>
              if Sail.privLevel_is_virtual priv then
                ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.vsstatus)) (fun v =>
                  ST.returnM (@neq_vec 2 (Sail._get_Mstatus_FS v) ('b"00")))
              else ST.returnM true)
          else ST.returnM false)
      else ST.returnM false).
Proof.
  reflexivity.
Qed.

Local Lemma scalar_fp_currently_enabled_D_shape :
  Sail.currentlyEnabled ST.Ext_D =
    ST.Defs.bind (ST.Defs.read_reg SailPostlude.sail_misa_reg) (fun misa =>
      if @eq_vec 1 (Sail._get_Misa_D misa) ('b"1") then Sail.currentlyEnabled ST.Ext_F
      else ST.returnM false).
Proof.
  reflexivity.
Qed.

Local Lemma scalar_fp_currently_enabled_F_runs fallback s :
  @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true ->
  @neq_vec 2 (Sail._get_Mstatus_FS (ST.register_lookup fp_mstatus_reg s)) ('b"00") = true ->
  Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false ->
  exists trace, sail_run (with_registers fallback) (Sail.currentlyEnabled ST.Ext_F) s true s trace.
Proof.
  intros HF Hfs Hpriv.
  rewrite scalar_fp_currently_enabled_F_shape.
  destruct (sail_read_reg_runs fallback s SailPostlude.sail_misa_reg) as (tf & HreadF).
  destruct (sail_read_reg_runs fallback s fp_mstatus_reg) as (tfs & HreadFS).
  destruct (sail_read_reg_runs fallback s fp_priv_reg) as (tp & HreadPriv).
  eexists. eapply sail_run_bind; [exact HreadF |].
  cbn beta. rewrite HF. eapply sail_run_bind; [exact HreadFS |].
  cbn beta. rewrite Hfs. eapply sail_run_bind; [exact HreadPriv |].
  cbn beta. rewrite Hpriv. constructor.
Qed.

Lemma scalar_fp_sign_guard_runs fallback h s fmt :
  R_hart h s ->
  fp_enabled (hart_csr h) = true ->
  @eq_vec 1 (Sail._get_Misa_F (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true ->
  (fmt = Fp64 ->
    @eq_vec 1 (Sail._get_Misa_D (ST.register_lookup SailPostlude.sail_misa_reg s)) ('b"1") = true) ->
  exists trace, sail_run (with_registers fallback) (scalar_fp_sign_guard fmt) s true s trace.
Proof.
  intros Hrel Henabled HF HD.
  assert (Hfs : @neq_vec 2 (Sail._get_Mstatus_FS (ST.register_lookup fp_mstatus_reg s))
      ('b"00") = true).
  { pose proof (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel)) as Hstatus.
    unfold fp_mstatus_reg. rewrite Hstatus. now apply scalar_fp_mstatus_fs_guard. }
  assert (Hpriv : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false).
  { change (Sail.privLevel_is_virtual (ST.register_lookup SailPostlude.sail_priv_reg s) = false).
    pose proof (R_hart_privilege _ _ Hrel) as Hp. unfold R_privilege in Hp.
    rewrite Hp. destruct (hart_priv h); reflexivity. }
  destruct (scalar_fp_currently_enabled_F_runs fallback s HF Hfs Hpriv) as (tf & HrunF).
  destruct fmt.
  - change (exists trace, sail_run (with_registers fallback)
      (Sail.haveSingleFPU tt) s true s trace).
    unfold Sail.haveSingleFPU, ST.Defs.or_boolM.
    eexists. eapply sail_run_bind; [exact HrunF|constructor].
  - specialize (HD eq_refl).
    assert (HrunD : exists trace, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_D) s true s trace).
    { rewrite scalar_fp_currently_enabled_D_shape.
      destruct (sail_read_reg_runs fallback s SailPostlude.sail_misa_reg) as (td & HreadD).
      eexists. eapply sail_run_bind; [exact HreadD|].
      cbn beta. rewrite HD. exact HrunF. }
    destruct HrunD as (td & Hd).
    unfold scalar_fp_sign_guard, Sail.haveDoubleFPU, ST.Defs.and_boolM, ST.Defs.or_boolM.
    eexists. eapply sail_run_bind.
    + eapply sail_run_bind; [exact Hd|constructor].
    + constructor.
Qed.
