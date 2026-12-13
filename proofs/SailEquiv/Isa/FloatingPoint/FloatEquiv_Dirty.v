From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import FloatOps Hart CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv SailPostlude
  FloatEquiv_Freg.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Open Scope Z_scope.

Lemma hsSdbl : Sail.hartSupports ST.Ext_Ssdbltrp = ST.returnM false.
Proof. unfold Sail.hartSupports, Sail._rec_hartSupports. cbn. reflexivity. Qed.

Lemma curSdbl : Sail.currentlyEnabled ST.Ext_Ssdbltrp = ST.returnM false.
Proof.
  unfold Sail.currentlyEnabled, Sail._rec_currentlyEnabled.
  cbn [Sail._rec_currentlyEnabled].
  rewrite hsSdbl. unfold ST.Defs.and_boolM. cbn. reflexivity.
Qed.

Definition fp_fcsr_reg : ST.register := ST.R_bitvector_32 ST.fcsr.
Definition fp_mstatus_reg : ST.register := ST.R_bitvector_64 ST.mstatus.
Definition fp_priv_reg : ST.register := ST.R_Privilege ST.cur_privilege.

Definition fp_dirty_fd (s : ST.regstate) : ST.regstate :=
  let ms := ST.register_lookup fp_mstatus_reg s in
  let ms1 := @update_subrange_vec_dec 64 ms 14 13 (Sail.extStatus_map_forwards ST.Dirty) in
  let s1 := ST.register_set fp_mstatus_reg ms1 s in
  let ms2 := @update_subrange_vec_dec 64 ms1 (64 - 1) (64 - 1) ('b"1") in
  ST.register_set fp_mstatus_reg ms2 s1.

Lemma fp_read_mstatus_runs fallback s :
  exists v tr, sail_run (with_registers fallback) (Sail.read_mstatus tt) s v s tr.
Proof.
  unfold Sail.read_mstatus.
  rewrite curSdbl.
  destruct (sail_read_reg_runs fallback s fp_mstatus_reg) as [tr Hread].
  exists (Sail._update_Mstatus_SDT (ST.register_lookup fp_mstatus_reg s) ('b"0")),
    (tr ++ [])%list.
  eapply sail_run_bind; [exact Hread |].
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.and_boolM ST.Defs.returnm ST.returnM].
  constructor.
Qed.

Lemma fp_return_runs0 fallback s {A} (v : A) :
  sail_run (with_registers fallback) (ST.returnM v) s v s [].
Proof. constructor. Qed.

Lemma fp_csr_name_mstatus_eq :
  Sail.csr_name_map_backwards "mstatus" = ST.returnM (Z_to_bv 12 768).
Proof. vm_compute. reflexivity. Qed.

Lemma fp_csr_name_mstatush_eq :
  Sail.csr_name_map_backwards "mstatush" = ST.returnM (Z_to_bv 12 784).
Proof. vm_compute. reflexivity. Qed.

Lemma fp_csr_name_fflags_eq :
  Sail.csr_name_map_backwards "fflags" = ST.returnM (Z_to_bv 12 1).
Proof. vm_compute. reflexivity. Qed.

Lemma fp_csr_name_fcsr_eq :
  Sail.csr_name_map_backwards "fcsr" = ST.returnM (Z_to_bv 12 3).
Proof. vm_compute. reflexivity. Qed.

Lemma fp_csr_name_mstatus_runs0 fallback s :
  sail_run (with_registers fallback) (Sail.csr_name_map_backwards "mstatus")
    s (Z_to_bv 12 768) s [].
Proof. rewrite fp_csr_name_mstatus_eq. apply fp_return_runs0. Qed.

Lemma fp_csr_name_mstatush_runs0 fallback s :
  sail_run (with_registers fallback) (Sail.csr_name_map_backwards "mstatush")
    s (Z_to_bv 12 784) s [].
Proof. rewrite fp_csr_name_mstatush_eq. apply fp_return_runs0. Qed.

Lemma fp_csr_name_fflags_runs0 fallback s :
  sail_run (with_registers fallback) (Sail.csr_name_map_backwards "fflags")
    s (Z_to_bv 12 1) s [].
Proof. rewrite fp_csr_name_fflags_eq. apply fp_return_runs0. Qed.

Lemma fp_csr_name_fcsr_runs0 fallback s :
  sail_run (with_registers fallback) (Sail.csr_name_map_backwards "fcsr")
    s (Z_to_bv 12 3) s [].
Proof. rewrite fp_csr_name_fcsr_eq. apply fp_return_runs0. Qed.

Lemma fp_sail_run_bind0 {S A} (handler : effect_handler_on S)
    (m : ST.M unit) (n : ST.M A) s sm r s2 tm tr2 :
  sail_run handler m s tt sm tm ->
  sail_run handler n sm r s2 tr2 ->
  sail_run handler (ST.Defs.bind0 m n) s r s2 (tm ++ tr2)%list.
Proof.
  intros H1 H2. unfold ST.Defs.bind0.
  eapply sail_run_bind; eassumption.
Qed.

Lemma fp_dirty_fd_runs fallback s
    (Hvirt : Sail.privLevel_is_virtual
      (ST.register_lookup fp_priv_reg s) = false) :
  exists tr, sail_run (with_registers fallback) (Sail.dirty_fd_context tt)
    s tt (fp_dirty_fd s) tr.
Proof.
  unfold Sail.dirty_fd_context, fp_dirty_fd.
  rewrite hsF.
  cbn [ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind ST.Defs.assert_exp'
       ST.Defs.assert_exp ST.Defs.returnm ST.returnM ST.not negb].
  set (ms := ST.register_lookup fp_mstatus_reg s).
  set (ms1 := @update_subrange_vec_dec 64 ms 14 13 (Sail.extStatus_map_forwards ST.Dirty)).
  set (s1 := ST.register_set fp_mstatus_reg ms1 s).
  set (ms2 := @update_subrange_vec_dec 64 ms1 (64 - 1) (64 - 1) ('b"1")).
  set (s2 := ST.register_set fp_mstatus_reg ms2 s1).
  destruct (sail_read_reg_runs fallback s fp_mstatus_reg) as [t1 H1].
  destruct (fp_write_reg_runs fallback s fp_mstatus_reg ms1) as [t2 H2].
  destruct (sail_read_reg_runs fallback s1 fp_mstatus_reg) as [t3 H3].
  destruct (fp_write_reg_runs fallback s1 fp_mstatus_reg ms2) as [t4 H4].
  destruct (fp_read_mstatus_runs fallback s2) as [w5 [t5 H5]].
  destruct (sail_read_reg_runs fallback s2 fp_priv_reg) as [t6 H6].
  assert (Hvirt2 : Sail.privLevel_is_virtual
    (ST.register_lookup fp_priv_reg s2) = false).
  { unfold s2, s1.
    rewrite !(register_lookup_set_other fp_mstatus_reg fp_priv_reg) by reflexivity.
    exact Hvirt. }
  eexists.
  eapply sail_run_bind; [exact H1 |].
  cbn beta.
  eapply sail_run_bind.
  - eapply fp_sail_run_bind0; [exact H2 | exact H3].
  - cbn beta.
    eapply sail_run_bind.
    + eapply fp_sail_run_bind0.
      * unfold s1.
        rewrite (register_lookup_set_same fp_mstatus_reg ms1 s).
        exact H4.
      * exact (fp_csr_name_mstatus_runs0 fallback s2).
    + cbn beta.
      eapply sail_run_bind.
      * exact (fp_csr_name_mstatush_runs0 fallback s2).
      * cbn beta.
        cbn [ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
        eapply sail_run_bind.
        -- exact H5.
        -- cbn beta.
           eapply sail_run_bind.
           ++ unfold Sail.inVirtualPrivilege.
              eapply sail_run_bind.
              ** exact H6.
              ** cbn beta. rewrite Hvirt2.
                 cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
                 constructor.
           ++ cbn beta.
              cbn [ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind
                   ST.Defs.returnm ST.returnM].
              constructor.
Qed.

Definition fp_get_fflags (v : mword 32) : mword 5 := @subrange_vec_dec 32 v 4 0.
Definition fp_set_fflags (v : mword 32) (x : mword 5) : mword 32 :=
  @update_subrange_vec_dec 32 v 4 0 x.

Definition fp_accrue_fflags (s : ST.regstate) (fl : mword 5) : ST.regstate :=
  let fcsr := ST.register_lookup fp_fcsr_reg s in
  let old := fp_get_fflags fcsr in
  let new := @or_vec 5 old fl in
  let s1 := ST.register_set fp_fcsr_reg (fp_set_fflags fcsr new) s in
  if @neq_vec 5 old new then fp_dirty_fd s1 else s1.

Lemma fp_accrue_tail_runs fallback s :
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg fp_fcsr_reg) (fun _ =>
      ST.Defs.bind (Sail.csr_name_map_backwards "fcsr") (fun w5 =>
        ST.Defs.bind (ST.Defs.read_reg fp_fcsr_reg) (fun w6 =>
          ST.returnM (Sail.csr_write_callback w5 (Sail.zero_extend' 64 w6))))))
    s tt s tr.
Proof.
  destruct (sail_read_reg_runs fallback s fp_fcsr_reg) as [t4 H4].
  destruct (sail_read_reg_runs fallback s fp_fcsr_reg) as [t5 H5].
  eexists.
  eapply sail_run_bind; [exact H4 |].
  cbn beta.
  eapply sail_run_bind.
  - exact (fp_csr_name_fcsr_runs0 fallback s).
  - cbn beta.
    eapply sail_run_bind; [exact H5 |].
    cbn beta.
    cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM
         Sail.csr_write_callback].
    constructor.
Qed.

Lemma fp_accrue_fflags_runs fallback s fl
    (Hvirt : Sail.privLevel_is_virtual
      (ST.register_lookup fp_priv_reg s) = false) :
  exists tr, sail_run (with_registers fallback) (Sail.accrue_fflags fl)
    s tt (fp_accrue_fflags s fl) tr.
Proof.
  unfold Sail.accrue_fflags, fp_accrue_fflags.
  cbn [ST.Defs.bind ST.Defs.bind0 ST.Interface.iMon_bind ST.Defs.returnm ST.returnM
       Sail.fflags_dirty_policy].
  unfold fp_get_fflags, fp_set_fflags, Sail._get_Fcsr_FFLAGS, Sail._update_Fcsr_FFLAGS.
  set (cs := ST.register_lookup fp_fcsr_reg s).
  set (s1 := ST.register_set fp_fcsr_reg
    (@update_subrange_vec_dec 32 cs 4 0
       (@or_vec 5 (@subrange_vec_dec 32 cs 4 0) fl)) s).
  assert (Hvirt1 : Sail.privLevel_is_virtual
    (ST.register_lookup fp_priv_reg s1) = false).
  { unfold s1.
    rewrite (register_lookup_set_other fp_fcsr_reg fp_priv_reg) by reflexivity.
    exact Hvirt. }
  destruct (sail_read_reg_runs fallback s fp_fcsr_reg) as [t0 H0].
  destruct (sail_read_reg_runs fallback s fp_fcsr_reg) as [t1 H1].
  destruct (sail_read_reg_runs fallback s fp_fcsr_reg) as [t2 H2].
  destruct (fp_write_reg_runs fallback s fp_fcsr_reg
    (@update_subrange_vec_dec 32 cs 4 0
       (@or_vec 5 (@subrange_vec_dec 32 cs 4 0) fl))) as [t3 H3].
  subst cs.
  destruct (@neq_vec 5
    (@subrange_vec_dec 32 (ST.register_lookup fp_fcsr_reg s) 4 0)
    (@or_vec 5 (@subrange_vec_dec 32 (ST.register_lookup fp_fcsr_reg s) 4 0) fl))
    eqn:Edirty.
  - destruct (fp_dirty_fd_runs fallback s1 Hvirt1) as [td Hd].
    destruct (fp_accrue_tail_runs fallback (fp_dirty_fd s1)) as [tt Ht].
    eexists.
    eapply sail_run_bind; [exact H0 |].
    cbn beta.
    eapply sail_run_bind; [exact H1 |].
    cbn beta.
    eapply sail_run_bind; [exact H2 |].
    cbn beta.
    eapply sail_run_bind.
    + eapply fp_sail_run_bind0.
      * eapply fp_sail_run_bind0.
        -- exact H3.
        -- rewrite Edirty.
           cbn [ST.Defs.bind0 ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
           exact Hd.
      * exact (fp_csr_name_fflags_runs0 fallback (fp_dirty_fd s1)).
    + cbn beta. exact Ht.
  - destruct (fp_accrue_tail_runs fallback s1) as [tt Ht].
    eexists.
    eapply sail_run_bind; [exact H0 |].
    cbn beta.
    eapply sail_run_bind; [exact H1 |].
    cbn beta.
    eapply sail_run_bind; [exact H2 |].
    cbn beta.
    eapply sail_run_bind.
    + eapply fp_sail_run_bind0.
      * eapply fp_sail_run_bind0.
        -- exact H3.
        -- rewrite Edirty.
           cbn [ST.Defs.bind0 ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
           constructor.
      * exact (fp_csr_name_fflags_runs0 fallback s1).
    + cbn beta. exact Ht.
Qed.

Lemma fp_wF_bits_runs fallback s r v
    (Hvirt : Sail.privLevel_is_virtual (ST.register_lookup fp_priv_reg s) = false) :
  exists tr, sail_run (with_registers fallback) (Sail.wF_bits (ST.Fregidx r) v)
    s tt (fp_dirty_fd (fp_write_freg s r v)) tr.
Proof.
  rewrite wF_bits_shape.
  destruct (fp_write_reg_runs fallback s (ST.R_bitvector_64 (sail_freg r)) v) as [t1 H1].
  assert (Hvirt' : Sail.privLevel_is_virtual
    (ST.register_lookup fp_priv_reg (fp_write_freg s r v)) = false).
  { rewrite fp_priv_write_freg. exact Hvirt. }
  destruct (fp_dirty_fd_runs fallback (fp_write_freg s r v) Hvirt') as [t2 H2].
  eexists. eapply sail_run_bind; [exact H1 | exact H2].
Qed.
