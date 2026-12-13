(** * [mstatus] / masked [sstatus] CSR equivalence

    This file is the [mstatus] (0x300) and masked-[sstatus] (0x100)
    counterpart of [CsrEquiv_PlainRw.v] and [CsrEquiv_SupervisorRw.v].

    The Concrete Sail read/write bodies are reduced without evaluating a
    symbolic [ST.regstate].  In particular:

    - [read_CSR] on [mstatus] is [read_mstatus] followed by the full-width
      slice; [read_mstatus] only clears [SDT] because [Ext_Ssdbltrp] is
      disabled in this export.
    - [read_CSR] on [sstatus] in machine mode reads the raw [mstatus]
      register and applies Sail's [lower_mstatus] view.
    - Write runs take the concrete Sail legalisation run for the old/new
      [mstatus] value as an explicit premise.  This is the same style as the
      successful access-check premises in [CsrEquiv_SupervisorRw.v]; the
      premise is discharged for a caller by supplying the real Sail
      [legalize_mstatus] / [legalize_sstatus] computation.

    The public agreement theorems relate the Sail endpoints to the
    handwritten [csr_read] / [csr_write] of [src/ISA/CSR.v].  The view
    premises on [mstatus_sync_sd] and [lower_mstatus] are stated explicitly
    rather than hidden in an axiom. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailWordOps XRegBridge ClockBridge SailPostlude
  CsrEquiv_PlainRw MachineRegisterEquiv HartStateEquiv.

Import ListNotations.
Open Scope Z_scope.

Local Instance csr_regidx_eq_dec : EqDecision ST.regidx := ST.Decidable_eq_regidx.
Local Instance csr_access_eq_dec : EqDecision ST.CSRAccessType :=
  ST.Decidable_eq_CSRAccessType.

(** ** Addresses and registers *)

Definition mstatus_addr : mword 12 := Z_to_bv 12 0x300.
Definition sstatus_addr : mword 12 := Z_to_bv 12 0x100.
Definition mstatus_reg : ST.register := ST.R_bitvector_64 ST.mstatus.

Definition mstatus_read_val (m : mword 64) : mword 64 :=
  MachineWord.update_slice m 24 (Z_to_bv 1 0).

(** The exact [lower_mstatus m false] value in this export.  It is the
    masked view with Sail's field order, starting from zero. *)
Definition sstatus_lower_val (m : mword 64) : mword 64 :=
  MachineWord.update_slice
    (MachineWord.update_slice
      (MachineWord.update_slice
        (MachineWord.update_slice
          (MachineWord.update_slice
            (MachineWord.update_slice
              (MachineWord.update_slice
                (MachineWord.update_slice
                  (MachineWord.update_slice
                    (MachineWord.update_slice
                      (MachineWord.update_slice
                        (MachineWord.update_slice (MachineWord.zeros 64)
                          63 (Sail._get_Mstatus_SD m))
                        32 (Sail._get_Mstatus_UXL m))
                      24 (Z_to_bv 1 0))
                    23 (Sail._get_Mstatus_SPELP m))
                  19 (Sail._get_Mstatus_MXR m))
                18 (Sail._get_Mstatus_SUM m))
              15 (Sail._get_Mstatus_XS m))
            13 (Sail._get_Mstatus_FS m))
          9 (Sail._get_Mstatus_VS m))
        8 (Sail._get_Mstatus_SPP m))
      5 (Sail._get_Mstatus_SPIE m))
    1 (Sail._get_Mstatus_SIE m).

(** ** Small register/run helpers *)

Lemma sail_write_reg_runs fallback s r v :
  exists tr, sail_run (with_registers fallback) (ST.Defs.write_reg r v)
    s tt (ST.register_set r v s) tr.
Proof.
  eexists. eapply run_sail_sound with (fuel := 2%nat).
  cbn [run_sail with_registers ST.Defs.write_reg ST.Interface.iMon_bind
       ST.Defs.returnm ST.returnM].
  reflexivity.
Qed.

Lemma slice_full64 (v : mword 64) : @subrange_vec_dec 64 v 63 0 = v.
Proof.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx, MachineWord.slice.
  rewrite MachineWord.cast_idx_refl.
  apply bv_eq. rewrite bv_extract_0_unsigned.
  apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Lemma priv_virtual_machine : Sail.privLevel_is_virtual ST.Machine = false.
Proof. vm_compute. reflexivity. Qed.

(** ** [read_mstatus] and the [sstatus] view *)

Lemma sail_read_mstatus_inner_exact fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_mstatus tt) s
    (mstatus_read_val (ST.register_lookup mstatus_reg s)) s tr.
Proof.
  assert (Hssd : Sail.currentlyEnabled ST.Ext_Ssdbltrp = ST.returnM false)
    by (vm_compute; reflexivity).
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg mstatus_reg)
      (fun w => ST.returnM (mstatus_read_val w))) s
    (mstatus_read_val (ST.register_lookup mstatus_reg s)) s tr).
  destruct (sail_read_reg_runs fallback s mstatus_reg) as [tr1 Hr].
  exists (tr1 ++ [])%list.
  eapply sail_run_bind; [exact Hr |].
  cbn beta iota zeta. constructor.
Qed.

Lemma sail_lower_mstatus_exact fallback s (m : word64) :
  exists tr, sail_run (with_registers fallback)
    (Sail.lower_mstatus m false) s (sstatus_lower_val m) s tr.
Proof.
  unfold Sail.lower_mstatus.
  assert (Hssd : Sail.currentlyEnabled ST.Ext_Ssdbltrp = ST.returnM false)
    by (vm_compute; reflexivity).
  rewrite Hssd.
  cbn beta iota zeta.
  eexists. constructor.
Qed.

Lemma sail_read_reg_mstatus_then_lower_exact fallback s :
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg mstatus_reg)
      (fun w => Sail.lower_mstatus w false)) s
    (sstatus_lower_val (ST.register_lookup mstatus_reg s)) s tr.
Proof.
  destruct (sail_read_reg_runs fallback s mstatus_reg) as [tr1 Hm].
  destruct (sail_lower_mstatus_exact fallback s
    (ST.register_lookup mstatus_reg s)) as [tr2 Hl].
  exists (tr1 ++ tr2)%list.
  eapply sail_run_bind; [exact Hm |].
  cbn beta iota zeta. exact Hl.
Qed.

(** ** Exact Sail [read_CSR] runs *)

Theorem sail_read_mstatus_exact fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR mstatus_addr) s
    (@subrange_vec_dec 64
      (mstatus_read_val (ST.register_lookup mstatus_reg s)) 63 0) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.read_mstatus tt)
      (fun w => ST.returnM (@subrange_vec_dec 64 w 63 0))) s
    (@subrange_vec_dec 64
      (mstatus_read_val (ST.register_lookup mstatus_reg s)) 63 0) s tr).
  destruct (sail_read_mstatus_inner_exact fallback s) as [tr1 Hr].
  exists (tr1 ++ [])%list.
  eapply sail_run_bind; [exact Hr |].
  cbn beta iota zeta. constructor.
Qed.

Lemma sail_sstatus_read_branch_exact fallback s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      if Sail.privLevel_is_virtual p then
        ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.vsstatus))
          (fun w => Sail.lower_mstatus w true)
      else
        ST.Defs.bind (ST.Defs.read_reg mstatus_reg)
          (fun w => Sail.lower_mstatus w false)))
    s (sstatus_lower_val (ST.register_lookup mstatus_reg s)) s tr.
Proof.
  intro Hpriv.
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp].
  destruct (sail_read_reg_mstatus_then_lower_exact fallback s) as [tr2 Hml].
  exists (tr1 ++ tr2)%list.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv, priv_virtual_machine.
  cbn beta iota zeta. exact Hml.
Qed.

Theorem sail_read_sstatus_exact fallback s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR sstatus_addr) s
    (@subrange_vec_dec 64
      (sstatus_lower_val (ST.register_lookup mstatus_reg s)) 63 0) s tr.
Proof.
  intro Hpriv.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind
      (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
        if Sail.privLevel_is_virtual p then
          ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.vsstatus))
            (fun w => Sail.lower_mstatus w true)
        else
          ST.Defs.bind (ST.Defs.read_reg mstatus_reg)
            (fun w => Sail.lower_mstatus w false)))
      (fun w => ST.returnM (@subrange_vec_dec 64 w 63 0)))
    s (@subrange_vec_dec 64
      (sstatus_lower_val (ST.register_lookup mstatus_reg s)) 63 0) s tr).
  destruct (sail_sstatus_read_branch_exact fallback s Hpriv) as [trb Hb].
  exists (trb ++ [])%list.
  eapply sail_run_bind; [exact Hb |].
  cbn beta iota zeta. constructor.
Qed.

(** ** Exact Sail [write_CSR] runs *)

Theorem sail_write_mstatus_exact fallback s v c :
  (exists tr, sail_run (with_registers fallback)
    (Sail.legalize_mstatus (ST.register_lookup mstatus_reg s) v) s c s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR mstatus_addr v) s
    (@Values.Ok word64 unit (mstatus_read_val c))
    (ST.register_set mstatus_reg c s) tr.
Proof.
  intro Hlegal.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg mstatus_reg) (fun old =>
      ST.Defs.bind (Sail.legalize_mstatus old v) (fun c' =>
        ST.Defs.bind0 (ST.Defs.write_reg mstatus_reg c')
          (ST.Defs.bind (Sail.read_mstatus tt)
            (fun w => ST.returnM (@Values.Ok word64 unit w))))))
    s (@Values.Ok word64 unit (mstatus_read_val c))
    (ST.register_set mstatus_reg c s) tr).
  destruct (sail_read_reg_runs fallback s mstatus_reg) as [tr1 Hr].
  destruct Hlegal as [tr2 Hl].
  destruct (sail_write_reg_runs fallback s mstatus_reg c) as [tr3 Hw].
  destruct (sail_read_mstatus_inner_exact fallback
    (ST.register_set mstatus_reg c s)) as [tr4 Hd].
  exists (tr1 ++ tr2 ++ tr3 ++ tr4 ++ [])%list.
  eapply sail_run_bind; [exact Hr |].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hl |].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta.
  rewrite register_lookup_set_same in Hd.
  eapply sail_run_bind; [exact Hd |].
  cbn beta iota zeta. constructor.
Qed.

Theorem sail_write_sstatus_exact fallback s v c :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.legalize_sstatus (ST.register_lookup mstatus_reg s) v false)
    s c s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR sstatus_addr v) s
    (@Values.Ok word64 unit
      (@subrange_vec_dec 64 (sstatus_lower_val c) 63 0))
    (ST.register_set mstatus_reg c s) tr.
Proof.
  intros Hpriv Hlegal.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      if Sail.privLevel_is_virtual p then
        ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.vsstatus))
          (fun old => ST.Defs.bind (Sail.legalize_sstatus old v true)
            (fun c' => ST.Defs.bind0
              (ST.Defs.write_reg (ST.R_bitvector_64 ST.vsstatus) c')
              (ST.Defs.bind
                (ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.vsstatus))
                   (fun w => Sail.lower_mstatus w true))
                (fun w => ST.returnM
                  (@Values.Ok word64 unit (@subrange_vec_dec 64 w 63 0))))))
      else
        ST.Defs.bind (ST.Defs.read_reg mstatus_reg) (fun old =>
          ST.Defs.bind (Sail.legalize_sstatus old v false) (fun c' =>
            ST.Defs.bind0 (ST.Defs.write_reg mstatus_reg c')
              (ST.Defs.bind
                (ST.Defs.bind (ST.Defs.read_reg mstatus_reg)
                  (fun w => Sail.lower_mstatus w false))
                (fun w => ST.returnM
                  (@Values.Ok word64 unit (@subrange_vec_dec 64 w 63 0))))))))
    s (@Values.Ok word64 unit
      (@subrange_vec_dec 64 (sstatus_lower_val c) 63 0))
    (ST.register_set mstatus_reg c s) tr).
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp].
  destruct (sail_read_reg_runs fallback s mstatus_reg) as [tr2 Ho].
  destruct Hlegal as [tr3 Hl].
  destruct (sail_write_reg_runs fallback s mstatus_reg c) as [tr4 Hw].
  destruct (sail_read_reg_mstatus_then_lower_exact fallback
    (ST.register_set mstatus_reg c s)) as [tr5 Hr].
  exists (tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5 ++ [])%list.
  eapply sail_run_bind; [exact Hp |].
  cbn beta iota zeta. rewrite Hpriv, priv_virtual_machine.
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Ho |].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hl |].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta.
  rewrite register_lookup_set_same in Hr.
  eapply sail_run_bind; [exact Hr |].
  cbn beta iota zeta. constructor.
Qed.

(** ** Agreement with the handwritten [csr_read] *)

Lemma csr_read_mstatus_machine cfg cs irqs mtime :
  csr_read cfg cs PrivM irqs mtime mstatus_addr =
  Some (mstatus_sync_sd (csr_mstatus cs)).
Proof. unfold csr_read. cbn. reflexivity. Qed.

Lemma csr_read_sstatus_machine cfg cs irqs mtime :
  csr_read cfg cs PrivM irqs mtime sstatus_addr = Some (get_sstatus cs).
Proof. unfold csr_read. cbn. reflexivity. Qed.

Theorem sail_read_mstatus_agrees cfg cs irqs mtime s :
  R_machine_csrs cs s ->
  mstatus_read_val (csr_mstatus cs) = mstatus_sync_sd (csr_mstatus cs) ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR mstatus_addr) s
    (mstatus_sync_sd (csr_mstatus cs)) s tr /\
  csr_read cfg cs PrivM irqs mtime mstatus_addr =
    Some (mstatus_sync_sd (csr_mstatus cs)).
Proof.
  intros Hrel Hval.
  destruct (sail_read_mstatus_exact reject_effects s) as [tr Hrun].
  exists tr. split; [|apply csr_read_mstatus_machine].
  unfold mstatus_reg in Hrun.
  rewrite (R_mc_mstatus _ _ Hrel) in Hrun.
  rewrite Hval in Hrun.
  rewrite slice_full64 in Hrun.
  exact Hrun.
Qed.

Theorem sail_read_sstatus_agrees cfg cs irqs mtime s :
  R_machine_csrs cs s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  sstatus_lower_val (csr_mstatus cs) = get_sstatus cs ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR sstatus_addr) s (get_sstatus cs) s tr /\
  csr_read cfg cs PrivM irqs mtime sstatus_addr = Some (get_sstatus cs).
Proof.
  intros Hrel Hpriv Hview.
  destruct (sail_read_sstatus_exact reject_effects s Hpriv) as [tr Hrun].
  exists tr. split; [|apply csr_read_sstatus_machine].
  unfold mstatus_reg in Hrun.
  rewrite (R_mc_mstatus _ _ Hrel) in Hrun.
  rewrite Hview in Hrun.
  rewrite slice_full64 in Hrun.
  exact Hrun.
Qed.

(** ** Agreement with the handwritten [csr_write] *)

Theorem sail_write_mstatus_agrees s cs cs' v :
  R_machine_csrs cs s ->
  csr_write cs PrivM mstatus_addr v = Some cs' ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.legalize_mstatus (ST.register_lookup mstatus_reg s) v) s
    (csr_mstatus cs') s tr) ->
  exists tr,
    sail_run (with_registers reject_effects)
      (Sail.write_CSR mstatus_addr v) s
      (@Values.Ok word64 unit (mstatus_read_val (csr_mstatus cs')))
      (ST.register_set mstatus_reg (csr_mstatus cs') s) tr /\
    ST.register_lookup mstatus_reg
      (ST.register_set mstatus_reg (csr_mstatus cs') s) = csr_mstatus cs'.
Proof.
  intros Hrel Hwrite Hlegal.
  destruct (sail_write_mstatus_exact reject_effects s v
    (csr_mstatus cs') Hlegal) as [tr Hrun].
  exists tr. split; [exact Hrun |].
  apply register_lookup_set_same.
Qed.

Theorem sail_write_sstatus_agrees s cs cs' v :
  R_machine_csrs cs s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  csr_write cs PrivM sstatus_addr v = Some cs' ->
  (exists tr, sail_run (with_registers reject_effects)
    (Sail.legalize_sstatus (ST.register_lookup mstatus_reg s) v false) s
    (csr_mstatus cs') s tr) ->
  exists tr,
    sail_run (with_registers reject_effects)
      (Sail.write_CSR sstatus_addr v) s
      (@Values.Ok word64 unit
        (@subrange_vec_dec 64 (sstatus_lower_val (csr_mstatus cs')) 63 0))
      (ST.register_set mstatus_reg (csr_mstatus cs') s) tr /\
    ST.register_lookup mstatus_reg
      (ST.register_set mstatus_reg (csr_mstatus cs') s) = csr_mstatus cs'.
Proof.
  intros Hrel Hpriv Hwrite Hlegal.
  destruct (sail_write_sstatus_exact reject_effects s v
    (csr_mstatus cs') Hpriv Hlegal) as [tr Hrun].
  exists tr. split; [exact Hrun |].
  apply register_lookup_set_same.
Qed.

(** ** Branches which [doCSR] special-cases *)

Lemma eq_vec_mstatus_344 :
  @eq_vec 12 mstatus_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "344" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma eq_vec_mstatus_144 :
  @eq_vec 12 mstatus_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "144" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma eq_vec_sstatus_344 :
  @eq_vec 12 sstatus_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "344" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma eq_vec_sstatus_144 :
  @eq_vec 12 sstatus_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "144" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

(** ** Factored [doCSR] cores

    [wr old v] is the value actually installed by the write of [v].  For
    [mstatus] it is [legalize_mstatus old v]; for [sstatus] it is
    [legalize_sstatus old v false]. *)

Theorem doCSR_mstatus_write_core addr (reg : ST.register_bitvector_64)
    (wr : word64 -> word64 -> word64) fallback s rd op (src : word64) old
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (H344 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "344" 0)) = false)
    (H144 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "144" 0)) = false)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hwrite : forall v : word64,
      exists f tr, sail_run (with_registers fallback)
        (Sail.write_CSR addr v) s (@Values.Ok word64 unit f)
        (ST.register_set (ST.R_bitvector_64 reg) (wr old v) s) tr) :
  let wv := csr_write_val op (Sail.zeros' 64) src in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR addr src (ST.Regidx rd) op ST.CSRWrite)
      s Sail.RETIRE_SUCCESS
      (sail_xwrite
        (ST.register_set (ST.R_bitvector_64 reg) (wr old wv) s)
        rd (Sail.zeros' 64)) tr.
Proof.
  intros wv.
  destruct (Hcheck ST.CSRWrite) as [trc Hc].
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
  destruct (Hwrite wv) as [f [trw Hw]].
  destruct (sail_wX_bits_runs fallback
    (ST.register_set (ST.R_bitvector_64 reg) (wr old wv) s) rd
    (Sail.zeros' 64)) as [trx Hx].
  exists (tr1 ++ trc ++ tr2 ++ trw ++ trx ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv.
  eapply sail_run_bind; [exact Hc |].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp2 |].
  cbn beta iota zeta. rewrite Hpriv.
  rewrite ext_check_CSR_true, sail_not_true.
  cbn beta iota zeta.
  rewrite H344, H144.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  rewrite generic_neq_csrwrite_self, generic_eq_csrwrite_csrread.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hx |].
  constructor.
Qed.

Theorem doCSR_mstatus_readwrite_core addr (reg : ST.register_bitvector_64)
    (wr : word64 -> word64 -> word64) fallback s rd op (src rdv : word64) (old : word64)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (H344 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "344" 0)) = false)
    (H144 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "144" 0)) = false)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hread : exists tr, sail_run (with_registers fallback)
      (Sail.read_CSR addr) s rdv s tr)
    (Hwrite : forall v : word64,
      exists f tr, sail_run (with_registers fallback)
        (Sail.write_CSR addr v) s (@Values.Ok word64 unit f)
        (ST.register_set (ST.R_bitvector_64 reg) (wr old v) s) tr) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR addr src (ST.Regidx rd) op ST.CSRReadWrite)
      s Sail.RETIRE_SUCCESS
      (sail_xwrite
        (ST.register_set (ST.R_bitvector_64 reg)
          (wr old (csr_write_val op rdv src)) s) rd rdv) tr.
Proof.
  destruct op.
  - (* CSRRW *)
    destruct (Hcheck ST.CSRReadWrite) as [trc Hc].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
    destruct Hread as [trr Hr].
    destruct (Hwrite src) as [f [trw Hw]].
    destruct (sail_wX_bits_runs fallback
      (ST.register_set (ST.R_bitvector_64 reg) (wr old src) s) rd rdv)
      as [trx Hx].
    exists (tr1 ++ trc ++ tr2 ++ trr ++ trw ++ trx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp1 |].
    cbn beta iota zeta. rewrite Hpriv.
    eapply sail_run_bind; [exact Hc |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hp2 |].
    cbn beta iota zeta. rewrite Hpriv.
    rewrite ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta.
    rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    cbn [csr_write_val].
    eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hx |].
    constructor.
  - (* CSRRS *)
    destruct (Hcheck ST.CSRReadWrite) as [trc Hc].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
    destruct Hread as [trr Hr].
    destruct (Hwrite (@or_vec 64 rdv src)) as [f [trw Hw]].
    destruct (sail_wX_bits_runs fallback
      (ST.register_set (ST.R_bitvector_64 reg) (wr old (@or_vec 64 rdv src)) s)
      rd rdv) as [trx Hx].
    exists (tr1 ++ trc ++ tr2 ++ trr ++ trw ++ trx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp1 |].
    cbn beta iota zeta. rewrite Hpriv.
    eapply sail_run_bind; [exact Hc |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hp2 |].
    cbn beta iota zeta. rewrite Hpriv.
    rewrite ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta.
    rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    cbn [csr_write_val].
    eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hx |].
    constructor.
  - (* CSRRC *)
    destruct (Hcheck ST.CSRReadWrite) as [trc Hc].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
    destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
    destruct Hread as [trr Hr].
    destruct (Hwrite (@and_vec 64 rdv (@not_vec 64 src))) as [f [trw Hw]].
    destruct (sail_wX_bits_runs fallback
      (ST.register_set (ST.R_bitvector_64 reg)
        (wr old (@and_vec 64 rdv (@not_vec 64 src))) s) rd rdv) as [trx Hx].
    exists (tr1 ++ trc ++ tr2 ++ trr ++ trw ++ trx ++ [])%list.
    unfold Sail.doCSR.
    eapply sail_run_bind; [exact Hp1 |].
    cbn beta iota zeta. rewrite Hpriv.
    eapply sail_run_bind; [exact Hc |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hp2 |].
    cbn beta iota zeta. rewrite Hpriv.
    rewrite ext_check_CSR_true, sail_not_true.
    cbn beta iota zeta.
    rewrite H344, H144.
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hr |].
    cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
    cbn [csr_write_val].
    eapply sail_run_bind; [exact Hw |].
    cbn beta iota zeta.
    eapply sail_run_bind; [exact Hx |].
    constructor.
Qed.

Theorem doCSR_mstatus_read_core addr (reg : ST.register_bitvector_64)
    (wr : word64 -> word64 -> word64) fallback s rd op (src rdv : word64) (old : word64)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (H344 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "344" 0)) = false)
    (H144 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "144" 0)) = false)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hread : exists tr, sail_run (with_registers fallback)
      (Sail.read_CSR addr) s rdv s tr) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR addr src (ST.Regidx rd) op ST.CSRRead)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd rdv) tr.
Proof.
  destruct (Hcheck ST.CSRRead) as [trc Hc].
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
  destruct Hread as [trr Hr].
  destruct (sail_wX_bits_runs fallback s rd rdv) as [trw Hw].
  exists (tr1 ++ trc ++ tr2 ++ trr ++ trw ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv.
  eapply sail_run_bind; [exact Hc |].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp2 |].
  cbn beta iota zeta. rewrite Hpriv.
  rewrite ext_check_CSR_true, sail_not_true.
  cbn beta iota zeta.
  rewrite H344, H144.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hr |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |].
  constructor.
Qed.

(** ** CSRRW / CSRRS / CSRRC over a factored mstatus-style CSR *)

Definition sstatus_write_val (old v : word64) : word64 :=
  mstatus_sync_sd (bv_masked_write old v sstatus_write_mask).

Theorem doCSR_csrrw_factored_machine addr (reg : ST.register_bitvector_64)
    (wr : word64 -> word64 -> word64) fallback s rd (src : word64) (b : bool)
    old rdv
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (H344 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "344" 0)) = false)
    (H144 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "144" 0)) = false)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hread : exists tr, sail_run (with_registers fallback)
      (Sail.read_CSR addr) s rdv s tr)
    (Hwrite : forall v : word64,
      exists f tr, sail_run (with_registers fallback)
        (Sail.write_CSR addr v) s (@Values.Ok word64 unit f)
        (ST.register_set (ST.R_bitvector_64 reg) (wr old v) s) tr) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
       then sail_xwrite
         (ST.register_set (ST.R_bitvector_64 reg) (wr old src) s) rd
         (Sail.zeros' 64)
       else sail_xwrite
         (ST.register_set (ST.R_bitvector_64 reg) (wr old src) s) rd rdv) tr.
Proof.
  destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg) eqn:Hz.
  - cbn [Sail.csr_access_type].
    destruct (doCSR_mstatus_write_core addr reg wr fallback s rd ST.CSRRW src old
      Hpriv H344 H144 Hcheck Hwrite) as [tr H].
    exists tr. cbn [csr_write_val]. exact H.
  - cbn [Sail.csr_access_type].
    destruct (doCSR_mstatus_readwrite_core addr reg wr fallback s rd ST.CSRRW
      src rdv old Hpriv H344 H144 Hcheck Hread Hwrite) as [tr H].
    exists tr. cbn [csr_write_val]. exact H.
Qed.

Theorem doCSR_csrrs_factored_machine addr (reg : ST.register_bitvector_64)
    (wr : word64 -> word64 -> word64) fallback s rd (src : word64) (z : bool)
    old rdv
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (H344 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "344" 0)) = false)
    (H144 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "144" 0)) = false)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hread : exists tr, sail_run (with_registers fallback)
      (Sail.read_CSR addr) s rdv s tr)
    (Hwrite : forall v : word64,
      exists f tr, sail_run (with_registers fallback)
        (Sail.write_CSR addr v) s (@Values.Ok word64 unit f)
        (ST.register_set (ST.R_bitvector_64 reg) (wr old v) s) tr) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRS
        (Sail.csr_access_type ST.CSRRS
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd rdv
       else sail_xwrite
         (ST.register_set (ST.R_bitvector_64 reg) (wr old (bv_or rdv src)) s)
         rd rdv) tr.
Proof.
  destruct z.
  - assert (Hacc : Sail.csr_access_type ST.CSRRS
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true = ST.CSRRead)
      by reflexivity.
    rewrite Hacc.
    destruct (doCSR_mstatus_read_core addr reg wr fallback s rd ST.CSRRS src
      rdv old Hpriv H344 H144 Hcheck Hread) as [tr H].
    exact (ex_intro _ tr H).
  - assert (Hacc : Sail.csr_access_type ST.CSRRS
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false =
        ST.CSRReadWrite) by reflexivity.
    rewrite Hacc.
    destruct (doCSR_mstatus_readwrite_core addr reg wr fallback s rd ST.CSRRS
      src rdv old Hpriv H344 H144 Hcheck Hread Hwrite) as [tr H].
    exists tr. cbn [csr_write_val]. exact H.
Qed.

Theorem doCSR_csrrc_factored_machine addr (reg : ST.register_bitvector_64)
    (wr : word64 -> word64 -> word64) fallback s rd (src : word64) (z : bool)
    old rdv
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (H344 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "344" 0)) = false)
    (H144 : @eq_vec 12 addr
      (MachineWord.N_to_word (MachineWord.Z_idx 12)
        (HexString.Raw.to_N "144" 0)) = false)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hread : exists tr, sail_run (with_registers fallback)
      (Sail.read_CSR addr) s rdv s tr)
    (Hwrite : forall v : word64,
      exists f tr, sail_run (with_registers fallback)
        (Sail.write_CSR addr v) s (@Values.Ok word64 unit f)
        (ST.register_set (ST.R_bitvector_64 reg) (wr old v) s) tr) :
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRC
        (Sail.csr_access_type ST.CSRRC
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd rdv
       else sail_xwrite
         (ST.register_set (ST.R_bitvector_64 reg)
           (wr old (bv_and rdv (bv_not src))) s) rd rdv) tr.
Proof.
  destruct z.
  - assert (Hacc : Sail.csr_access_type ST.CSRRC
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true = ST.CSRRead)
      by reflexivity.
    rewrite Hacc.
    destruct (doCSR_mstatus_read_core addr reg wr fallback s rd ST.CSRRC src
      rdv old Hpriv H344 H144 Hcheck Hread) as [tr H].
    exact (ex_intro _ tr H).
  - assert (Hacc : Sail.csr_access_type ST.CSRRC
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false =
        ST.CSRReadWrite) by reflexivity.
    rewrite Hacc.
    destruct (doCSR_mstatus_readwrite_core addr reg wr fallback s rd ST.CSRRC
      src rdv old Hpriv H344 H144 Hcheck Hread Hwrite) as [tr H].
    exists tr. cbn [csr_write_val]. exact H.
Qed.

(** ** Instantiations for [mstatus] *)

Corollary doCSR_csrrw_mstatus_machine fallback s rd (src : word64) (b : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result mstatus_addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hlegal : forall v : word64,
      exists tr, sail_run (with_registers fallback)
        (Sail.legalize_mstatus (ST.register_lookup mstatus_reg s) v) s
        (legalize_mstatus (ST.register_lookup mstatus_reg s) v) s tr) :
  let old := ST.register_lookup mstatus_reg s in
  let rdv := @subrange_vec_dec 64 (mstatus_read_val old) 63 0 in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR mstatus_addr src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
       then sail_xwrite
         (ST.register_set mstatus_reg (legalize_mstatus old src) s) rd
         (Sail.zeros' 64)
       else sail_xwrite
         (ST.register_set mstatus_reg (legalize_mstatus old src) s) rd rdv) tr.
Proof.
  intros old rdv.
  apply (doCSR_csrrw_factored_machine mstatus_addr ST.mstatus
    legalize_mstatus fallback s rd src b old rdv Hpriv
    eq_vec_mstatus_344 eq_vec_mstatus_144 Hcheck
    (sail_read_mstatus_exact fallback s)).
  intro v.
  destruct (Hlegal v) as [tv Hv].
  change (sail_run (with_registers fallback)
    (Sail.legalize_mstatus (ST.register_lookup mstatus_reg s) v) s
    (legalize_mstatus old v) s tv) in Hv.
  destruct (sail_write_mstatus_exact fallback s v
    (legalize_mstatus old v) (ex_intro _ tv Hv)) as [tw Hw].
  exists (mstatus_read_val (legalize_mstatus old v)), tw.
  exact Hw.
Qed.

Corollary doCSR_csrrs_mstatus_machine fallback s rd (src : word64) (z : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result mstatus_addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hlegal : forall v : word64,
      exists tr, sail_run (with_registers fallback)
        (Sail.legalize_mstatus (ST.register_lookup mstatus_reg s) v) s
        (legalize_mstatus (ST.register_lookup mstatus_reg s) v) s tr) :
  let old := ST.register_lookup mstatus_reg s in
  let rdv := @subrange_vec_dec 64 (mstatus_read_val old) 63 0 in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR mstatus_addr src (ST.Regidx rd) ST.CSRRS
        (Sail.csr_access_type ST.CSRRS
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd rdv
       else sail_xwrite
         (ST.register_set mstatus_reg (legalize_mstatus old (bv_or rdv src)) s)
         rd rdv) tr.
Proof.
  intros old rdv.
  apply (doCSR_csrrs_factored_machine mstatus_addr ST.mstatus
    legalize_mstatus fallback s rd src z old rdv Hpriv
    eq_vec_mstatus_344 eq_vec_mstatus_144 Hcheck
    (sail_read_mstatus_exact fallback s)).
  intro v.
  destruct (Hlegal v) as [tv Hv].
  change (sail_run (with_registers fallback)
    (Sail.legalize_mstatus (ST.register_lookup mstatus_reg s) v) s
    (legalize_mstatus old v) s tv) in Hv.
  destruct (sail_write_mstatus_exact fallback s v
    (legalize_mstatus old v) (ex_intro _ tv Hv)) as [tw Hw].
  exists (mstatus_read_val (legalize_mstatus old v)), tw.
  exact Hw.
Qed.

Corollary doCSR_csrrc_mstatus_machine fallback s rd (src : word64) (z : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result mstatus_addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hlegal : forall v : word64,
      exists tr, sail_run (with_registers fallback)
        (Sail.legalize_mstatus (ST.register_lookup mstatus_reg s) v) s
        (legalize_mstatus (ST.register_lookup mstatus_reg s) v) s tr) :
  let old := ST.register_lookup mstatus_reg s in
  let rdv := @subrange_vec_dec 64 (mstatus_read_val old) 63 0 in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR mstatus_addr src (ST.Regidx rd) ST.CSRRC
        (Sail.csr_access_type ST.CSRRC
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd rdv
       else sail_xwrite
         (ST.register_set mstatus_reg
           (legalize_mstatus old (bv_and rdv (bv_not src))) s) rd rdv) tr.
Proof.
  intros old rdv.
  apply (doCSR_csrrc_factored_machine mstatus_addr ST.mstatus
    legalize_mstatus fallback s rd src z old rdv Hpriv
    eq_vec_mstatus_344 eq_vec_mstatus_144 Hcheck
    (sail_read_mstatus_exact fallback s)).
  intro v.
  destruct (Hlegal v) as [tv Hv].
  change (sail_run (with_registers fallback)
    (Sail.legalize_mstatus (ST.register_lookup mstatus_reg s) v) s
    (legalize_mstatus old v) s tv) in Hv.
  destruct (sail_write_mstatus_exact fallback s v
    (legalize_mstatus old v) (ex_intro _ tv Hv)) as [tw Hw].
  exists (mstatus_read_val (legalize_mstatus old v)), tw.
  exact Hw.
Qed.

(** ** Instantiations for the masked [sstatus] view *)

Corollary doCSR_csrrw_sstatus_machine fallback s rd (src : word64) (b : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result sstatus_addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hlegal : forall v : word64,
      exists tr, sail_run (with_registers fallback)
        (Sail.legalize_sstatus (ST.register_lookup mstatus_reg s) v false) s
        (sstatus_write_val (ST.register_lookup mstatus_reg s) v) s tr) :
  let old := ST.register_lookup mstatus_reg s in
  let rdv := @subrange_vec_dec 64 (sstatus_lower_val old) 63 0 in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR sstatus_addr src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
       then sail_xwrite
         (ST.register_set mstatus_reg (sstatus_write_val old src) s) rd
         (Sail.zeros' 64)
       else sail_xwrite
         (ST.register_set mstatus_reg (sstatus_write_val old src) s) rd rdv) tr.
Proof.
  intros old rdv.
  apply (doCSR_csrrw_factored_machine sstatus_addr ST.mstatus
    sstatus_write_val fallback s rd src b old rdv Hpriv
    eq_vec_sstatus_344 eq_vec_sstatus_144 Hcheck
    (sail_read_sstatus_exact fallback s Hpriv)).
  intro v.
  destruct (Hlegal v) as [tv Hv].
  change (sail_run (with_registers fallback)
    (Sail.legalize_sstatus (ST.register_lookup mstatus_reg s) v false) s
    (sstatus_write_val old v) s tv) in Hv.
  destruct (sail_write_sstatus_exact fallback s v
    (sstatus_write_val old v) Hpriv (ex_intro _ tv Hv)) as [tw Hw].
  exists (@subrange_vec_dec 64 (sstatus_lower_val (sstatus_write_val old v)) 63 0), tw.
  exact Hw.
Qed.

Corollary doCSR_csrrs_sstatus_machine fallback s rd (src : word64) (z : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result sstatus_addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hlegal : forall v : word64,
      exists tr, sail_run (with_registers fallback)
        (Sail.legalize_sstatus (ST.register_lookup mstatus_reg s) v false) s
        (sstatus_write_val (ST.register_lookup mstatus_reg s) v) s tr) :
  let old := ST.register_lookup mstatus_reg s in
  let rdv := @subrange_vec_dec 64 (sstatus_lower_val old) 63 0 in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR sstatus_addr src (ST.Regidx rd) ST.CSRRS
        (Sail.csr_access_type ST.CSRRS
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd rdv
       else sail_xwrite
         (ST.register_set mstatus_reg (sstatus_write_val old (bv_or rdv src)) s)
         rd rdv) tr.
Proof.
  intros old rdv.
  apply (doCSR_csrrs_factored_machine sstatus_addr ST.mstatus
    sstatus_write_val fallback s rd src z old rdv Hpriv
    eq_vec_sstatus_344 eq_vec_sstatus_144 Hcheck
    (sail_read_sstatus_exact fallback s Hpriv)).
  intro v.
  destruct (Hlegal v) as [tv Hv].
  change (sail_run (with_registers fallback)
    (Sail.legalize_sstatus (ST.register_lookup mstatus_reg s) v false) s
    (sstatus_write_val old v) s tv) in Hv.
  destruct (sail_write_sstatus_exact fallback s v
    (sstatus_write_val old v) Hpriv (ex_intro _ tv Hv)) as [tw Hw].
  exists (@subrange_vec_dec 64 (sstatus_lower_val (sstatus_write_val old v)) 63 0), tw.
  exact Hw.
Qed.

Corollary doCSR_csrrc_sstatus_machine fallback s rd (src : word64) (z : bool)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Hcheck : forall access : ST.CSRAccessType,
      exists tr, sail_run (with_registers fallback)
        (Sail.check_CSR_result sstatus_addr ST.Machine access)
        s (ST.CSR_Check_OK tt) s tr)
    (Hlegal : forall v : word64,
      exists tr, sail_run (with_registers fallback)
        (Sail.legalize_sstatus (ST.register_lookup mstatus_reg s) v false) s
        (sstatus_write_val (ST.register_lookup mstatus_reg s) v) s tr) :
  let old := ST.register_lookup mstatus_reg s in
  let rdv := @subrange_vec_dec 64 (sstatus_lower_val old) 63 0 in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR sstatus_addr src (ST.Regidx rd) ST.CSRRC
        (Sail.csr_access_type ST.CSRRC
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd rdv
       else sail_xwrite
         (ST.register_set mstatus_reg
           (sstatus_write_val old (bv_and rdv (bv_not src))) s) rd rdv) tr.
Proof.
  intros old rdv.
  apply (doCSR_csrrc_factored_machine sstatus_addr ST.mstatus
    sstatus_write_val fallback s rd src z old rdv Hpriv
    eq_vec_sstatus_344 eq_vec_sstatus_144 Hcheck
    (sail_read_sstatus_exact fallback s Hpriv)).
  intro v.
  destruct (Hlegal v) as [tv Hv].
  change (sail_run (with_registers fallback)
    (Sail.legalize_sstatus (ST.register_lookup mstatus_reg s) v false) s
    (sstatus_write_val old v) s tv) in Hv.
  destruct (sail_write_sstatus_exact fallback s v
    (sstatus_write_val old v) Hpriv (ex_intro _ tv Hv)) as [tw Hw].
  exists (@subrange_vec_dec 64 (sstatus_lower_val (sstatus_write_val old v)) 63 0), tw.
  exact Hw.
Qed.
