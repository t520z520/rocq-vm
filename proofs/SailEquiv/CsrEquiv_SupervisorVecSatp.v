(** * Supervisor vector, SATP, counteren, senvcfg, and stimecmp CSR equivalence

    Covers machine-mode [read_CSR], [write_CSR], and factored [doCSR]
    equivalence for:
    - [stvec]      (0x105)
    - [scounteren] (0x106)
    - [senvcfg]    (0x10A)
    - [stimecmp]   (0x14D)
    - [satp]       (0x180)

    Follows [CsrEquiv_SupervisorRw.v], [CsrEquiv_SepcScause.v], and
    [CsrEquiv_TrapCsrs.v] without running [vm_compute] on symbolic
    [ST.regstate]. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailWordOps XRegBridge ClockBridge SailPostlude
  MachineRegisterEquiv HartStateEquiv CsrEquiv_PlainRw CsrEquiv_Mstatus
  CsrEquiv_SupervisorRw CsrEquiv_SepcScause CsrEquiv_TrapCsrs.

Import ListNotations.
Open Scope Z_scope.

Local Instance csr_regidx_eq_dec : EqDecision ST.regidx := ST.Decidable_eq_regidx.

(** ** Addresses and registers *)

Definition sup_stvec_addr      : mword 12 := Z_to_bv 12 0x105.
Definition sup_scounteren_addr : mword 12 := Z_to_bv 12 0x106.
Definition sup_senvcfg_addr    : mword 12 := Z_to_bv 12 0x10A.
Definition sup_stimecmp_addr   : mword 12 := Z_to_bv 12 0x14D.
Definition sup_satp_addr       : mword 12 := Z_to_bv 12 0x180.

Definition sup_stvec_reg      : ST.register := ST.R_bitvector_64 ST.stvec.
Definition sup_scounteren_reg : ST.register := ST.R_bitvector_32 ST.scounteren.
Definition sup_senvcfg_reg    : ST.register := ST.R_bitvector_64 ST.senvcfg.
Definition sup_stimecmp_reg   : ST.register := ST.R_bitvector_64 ST.stimecmp.
Definition sup_satp_reg       : ST.register := ST.R_bitvector_64 ST.satp.

Local Lemma write_reg_runs fallback s (r : ST.register) (v : ST.type_of_register r) :
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.write_reg r v) s tt (ST.register_set r v s) tr.
Proof.
  eexists. econstructor; [reflexivity | constructor].
Qed.

Lemma zext64_word32_eq (w : mword 32) :
  Sail.zero_extend' 64 w = zext64 w.
Proof. reflexivity. Qed.

(** ** Exact [read_CSR] runs (Machine mode) *)

Theorem sail_read_stvec_exact fallback s
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine) :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR sup_stvec_addr) s
    (ST.register_lookup sup_stvec_reg s) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.inVirtualPrivilege tt) (fun b =>
      if b then Sail.get_vstvec tt else Sail.get_stvec tt)) s
    (ST.register_lookup sup_stvec_reg s) s tr).
  unfold Sail.inVirtualPrivilege, Sail.get_stvec.
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [t1 Hp1].
  destruct (sail_read_reg_runs fallback s sup_stvec_reg) as [t2 Hr].
  exists ((t1 ++ []) ++ t2)%list.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hp1 | cbn beta; constructor].
  - cbn beta iota zeta.
    rewrite Hpriv, CsrEquiv_SupervisorRw.privLevel_is_virtual_machine.
    exact Hr.
Qed.

Theorem sail_read_satp_exact fallback s
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine) :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR sup_satp_addr) s
    (ST.register_lookup sup_satp_reg s) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.inVirtualPrivilege tt) (fun b =>
      if b then ST.Defs.read_reg (ST.R_bitvector_64 ST.vsatp)
      else ST.Defs.read_reg sup_satp_reg)) s
    (ST.register_lookup sup_satp_reg s) s tr).
  unfold Sail.inVirtualPrivilege.
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [t1 Hp1].
  destruct (sail_read_reg_runs fallback s sup_satp_reg) as [t2 Hr].
  exists ((t1 ++ []) ++ t2)%list.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hp1 | cbn beta; constructor].
  - cbn beta iota zeta.
    rewrite Hpriv, CsrEquiv_SupervisorRw.privLevel_is_virtual_machine.
    exact Hr.
Qed.

Theorem sail_read_scounteren_exact fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR sup_scounteren_addr) s
    (zext64 (ST.register_lookup sup_scounteren_reg s)) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sup_scounteren_reg)
      (fun w => ST.returnM (Sail.zero_extend' 64 w))) s
    (zext64 (ST.register_lookup sup_scounteren_reg s)) s tr).
  destruct (sail_read_reg_runs fallback s sup_scounteren_reg) as [tr H].
  exists (tr ++ [])%list.
  eapply sail_run_bind; [exact H | cbn beta; rewrite zext64_word32_eq; constructor].
Qed.

Theorem sail_read_stimecmp_exact fallback s
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine) :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR sup_stimecmp_addr) s
    (ST.register_lookup sup_stimecmp_reg s) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.inVirtualPrivilege tt) (fun b =>
      if b then
        ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.vstimecmp))
          (fun w => ST.returnM (@subrange_vec_dec 64 w (Z.sub Sail.xlen 1) 0))
      else
        ST.Defs.bind (ST.Defs.read_reg sup_stimecmp_reg)
          (fun w => ST.returnM (@subrange_vec_dec 64 w (Z.sub Sail.xlen 1) 0)))) s
    (ST.register_lookup sup_stimecmp_reg s) s tr).
  unfold Sail.inVirtualPrivilege.
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [t1 Hp1].
  destruct (sail_read_reg_runs fallback s sup_stimecmp_reg) as [t2 Hr].
  exists ((t1 ++ []) ++ (t2 ++ []))%list.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hp1 | cbn beta; constructor].
  - cbn beta iota zeta.
    rewrite Hpriv, CsrEquiv_SupervisorRw.privLevel_is_virtual_machine.
    eapply sail_run_bind; [exact Hr | cbn beta; rewrite slice_full64_xlen; constructor].
Qed.

Theorem sail_read_senvcfg_exact fallback s (v : word64)
    (Hread : exists tr, sail_run (with_registers fallback)
      (Sail.read_senvcfg tt) s v s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR sup_senvcfg_addr) s v s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.read_senvcfg tt)
      (fun w => ST.returnM (@subrange_vec_dec 64 w (Z.sub Sail.xlen 1) 0))) s
    v s tr).
  destruct Hread as [tr H].
  exists (tr ++ [])%list.
  eapply sail_run_bind; [exact H | cbn beta; rewrite slice_full64_xlen; constructor].
Qed.

(** ** Agreement with handwritten [csr_read] (Machine mode) *)

Theorem sail_read_stvec_agrees cfg cs irqs mtime s :
  R_supervisor_csrs cs s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR sup_stvec_addr) s (csr_stvec cs) s tr /\
  csr_read cfg cs PrivM irqs mtime sup_stvec_addr = Some (csr_stvec cs).
Proof.
  intros Hrel Hpriv.
  destruct (sail_read_stvec_exact reject_effects s Hpriv) as [tr H].
  exists tr. split; [|reflexivity].
  unfold sup_stvec_reg in H. now rewrite (R_sc_stvec _ _ Hrel) in H.
Qed.

Theorem sail_read_satp_agrees cfg cs irqs mtime s :
  R_supervisor_csrs cs s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR sup_satp_addr) s (csr_satp cs) s tr /\
  csr_read cfg cs PrivM irqs mtime sup_satp_addr = Some (csr_satp cs).
Proof.
  intros Hrel Hpriv.
  destruct (sail_read_satp_exact reject_effects s Hpriv) as [tr H].
  exists tr. split; [|reflexivity].
  unfold sup_satp_reg in H. now rewrite (R_sc_satp _ _ Hrel) in H.
Qed.

Theorem sail_read_scounteren_agrees cfg cs irqs mtime s :
  R_supervisor_csrs cs s ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR sup_scounteren_addr) s (zext64 (csr_scounteren cs)) s tr /\
  csr_read cfg cs PrivM irqs mtime sup_scounteren_addr =
    Some (zext64 (csr_scounteren cs)).
Proof.
  intro Hrel.
  destruct (sail_read_scounteren_exact reject_effects s) as [tr H].
  exists tr. split; [|reflexivity].
  unfold sup_scounteren_reg in H. now rewrite (R_sc_scounteren _ _ Hrel) in H.
Qed.

Theorem sail_read_stimecmp_agrees cfg cs irqs mtime s :
  R_supervisor_csrs cs s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR sup_stimecmp_addr) s (csr_stimecmp cs) s tr /\
  csr_read cfg cs PrivM irqs mtime sup_stimecmp_addr = Some (csr_stimecmp cs).
Proof.
  intros Hrel Hpriv.
  destruct (sail_read_stimecmp_exact reject_effects s Hpriv) as [tr H].
  exists tr. split; [|reflexivity].
  unfold sup_stimecmp_reg in H. now rewrite (R_sc_stimecmp _ _ Hrel) in H.
Qed.

(** ** Exact [write_CSR] runs (Machine mode) *)

Theorem sail_write_stvec_exact fallback s (v wv : word64)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Hleg : exists tl, sail_run (with_registers fallback)
      (Sail.legalize_tvec (ST.register_lookup sup_stvec_reg s) v
        Sail.plat_stvec_direct_mode_supported 2
        Sail.plat_stvec_vectored_mode_supported
        Sail.plat_stvec_vectored_base_alignment_exp)
      s wv s tl) :
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR sup_stvec_addr v) s
    (@Values.Ok word64 unit wv)
    (ST.register_set sup_stvec_reg wv s) tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.inVirtualPrivilege tt) (fun b =>
      ST.Defs.bind (if b then Sail.set_vstvec v else Sail.set_stvec v)
        (fun w => ST.returnM (@Values.Ok word64 unit w)))) s
    (@Values.Ok word64 unit wv)
    (ST.register_set sup_stvec_reg wv s) tr).
  unfold Sail.inVirtualPrivilege, Sail.set_stvec.
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tp1 Hp1].
  destruct (sail_read_reg_runs fallback s sup_stvec_reg) as [t1 Hr1].
  destruct Hleg as [tl Hl].
  destruct (write_reg_runs fallback s sup_stvec_reg wv) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set sup_stvec_reg wv s)
    sup_stvec_reg) as [t2 Hr2].
  exists ((tp1 ++ []) ++ ((t1 ++ tl ++ tw ++ t2) ++ []))%list.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hp1 | cbn beta; constructor].
  - cbn beta iota zeta.
    rewrite Hpriv, CsrEquiv_SupervisorRw.privLevel_is_virtual_machine.
    eapply sail_run_bind.
    + eapply sail_run_bind; [exact Hr1 |].
      cbn beta. eapply sail_run_bind; [exact Hl |].
      cbn beta. eapply sail_run_bind; [exact Hw |].
      cbn beta. rewrite register_lookup_set_same in Hr2. exact Hr2.
    + cbn beta. constructor.
Qed.

Theorem sail_write_scounteren_exact fallback s (v : word64) :
  let wv := Sail.legalize_scounteren (ST.register_lookup sup_scounteren_reg s) v in
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR sup_scounteren_addr v) s
    (@Values.Ok word64 unit (zext64 wv))
    (ST.register_set sup_scounteren_reg wv s) tr.
Proof.
  intro wv.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sup_scounteren_reg) (fun w =>
      ST.Defs.bind (ST.Defs.write_reg sup_scounteren_reg
        (Sail.legalize_scounteren w v)) (fun _ =>
      ST.Defs.bind (ST.Defs.read_reg sup_scounteren_reg) (fun r =>
      ST.returnM (@Values.Ok word64 unit (Sail.zero_extend' 64 r)))))) s
    (@Values.Ok word64 unit (zext64 wv))
    (ST.register_set sup_scounteren_reg wv s) tr).
  destruct (sail_read_reg_runs fallback s sup_scounteren_reg) as [t1 Hr1].
  destruct (write_reg_runs fallback s sup_scounteren_reg wv) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set sup_scounteren_reg wv s)
    sup_scounteren_reg) as [t2 Hr2].
  exists (t1 ++ tw ++ t2 ++ [])%list.
  eapply sail_run_bind; [exact Hr1 |].
  cbn beta. eapply sail_run_bind; [exact Hw |].
  cbn beta. rewrite register_lookup_set_same in Hr2.
  eapply sail_run_bind; [exact Hr2 |].
  cbn beta. rewrite zext64_word32_eq. constructor.
Qed.

Theorem sail_write_stimecmp_exact fallback s (v : word64)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine) :
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR sup_stimecmp_addr v) s
    (@Values.Ok word64 unit v)
    (ST.register_set sup_stimecmp_reg v s) tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.inVirtualPrivilege tt) (fun b =>
      if b then
        ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.vstimecmp)) (fun w =>
          ST.Defs.bind (ST.Defs.write_reg (ST.R_bitvector_64 ST.vstimecmp)
            (update_subrange_vec_dec w (Z.sub Sail.xlen 1) 0 v)) (fun _ =>
          ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.vstimecmp)) (fun r =>
            ST.returnM (@Values.Ok word64 unit
              (@subrange_vec_dec 64 r (Z.sub Sail.xlen 1) 0)))))
      else
        ST.Defs.bind (ST.Defs.read_reg sup_stimecmp_reg) (fun w =>
          ST.Defs.bind (ST.Defs.write_reg sup_stimecmp_reg
            (update_subrange_vec_dec w (Z.sub Sail.xlen 1) 0 v)) (fun _ =>
          ST.Defs.bind (ST.Defs.read_reg sup_stimecmp_reg) (fun r =>
            ST.returnM (@Values.Ok word64 unit
              (@subrange_vec_dec 64 r (Z.sub Sail.xlen 1) 0))))))) s
    (@Values.Ok word64 unit v)
    (ST.register_set sup_stimecmp_reg v s) tr).
  unfold Sail.inVirtualPrivilege.
  assert (Hupd : update_subrange_vec_dec
      (ST.register_lookup sup_stimecmp_reg s) (Z.sub Sail.xlen 1) 0 v = v).
  { change (Z.sub Sail.xlen 1) with 63.
    unfold update_subrange_vec_dec, MachineWord.update_slice, MachineWord.slice, MachineWord.Z_idx.
    rewrite autocast_refl. unfold to_word_idx. rewrite MachineWord.cast_idx_refl.
    apply bv_eq.
    rewrite !bv_concat_unsigned. try rewrite !bv_extract_unsigned.
    cbn [Z.of_N Z.to_N Z.sub Z.add].
    unfold bv_wrap, bv_modulus. cbn [Z.of_N].
    change (2 ^ 0) with 1. rewrite !Z.mod_1_r, !Z.shiftl_0_r, !Z.lor_0_l, !Z.lor_0_r.
    all: try reflexivity; try lia. }
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tp1 Hp1].
  destruct (sail_read_reg_runs fallback s sup_stimecmp_reg) as [t1 Hr1].
  destruct (write_reg_runs fallback s sup_stimecmp_reg v) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set sup_stimecmp_reg v s)
    sup_stimecmp_reg) as [t2 Hr2].
  exists ((tp1 ++ []) ++ (t1 ++ tw ++ t2 ++ []))%list.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hp1 | cbn beta; constructor].
  - cbn beta iota zeta.
    rewrite Hpriv, CsrEquiv_SupervisorRw.privLevel_is_virtual_machine.
    eapply sail_run_bind; [exact Hr1 |].
    cbn beta. rewrite Hupd.
    eapply sail_run_bind; [exact Hw |].
    cbn beta. rewrite register_lookup_set_same in Hr2.
    eapply sail_run_bind; [exact Hr2 |].
    cbn beta. rewrite slice_full64_xlen. constructor.
Qed.

Theorem sail_write_satp_exact fallback s (v wv : word64)
    (Hpriv : ST.register_lookup sail_priv_reg s = ST.Machine)
    (Harch : exists ta, sail_run (with_registers fallback)
      (Sail.architecture ST.Supervisor) s ST.RV64 s ta)
    (Hleg : exists tl, sail_run (with_registers fallback)
      (Sail.legalize_satp ST.RV64 false (ST.register_lookup sup_satp_reg s) v)
      s wv s tl) :
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR sup_satp_addr v) s
    (@Values.Ok word64 unit wv)
    (ST.register_set sup_satp_reg wv s) tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.inVirtualPrivilege tt) (fun b =>
      if b then
        ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
          ST.Defs.bind (Sail.architecture p) (fun a =>
            ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.vsatp)) (fun w =>
              ST.Defs.bind (Sail.legalize_satp a true w v) (fun w' =>
                ST.Defs.bind (ST.Defs.write_reg (ST.R_bitvector_64 ST.vsatp) w') (fun _ =>
                  ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.vsatp)) (fun r =>
                    ST.returnM (@Values.Ok word64 unit r)))))))
      else
        ST.Defs.bind (Sail.architecture ST.Supervisor) (fun a =>
          ST.Defs.bind (ST.Defs.read_reg sup_satp_reg) (fun w =>
            ST.Defs.bind (Sail.legalize_satp a false w v) (fun w' =>
              ST.Defs.bind (ST.Defs.write_reg sup_satp_reg w') (fun _ =>
                ST.Defs.bind (ST.Defs.read_reg sup_satp_reg) (fun r =>
                  ST.returnM (@Values.Ok word64 unit r)))))))) s
    (@Values.Ok word64 unit wv)
    (ST.register_set sup_satp_reg wv s) tr).
  unfold Sail.inVirtualPrivilege.
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tp1 Hp1].
  destruct Harch as [ta Ha].
  destruct (sail_read_reg_runs fallback s sup_satp_reg) as [t1 Hr1].
  destruct Hleg as [tl Hl].
  destruct (write_reg_runs fallback s sup_satp_reg wv) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set sup_satp_reg wv s)
    sup_satp_reg) as [t2 Hr2].
  exists ((tp1 ++ []) ++ (ta ++ t1 ++ tl ++ tw ++ t2 ++ []))%list.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hp1 | cbn beta; constructor].
  - cbn beta iota zeta.
    rewrite Hpriv, CsrEquiv_SupervisorRw.privLevel_is_virtual_machine.
    eapply sail_run_bind; [exact Ha |].
    cbn beta. eapply sail_run_bind; [exact Hr1 |].
    cbn beta. eapply sail_run_bind; [exact Hl |].
    cbn beta. eapply sail_run_bind; [exact Hw |].
    cbn beta. rewrite register_lookup_set_same in Hr2.
    eapply sail_run_bind; [exact Hr2 |].
    cbn beta. constructor.
Qed.

(** ** [check_CSR_result] and factored [doCSR] for [stvec], [scounteren], [stimecmp], [satp] *)

Lemma check_CSR_sup_machine_runs fallback s addr access
    (Hchk : Sail.check_CSR addr ST.Machine access =
      ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
        (fun b => if b then ST.returnM true else ST.returnM false))
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result addr ST.Machine access)
    s (ST.CSR_Check_OK tt) s tr.
Proof.
  destruct HS as [ts Hsr].
  eexists. unfold Sail.check_CSR_result. rewrite Hchk.
  eapply sail_run_bind;
    [ eapply sail_run_bind; [exact Hsr | cbn beta iota zeta; constructor]
    | cbn beta iota zeta; constructor ].
Qed.

Lemma check_CSR_stvec_machine access :
  Sail.check_CSR sup_stvec_addr ST.Machine access =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
    (fun b => if b then ST.returnM true else ST.returnM false).
Proof. destruct access; vm_compute; reflexivity. Qed.

Lemma check_CSR_scounteren_machine access :
  Sail.check_CSR sup_scounteren_addr ST.Machine access =
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
    (fun b => if b then ST.returnM true else ST.returnM false).
Proof. destruct access; vm_compute; reflexivity. Qed.

Theorem doCSR_sup_csrrw_machine addr (reg : ST.register_bitvector_64)
    (wr : word64 -> word64 -> word64) fallback s rd (src : word64) (b : bool)
    (old : word64)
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
      (Sail.read_CSR addr) s
      (ST.register_lookup (ST.R_bitvector_64 reg) s) s tr)
    (Hwrite : forall v : word64,
      exists f tr, sail_run (with_registers fallback)
        (Sail.write_CSR addr v) s (@Values.Ok word64 unit f)
        (ST.register_set (ST.R_bitvector_64 reg) (wr old v) s) tr) :
  let old' := ST.register_lookup (ST.R_bitvector_64 reg) s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
       then sail_xwrite
         (ST.register_set (ST.R_bitvector_64 reg) (wr old src) s)
         rd (Sail.zeros' 64)
       else sail_xwrite
         (ST.register_set (ST.R_bitvector_64 reg) (wr old src) s)
         rd old') tr.
Proof.
  eapply CsrEquiv_Mstatus.doCSR_csrrw_factored_machine; eassumption.
Qed.

Theorem doCSR_sup_csrrs_machine addr (reg : ST.register_bitvector_64)
    (wr : word64 -> word64 -> word64) fallback s rd (src : word64) (z : bool)
    (old : word64)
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
      (Sail.read_CSR addr) s
      (ST.register_lookup (ST.R_bitvector_64 reg) s) s tr)
    (Hwrite : forall v : word64,
      exists f tr, sail_run (with_registers fallback)
        (Sail.write_CSR addr v) s (@Values.Ok word64 unit f)
        (ST.register_set (ST.R_bitvector_64 reg) (wr old v) s) tr) :
  let old' := ST.register_lookup (ST.R_bitvector_64 reg) s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRS
        (Sail.csr_access_type ST.CSRRS
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd old'
       else sail_xwrite
         (ST.register_set (ST.R_bitvector_64 reg) (wr old (bv_or old' src)) s)
         rd old') tr.
Proof.
  eapply CsrEquiv_Mstatus.doCSR_csrrs_factored_machine; eassumption.
Qed.

Theorem doCSR_sup_csrrc_machine addr (reg : ST.register_bitvector_64)
    (wr : word64 -> word64 -> word64) fallback s rd (src : word64) (z : bool)
    (old : word64)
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
      (Sail.read_CSR addr) s
      (ST.register_lookup (ST.R_bitvector_64 reg) s) s tr)
    (Hwrite : forall v : word64,
      exists f tr, sail_run (with_registers fallback)
        (Sail.write_CSR addr v) s (@Values.Ok word64 unit f)
        (ST.register_set (ST.R_bitvector_64 reg) (wr old v) s) tr) :
  let old' := ST.register_lookup (ST.R_bitvector_64 reg) s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR addr src (ST.Regidx rd) ST.CSRRC
        (Sail.csr_access_type ST.CSRRC
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd old'
       else sail_xwrite
         (ST.register_set (ST.R_bitvector_64 reg)
           (wr old (bv_and old' (bv_not src))) s) rd old') tr.
Proof.
  eapply CsrEquiv_Mstatus.doCSR_csrrc_factored_machine; eassumption.
Qed.
