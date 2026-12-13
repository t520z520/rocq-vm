(** * Machine trap and interrupt delegation CSR equivalence

    Covers machine-mode [read_CSR], [write_CSR], and factored [doCSR]
    equivalence for:
    - [mtvec]   (0x305)
    - [mepc]    (0x341)
    - [mcause]  (0x342)
    - [mtval]   (0x343)
    - [medeleg] (0x302)
    - [mideleg] (0x303)
    - [mie]     (0x304)

    Follows the factored [sail_run_bind] pattern of [CsrEquiv_PlainRw.v],
    [CsrEquiv_SepcScause.v], and [CsrEquiv_Mstatus.v] without running
    [vm_compute] on symbolic [ST.regstate]. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailWordOps XRegBridge ClockBridge SailPostlude
  MachineRegisterEquiv HartStateEquiv CsrEquiv_PlainRw CsrEquiv_Mstatus
  CsrEquiv_SupervisorRw CsrEquiv_SepcScause PrivEquiv_MretSret TrapEquivEntry CauseLegalizationFull.

Import ListNotations.
Open Scope Z_scope.

Local Instance csr_regidx_eq_dec : EqDecision ST.regidx := ST.Decidable_eq_regidx.

(** ** Addresses and registers *)

Definition trap_medeleg_addr : mword 12 := Z_to_bv 12 0x302.
Definition trap_mideleg_addr : mword 12 := Z_to_bv 12 0x303.
Definition trap_mie_addr     : mword 12 := Z_to_bv 12 0x304.
Definition trap_mtvec_addr   : mword 12 := Z_to_bv 12 0x305.
Definition trap_mepc_addr    : mword 12 := Z_to_bv 12 0x341.
Definition trap_mcause_addr  : mword 12 := Z_to_bv 12 0x342.
Definition trap_mtval_addr   : mword 12 := Z_to_bv 12 0x343.

Definition trap_medeleg_reg : ST.register := ST.R_bitvector_64 ST.medeleg.
Definition trap_mideleg_reg : ST.register := ST.R_bitvector_64 ST.mideleg.
Definition trap_mie_reg     : ST.register := ST.R_bitvector_64 ST.mie.
Definition trap_mtvec_reg   : ST.register := ST.R_bitvector_64 ST.mtvec.
Definition trap_mepc_reg    : ST.register := ST.R_bitvector_64 ST.mepc.
Definition trap_mcause_reg  : ST.register := ST.R_bitvector_64 ST.mcause.
Definition trap_mtval_reg   : ST.register := ST.R_bitvector_64 ST.mtval.

Lemma mtval_is_readonly_zero_false :
  Sail.mtval_is_readonly_zero tt = false.
Proof. vm_compute. reflexivity. Qed.

Lemma slice_full64_xlen (w : word64) :
  @subrange_vec_dec 64 w (Z.sub Sail.xlen 1) 0 = w.
Proof.
  change (Z.sub Sail.xlen 1) with 63.
  apply CsrEquiv_Mstatus.slice_full64.
Qed.

(** ** Exact [read_CSR] runs *)

Theorem sail_read_mtvec_exact fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR trap_mtvec_addr) s
    (ST.register_lookup trap_mtvec_reg s) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.read_reg trap_mtvec_reg) s
    (ST.register_lookup trap_mtvec_reg s) s tr).
  apply sail_read_reg_runs.
Qed.

Theorem sail_read_mcause_exact fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR trap_mcause_addr) s
    (ST.register_lookup trap_mcause_reg s) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.read_reg trap_mcause_reg) s
    (ST.register_lookup trap_mcause_reg s) s tr).
  apply sail_read_reg_runs.
Qed.

Theorem sail_read_mtval_exact fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR trap_mtval_addr) s
    (ST.register_lookup trap_mtval_reg s) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.read_reg trap_mtval_reg) s
    (ST.register_lookup trap_mtval_reg s) s tr).
  apply sail_read_reg_runs.
Qed.

Theorem sail_read_mie_exact fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR trap_mie_addr) s
    (ST.register_lookup trap_mie_reg s) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.read_reg trap_mie_reg) s
    (ST.register_lookup trap_mie_reg s) s tr).
  apply sail_read_reg_runs.
Qed.

Theorem sail_read_mideleg_exact fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR trap_mideleg_addr) s
    (ST.register_lookup trap_mideleg_reg s) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.read_reg trap_mideleg_reg) s
    (ST.register_lookup trap_mideleg_reg s) s tr).
  apply sail_read_reg_runs.
Qed.

Theorem sail_read_medeleg_exact fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR trap_medeleg_addr) s
    (ST.register_lookup trap_medeleg_reg s) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg trap_medeleg_reg)
      (fun w => ST.returnM (@subrange_vec_dec 64 w (Z.sub Sail.xlen 1) 0))) s
    (ST.register_lookup trap_medeleg_reg s) s tr).
  destruct (sail_read_reg_runs fallback s trap_medeleg_reg) as [tr H].
  exists (tr ++ [])%list.
  eapply sail_run_bind; [exact H |].
  cbn beta. rewrite slice_full64_xlen. constructor.
Qed.

Theorem sail_read_mepc_exact fallback s
    (Hal : epc_aligned (ST.register_lookup sail_misa_reg s)
                       (ST.register_lookup trap_mepc_reg s)) :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR trap_mepc_addr) s
    (ST.register_lookup trap_mepc_reg s) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (Sail.get_xepc ST.Machine) s
    (ST.register_lookup trap_mepc_reg s) s tr).
  change (Sail.get_xepc ST.Machine) with
    (ST.Defs.bind (ST.Defs.read_reg trap_mepc_reg)
      (fun v => Sail.align_pc v)).
  destruct (sail_read_reg_runs fallback s trap_mepc_reg) as [tr1 Hm].
  destruct (align_pc_noop_runs fallback s
    (ST.register_lookup trap_mepc_reg s) Hal) as [tr2 Ha].
  exists (tr1 ++ tr2)%list.
  eapply sail_run_bind; [exact Hm |].
  cbn beta. exact Ha.
Qed.

(** ** Agreement with handwritten [csr_read] *)

Theorem sail_read_mtvec_agrees cfg cs irqs mtime s :
  R_machine_csrs cs s ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR trap_mtvec_addr) s (csr_mtvec cs) s tr /\
  csr_read cfg cs PrivM irqs mtime trap_mtvec_addr = Some (csr_mtvec cs).
Proof.
  intro Hrel. destruct (sail_read_mtvec_exact reject_effects s) as [tr H].
  exists tr. split; [|reflexivity].
  unfold trap_mtvec_reg in H. now rewrite (R_mc_mtvec _ _ Hrel) in H.
Qed.

Theorem sail_read_mcause_agrees cfg cs irqs mtime s :
  R_machine_csrs cs s ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR trap_mcause_addr) s (csr_mcause cs) s tr /\
  csr_read cfg cs PrivM irqs mtime trap_mcause_addr = Some (csr_mcause cs).
Proof.
  intro Hrel. destruct (sail_read_mcause_exact reject_effects s) as [tr H].
  exists tr. split; [|reflexivity].
  unfold trap_mcause_reg in H. now rewrite (R_mc_mcause _ _ Hrel) in H.
Qed.

Theorem sail_read_mtval_agrees cfg cs irqs mtime s :
  R_machine_csrs cs s ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR trap_mtval_addr) s (csr_mtval cs) s tr /\
  csr_read cfg cs PrivM irqs mtime trap_mtval_addr = Some (csr_mtval cs).
Proof.
  intro Hrel. destruct (sail_read_mtval_exact reject_effects s) as [tr H].
  exists tr. split; [|reflexivity].
  unfold trap_mtval_reg in H. now rewrite (R_mc_mtval _ _ Hrel) in H.
Qed.

Theorem sail_read_mie_agrees cfg cs irqs mtime s :
  R_machine_csrs cs s ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR trap_mie_addr) s (csr_mie cs) s tr /\
  csr_read cfg cs PrivM irqs mtime trap_mie_addr = Some (csr_mie cs).
Proof.
  intro Hrel. destruct (sail_read_mie_exact reject_effects s) as [tr H].
  exists tr. split; [|reflexivity].
  unfold trap_mie_reg in H. now rewrite (R_mc_mie _ _ Hrel) in H.
Qed.

Theorem sail_read_mideleg_agrees cfg cs irqs mtime s :
  R_machine_csrs cs s ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR trap_mideleg_addr) s (csr_mideleg cs) s tr /\
  csr_read cfg cs PrivM irqs mtime trap_mideleg_addr = Some (csr_mideleg cs).
Proof.
  intro Hrel. destruct (sail_read_mideleg_exact reject_effects s) as [tr H].
  exists tr. split; [|reflexivity].
  unfold trap_mideleg_reg in H. now rewrite (R_mc_mideleg _ _ Hrel) in H.
Qed.

Theorem sail_read_medeleg_agrees cfg cs irqs mtime s :
  R_machine_csrs cs s ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR trap_medeleg_addr) s (csr_medeleg cs) s tr /\
  csr_read cfg cs PrivM irqs mtime trap_medeleg_addr = Some (csr_medeleg cs).
Proof.
  intro Hrel. destruct (sail_read_medeleg_exact reject_effects s) as [tr H].
  exists tr. split; [|reflexivity].
  unfold trap_medeleg_reg in H. now rewrite (R_mc_medeleg _ _ Hrel) in H.
Qed.

Theorem sail_read_mepc_agrees cfg cs irqs mtime s :
  R_machine_csrs cs s ->
  epc_aligned (csr_misa cs) (csr_mepc cs) ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR trap_mepc_addr) s (csr_mepc cs) s tr /\
  csr_read cfg cs PrivM irqs mtime trap_mepc_addr = Some (csr_mepc cs).
Proof.
  intros Hrel Hal.
  rewrite <- (R_mc_misa _ _ Hrel), <- (R_mc_mepc _ _ Hrel) in Hal.
  destruct (sail_read_mepc_exact reject_effects s Hal) as [tr H].
  exists tr. split; [|reflexivity].
  unfold trap_mepc_reg in H. now rewrite (R_mc_mepc _ _ Hrel) in H.
Qed.

(** ** Exact [write_CSR] runs *)

Local Lemma write_reg_runs fallback s (r : ST.register) (v : ST.type_of_register r) :
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.write_reg r v) s tt (ST.register_set r v s) tr.
Proof.
  eexists. econstructor; [reflexivity | constructor].
Qed.

Theorem sail_write_mtval_exact fallback s (v : word64) :
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR trap_mtval_addr v) s
    (@Values.Ok word64 unit v)
    (ST.register_set trap_mtval_reg v s) tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.write_reg trap_mtval_reg
        (if Sail.mtval_is_readonly_zero tt then Sail.zeros' 64 else v))
      (fun _ => ST.Defs.bind (ST.Defs.read_reg trap_mtval_reg)
        (fun w => ST.returnM (@Values.Ok word64 unit w)))) s
    (@Values.Ok word64 unit v)
    (ST.register_set trap_mtval_reg v s) tr).
  rewrite mtval_is_readonly_zero_false.
  destruct (write_reg_runs fallback s trap_mtval_reg v) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set trap_mtval_reg v s)
    trap_mtval_reg) as [tr Hr].
  exists (tw ++ tr ++ [])%list.
  eapply sail_run_bind; [exact Hw |].
  cbn beta. rewrite register_lookup_set_same in Hr.
  eapply sail_run_bind; [exact Hr |].
  constructor.
Qed.

Theorem sail_write_mcause_exact fallback s (v wv : word64)
    (Hleg : exists tl, sail_run (with_registers fallback)
      (Sail.legalize_cause (ST.register_lookup trap_mcause_reg s) v false)
      s wv s tl) :
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR trap_mcause_addr v) s
    (@Values.Ok word64 unit wv)
    (ST.register_set trap_mcause_reg wv s) tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg trap_mcause_reg) (fun w =>
      ST.Defs.bind (Sail.legalize_cause w v false) (fun w' =>
        ST.Defs.bind (ST.Defs.write_reg trap_mcause_reg w') (fun _ =>
          ST.Defs.bind (ST.Defs.read_reg trap_mcause_reg)
            (fun r => ST.returnM (@Values.Ok word64 unit r)))))) s
    (@Values.Ok word64 unit wv)
    (ST.register_set trap_mcause_reg wv s) tr).
  destruct (sail_read_reg_runs fallback s trap_mcause_reg) as [t1 Hr1].
  destruct Hleg as [tl Hl].
  destruct (write_reg_runs fallback s trap_mcause_reg wv) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set trap_mcause_reg wv s)
    trap_mcause_reg) as [t2 Hr2].
  exists (t1 ++ tl ++ tw ++ t2 ++ [])%list.
  eapply sail_run_bind; [exact Hr1 |].
  cbn beta. eapply sail_run_bind; [exact Hl |].
  cbn beta. eapply sail_run_bind; [exact Hw |].
  cbn beta. rewrite register_lookup_set_same in Hr2.
  eapply sail_run_bind; [exact Hr2 |].
  constructor.
Qed.

Theorem sail_write_mie_exact fallback s (v wv : word64)
    (Hleg : exists tl, sail_run (with_registers fallback)
      (Sail.legalize_mie (ST.register_lookup trap_mie_reg s) v)
      s wv s tl) :
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR trap_mie_addr v) s
    (@Values.Ok word64 unit wv)
    (ST.register_set trap_mie_reg wv s) tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg trap_mie_reg) (fun w =>
      ST.Defs.bind (Sail.legalize_mie w v) (fun w' =>
        ST.Defs.bind (ST.Defs.write_reg trap_mie_reg w') (fun _ =>
          ST.Defs.bind (ST.Defs.read_reg trap_mie_reg)
            (fun r => ST.returnM (@Values.Ok word64 unit r)))))) s
    (@Values.Ok word64 unit wv)
    (ST.register_set trap_mie_reg wv s) tr).
  destruct (sail_read_reg_runs fallback s trap_mie_reg) as [t1 Hr1].
  destruct Hleg as [tl Hl].
  destruct (write_reg_runs fallback s trap_mie_reg wv) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set trap_mie_reg wv s)
    trap_mie_reg) as [t2 Hr2].
  exists (t1 ++ tl ++ tw ++ t2 ++ [])%list.
  eapply sail_run_bind; [exact Hr1 |].
  cbn beta. eapply sail_run_bind; [exact Hl |].
  cbn beta. eapply sail_run_bind; [exact Hw |].
  cbn beta. rewrite register_lookup_set_same in Hr2.
  eapply sail_run_bind; [exact Hr2 |].
  constructor.
Qed.

Theorem sail_write_medeleg_exact fallback s (v wv : word64)
    (Hleg : exists tl, sail_run (with_registers fallback)
      (Sail.legalize_medeleg (ST.register_lookup trap_medeleg_reg s) v)
      s wv s tl) :
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR trap_medeleg_addr v) s
    (@Values.Ok word64 unit wv)
    (ST.register_set trap_medeleg_reg wv s) tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg trap_medeleg_reg) (fun w =>
      ST.Defs.bind (Sail.legalize_medeleg w v) (fun w' =>
        ST.Defs.bind (ST.Defs.write_reg trap_medeleg_reg w') (fun _ =>
          ST.Defs.bind (ST.Defs.read_reg trap_medeleg_reg)
            (fun r => ST.returnM (@Values.Ok word64 unit r)))))) s
    (@Values.Ok word64 unit wv)
    (ST.register_set trap_medeleg_reg wv s) tr).
  destruct (sail_read_reg_runs fallback s trap_medeleg_reg) as [t1 Hr1].
  destruct Hleg as [tl Hl].
  destruct (write_reg_runs fallback s trap_medeleg_reg wv) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set trap_medeleg_reg wv s)
    trap_medeleg_reg) as [t2 Hr2].
  exists (t1 ++ tl ++ tw ++ t2 ++ [])%list.
  eapply sail_run_bind; [exact Hr1 |].
  cbn beta. eapply sail_run_bind; [exact Hl |].
  cbn beta. eapply sail_run_bind; [exact Hw |].
  cbn beta. rewrite register_lookup_set_same in Hr2.
  eapply sail_run_bind; [exact Hr2 |].
  constructor.
Qed.

Theorem sail_write_mideleg_exact fallback s (v wv : word64)
    (Hleg : exists tl, sail_run (with_registers fallback)
      (Sail.legalize_mideleg (ST.register_lookup trap_mideleg_reg s) v)
      s wv s tl) :
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR trap_mideleg_addr v) s
    (@Values.Ok word64 unit wv)
    (ST.register_set trap_mideleg_reg wv s) tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg trap_mideleg_reg) (fun w =>
      ST.Defs.bind (Sail.legalize_mideleg w v) (fun w' =>
        ST.Defs.bind (ST.Defs.write_reg trap_mideleg_reg w') (fun _ =>
          ST.Defs.bind (ST.Defs.read_reg trap_mideleg_reg)
            (fun r => ST.returnM (@Values.Ok word64 unit r)))))) s
    (@Values.Ok word64 unit wv)
    (ST.register_set trap_mideleg_reg wv s) tr).
  destruct (sail_read_reg_runs fallback s trap_mideleg_reg) as [t1 Hr1].
  destruct Hleg as [tl Hl].
  destruct (write_reg_runs fallback s trap_mideleg_reg wv) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set trap_mideleg_reg wv s)
    trap_mideleg_reg) as [t2 Hr2].
  exists (t1 ++ tl ++ tw ++ t2 ++ [])%list.
  eapply sail_run_bind; [exact Hr1 |].
  cbn beta. eapply sail_run_bind; [exact Hl |].
  cbn beta. eapply sail_run_bind; [exact Hw |].
  cbn beta. rewrite register_lookup_set_same in Hr2.
  eapply sail_run_bind; [exact Hr2 |].
  constructor.
Qed.

Theorem sail_write_mtvec_exact fallback s (v wv : word64)
    (Hleg : exists tl, sail_run (with_registers fallback)
      (Sail.legalize_tvec (ST.register_lookup trap_mtvec_reg s) v
        Sail.plat_mtvec_direct_mode_supported
        Sail.plat_mtvec_direct_base_alignment_exp
        Sail.plat_mtvec_vectored_mode_supported
        Sail.plat_mtvec_vectored_base_alignment_exp)
      s wv s tl) :
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR trap_mtvec_addr v) s
    (@Values.Ok word64 unit wv)
    (ST.register_set trap_mtvec_reg wv s) tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.set_mtvec v)
      (fun w => ST.returnM (@Values.Ok word64 unit w))) s
    (@Values.Ok word64 unit wv)
    (ST.register_set trap_mtvec_reg wv s) tr).
  unfold Sail.set_mtvec.
  destruct (sail_read_reg_runs fallback s trap_mtvec_reg) as [t1 Hr1].
  destruct Hleg as [tl Hl].
  destruct (write_reg_runs fallback s trap_mtvec_reg wv) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set trap_mtvec_reg wv s)
    trap_mtvec_reg) as [t2 Hr2].
  exists (((t1 ++ tl ++ tw ++ t2) ++ [])%list).
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hr1 |].
    cbn beta. eapply sail_run_bind; [exact Hl |].
    cbn beta. eapply sail_run_bind; [exact Hw |].
    cbn beta. rewrite register_lookup_set_same in Hr2.
    exact Hr2.
  - cbn beta. constructor.
Qed.

Theorem sail_write_mepc_exact fallback s (v : word64) :
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR trap_mepc_addr v) s
    (@Values.Ok word64 unit (legalize_epc v))
    (ST.register_set trap_mepc_reg (legalize_epc v) s) tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.set_xepc ST.Machine v)
      (fun w => ST.returnM (@Values.Ok word64 unit w))) s
    (@Values.Ok word64 unit (legalize_epc v))
    (ST.register_set trap_mepc_reg (legalize_epc v) s) tr).
  change (Sail.set_xepc ST.Machine v) with
    (ST.Defs.bind (Sail.legalize_xepc v) (fun target =>
      ST.Defs.bind (ST.Defs.write_reg trap_mepc_reg target)
        (fun _ => ST.returnM target))).
  rewrite sail_legalize_xepc_agrees, bind_returnM_m.
  destruct (write_reg_runs fallback s trap_mepc_reg (legalize_epc v)) as [tw Hw].
  exists ((tw ++ []) ++ [])%list.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hw | cbn beta iota zeta; constructor].
  - cbn beta iota zeta. constructor.
Qed.

(** ** [check_CSR_result] lemmas *)

Lemma check_CSR_mtvec_machine_read :
  Sail.check_CSR_result trap_mtvec_addr ST.Machine ST.CSRRead =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_mtvec_machine_write :
  Sail.check_CSR_result trap_mtvec_addr ST.Machine ST.CSRWrite =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_mtvec_machine_rw :
  Sail.check_CSR_result trap_mtvec_addr ST.Machine ST.CSRReadWrite =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_mepc_machine_read :
  Sail.check_CSR_result trap_mepc_addr ST.Machine ST.CSRRead =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_mepc_machine_write :
  Sail.check_CSR_result trap_mepc_addr ST.Machine ST.CSRWrite =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_mepc_machine_rw :
  Sail.check_CSR_result trap_mepc_addr ST.Machine ST.CSRReadWrite =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_mcause_machine_read :
  Sail.check_CSR_result trap_mcause_addr ST.Machine ST.CSRRead =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_mcause_machine_write :
  Sail.check_CSR_result trap_mcause_addr ST.Machine ST.CSRWrite =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_mcause_machine_rw :
  Sail.check_CSR_result trap_mcause_addr ST.Machine ST.CSRReadWrite =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_mtval_machine_read :
  Sail.check_CSR_result trap_mtval_addr ST.Machine ST.CSRRead =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_mtval_machine_write :
  Sail.check_CSR_result trap_mtval_addr ST.Machine ST.CSRWrite =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_mtval_machine_rw :
  Sail.check_CSR_result trap_mtval_addr ST.Machine ST.CSRReadWrite =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_mie_machine_read :
  Sail.check_CSR_result trap_mie_addr ST.Machine ST.CSRRead =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_mie_machine_write :
  Sail.check_CSR_result trap_mie_addr ST.Machine ST.CSRWrite =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_mie_machine_rw :
  Sail.check_CSR_result trap_mie_addr ST.Machine ST.CSRReadWrite =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_result_trap_always_ok_runs fallback s addr access
    (Hret : Sail.check_CSR_result addr ST.Machine access =
      ST.returnM (ST.CSR_Check_OK tt)) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result addr ST.Machine access)
    s (ST.CSR_Check_OK tt) s tr.
Proof.
  exists []. rewrite Hret. constructor.
Qed.

Lemma check_CSR_medeleg_machine_runs fallback s access
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result trap_medeleg_addr ST.Machine access)
    s (ST.CSR_Check_OK tt) s tr.
Proof.
  destruct HS as [ts Hsr].
  assert (H : Sail.check_CSR trap_medeleg_addr ST.Machine access =
    ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
      (fun b => if b then ST.returnM true else ST.returnM false)).
  { destruct access; vm_compute; reflexivity. }
  eexists. unfold Sail.check_CSR_result. rewrite H.
  eapply sail_run_bind;
    [ eapply sail_run_bind; [exact Hsr | cbn beta iota zeta; constructor]
    | cbn beta iota zeta; constructor ].
Qed.

Lemma check_CSR_mideleg_machine_runs fallback s access
    (HS : exists tr, sail_run (with_registers fallback)
      (Sail.currentlyEnabled ST.Ext_S) s true s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.check_CSR_result trap_mideleg_addr ST.Machine access)
    s (ST.CSR_Check_OK tt) s tr.
Proof.
  destruct HS as [ts Hsr].
  assert (H : Sail.check_CSR trap_mideleg_addr ST.Machine access =
    ST.Defs.bind (Sail.currentlyEnabled ST.Ext_S)
      (fun b => if b then ST.returnM true else ST.returnM false)).
  { destruct access; vm_compute; reflexivity. }
  eexists. unfold Sail.check_CSR_result. rewrite H.
  eapply sail_run_bind;
    [ eapply sail_run_bind; [exact Hsr | cbn beta iota zeta; constructor]
    | cbn beta iota zeta; constructor ].
Qed.

(** ** Generic [doCSR] dispatch for machine trap/delegation CSRs *)

Theorem doCSR_trap_csrrw_machine addr (reg : ST.register_bitvector_64)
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

Theorem doCSR_trap_csrrs_machine addr (reg : ST.register_bitvector_64)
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

Theorem doCSR_trap_csrrc_machine addr (reg : ST.register_bitvector_64)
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

Theorem sail_write_mcause_full_word_agrees fallback s cs cs' v :
  R_machine_csrs cs s ->
  csr_write cs PrivM trap_mcause_addr v = Some cs' ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR trap_mcause_addr v) s
    (@Values.Ok word64 unit (csr_mcause cs'))
    (ST.register_set trap_mcause_reg (csr_mcause cs') s) tr.
Proof.
  intros Hrel Hwrite.
  assert (Hvalue : csr_mcause cs' = legalize_cause_rva20s64 (csr_mcause cs) v false).
  { inversion Hwrite. reflexivity. }
  apply sail_write_mcause_exact.
  rewrite (legalize_cause_rva20s64_agrees _ _ false).
  change (ST.register_lookup trap_mcause_reg s) with
    (ST.register_lookup (ST.R_bitvector_64 ST.mcause) s).
  rewrite (R_mc_mcause _ _ Hrel), <- Hvalue.
  exists nil. constructor.
Qed.

Theorem sail_write_scause_full_word_agrees fallback s cs cs' v :
  R_supervisor_csrs cs s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  csr_write cs PrivM plain_scause_addr v = Some cs' ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR plain_scause_addr v) s
    (@Values.Ok word64 unit (csr_scause cs'))
    (ST.register_set plain_scause_reg (csr_scause cs') s) tr.
Proof.
  intros Hrel Hpriv Hwrite.
  apply sail_write_scause_legalized; [exact Hpriv |].
  rewrite legalize_cause_rva20s64_agrees.
  change (ST.register_lookup plain_scause_reg s) with
    (ST.register_lookup (ST.R_bitvector_64 ST.scause) s).
  rewrite (R_sc_scause _ _ Hrel), (csr_write_scause_value _ _ _ Hwrite).
  reflexivity.
Qed.
