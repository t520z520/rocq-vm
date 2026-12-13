(** * General CSR equivalence for plain read-write CSRs

    This file extends the mcountinhibit-specific development by relating
    Sail's [read_CSR], [write_CSR] and [doCSR] to the handwritten
    [csr_read] / [csr_write] (see [src/ISA/CSR.v]) for a clean family of
    plain CSRs: mscratch, sscratch, mepc, sepc, mcause, scause, mtval and
    stval.

    The machine-mode [doCSR] body is proved exact for mscratch for all six
    CSR operations (CSRRW/CSRRS/CSRRC and their immediate forms). *)

From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailWordOps Bitfield XRegBridge PCBridge
  ClockBridge CounterCsrWrite CsrExecCore HartStateEquiv SailPostlude
  ExecEquiv_Jump SailIrqUpdate MachineRegisterEquiv.

Import ListNotations.
Open Scope Z_scope.

Local Instance csr_regidx_eq_dec : EqDecision ST.regidx := ST.Decidable_eq_regidx.
Local Instance csr_access_eq_dec : EqDecision ST.CSRAccessType :=
  ST.Decidable_eq_CSRAccessType.

Lemma sail_run_bind0 {S B} (handle : effect_handler_on S)
    (m : ST.M unit) (n : ST.M B) s s1 tr1 r s2 tr2 :
  sail_run handle m s tt s1 tr1 ->
  sail_run handle n s1 r s2 tr2 ->
  sail_run handle (ST.Defs.bind0 m n) s r s2 (tr1 ++ tr2).
Proof.
  intros Hm Hn. unfold ST.Defs.bind0.
  exact (@sail_run_bind S unit B handle m (fun _ => n)
    s tt s1 tr1 r s2 tr2 Hm Hn).
Qed.

Lemma bind0_as_bind {A E : Type} (m : ST.Defs.monad E unit)
    (n : ST.Defs.monad E A) :
  ST.Defs.bind0 m n = ST.Defs.bind m (fun _ => n).
Proof. reflexivity. Qed.

Lemma bind_returnM_m {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

Definition plain_mscratch_addr : mword 12 := Z_to_bv 12 0x340.
Definition plain_mscratch_reg : ST.register := ST.R_bitvector_64 ST.mscratch.

Theorem sail_read_mscratch_exact fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR plain_mscratch_addr) s
    (ST.register_lookup plain_mscratch_reg s) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg plain_mscratch_reg)
      (fun v => ST.returnM v)) s
      (ST.register_lookup plain_mscratch_reg s) s tr).
  destruct (sail_read_reg_runs fallback s plain_mscratch_reg) as [tr H].
  exists (tr ++ []). eapply sail_run_bind; [exact H |]. constructor.
Qed.

Lemma eq_vec_mscratch_344 :
  @eq_vec 12 plain_mscratch_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "344" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma eq_vec_mscratch_144 :
  @eq_vec 12 plain_mscratch_addr
    (MachineWord.N_to_word (MachineWord.Z_idx 12)
       (HexString.Raw.to_N "144" 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma generic_neq_csrwrite_self :
  @Instances.generic_neq ST.CSRAccessType ST.CSRWrite ST.CSRWrite
    ST.Decidable_eq_CSRAccessType = false.
Proof. vm_compute. reflexivity. Qed.

Lemma generic_eq_csrwrite_csrread :
  @Instances.generic_eq ST.CSRAccessType ST.CSRWrite ST.CSRRead
    ST.Decidable_eq_CSRAccessType = false.
Proof. vm_compute. reflexivity. Qed.

Lemma ext_check_CSR_true (csr : mword 12) (p : ST.Privilege)
    (access : ST.CSRAccessType) :
  Sail.ext_check_CSR csr p access = true.
Proof. reflexivity. Qed.

Lemma sail_not_true : ST.not true = false.
Proof. reflexivity. Qed.

Lemma check_CSR_result_mscratch_machine_read :
  Sail.check_CSR_result plain_mscratch_addr ST.Machine ST.CSRRead =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_result_mscratch_machine_write :
  Sail.check_CSR_result plain_mscratch_addr ST.Machine ST.CSRWrite =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Lemma check_CSR_result_mscratch_machine_rw :
  Sail.check_CSR_result plain_mscratch_addr ST.Machine ST.CSRReadWrite =
  ST.returnM (ST.CSR_Check_OK tt).
Proof. vm_compute. reflexivity. Qed.

Definition write_mscratch_state (s : ST.regstate) (v : word64) : ST.regstate :=
  ST.register_set plain_mscratch_reg v s.

Definition csr_write_val (op : ST.csrop) (old src : word64) : word64 :=
  match op with
  | ST.CSRRW => src
  | ST.CSRRS => bv_or old src
  | ST.CSRRC => bv_and old (bv_not src)
  end.

Theorem sail_write_mscratch_exact fallback s (v : word64) :
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR plain_mscratch_addr v) s
    (@Values.Ok word64 unit v) (write_mscratch_state s v) tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.write_reg plain_mscratch_reg v)
      (fun _ => ST.Defs.bind (ST.Defs.read_reg plain_mscratch_reg)
        (fun w => ST.returnM (@Values.Ok word64 unit w))))
    s (@Values.Ok word64 unit v) (write_mscratch_state s v) tr).
  unfold write_mscratch_state.
  eexists. econstructor; [reflexivity |].
  cbn beta. econstructor; [|constructor].
  change (Some (ST.register_lookup plain_mscratch_reg
      (ST.register_set plain_mscratch_reg v s),
    ST.register_set plain_mscratch_reg v s) =
    Some (v, ST.register_set plain_mscratch_reg v s)).
  now rewrite register_lookup_set_same.
Qed.

Lemma privLevel_is_virtual_machine :
  Sail.privLevel_is_virtual ST.Machine = false.
Proof. vm_compute. reflexivity. Qed.

Definition plain_sscratch_addr : mword 12 := Z_to_bv 12 0x140.
Definition plain_sscratch_reg : ST.register := ST.R_bitvector_64 ST.sscratch.

Lemma sail_read_sscratch_exact fallback s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR plain_sscratch_addr) s
    (ST.register_lookup plain_sscratch_reg s) s tr.
Proof.
  intro Hpriv.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      if Sail.privLevel_is_virtual p
      then ST.Defs.read_reg (ST.R_bitvector_64 ST.vsscratch)
      else ST.Defs.read_reg plain_sscratch_reg)) s
      (ST.register_lookup plain_sscratch_reg s) s tr).
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s plain_sscratch_reg) as [tr2 Hp2].
  exists (tr1 ++ tr2)%list.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv, privLevel_is_virtual_machine.
  cbn beta iota zeta. exact Hp2.
Qed.

Definition plain_mcause_addr : mword 12 := Z_to_bv 12 0x342.
Definition plain_mcause_reg : ST.register := ST.R_bitvector_64 ST.mcause.

Lemma sail_read_mcause_exact fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR plain_mcause_addr) s
    (ST.register_lookup plain_mcause_reg s) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg plain_mcause_reg)
      (fun v => ST.returnM v)) s
      (ST.register_lookup plain_mcause_reg s) s tr).
  destruct (sail_read_reg_runs fallback s plain_mcause_reg) as [tr H].
  exists (tr ++ []). eapply sail_run_bind; [exact H |]. constructor.
Qed.

Definition plain_mtval_addr : mword 12 := Z_to_bv 12 0x343.
Definition plain_mtval_reg : ST.register := ST.R_bitvector_64 ST.mtval.

Lemma sail_read_mtval_exact fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR plain_mtval_addr) s
    (ST.register_lookup plain_mtval_reg s) s tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg plain_mtval_reg)
      (fun v => ST.returnM v)) s
      (ST.register_lookup plain_mtval_reg s) s tr).
  destruct (sail_read_reg_runs fallback s plain_mtval_reg) as [tr H].
  exists (tr ++ []). eapply sail_run_bind; [exact H |]. constructor.
Qed.

Definition plain_scause_addr : mword 12 := Z_to_bv 12 0x142.
Definition plain_scause_reg : ST.register := ST.R_bitvector_64 ST.scause.

Lemma sail_read_scause_exact fallback s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR plain_scause_addr) s
    (ST.register_lookup plain_scause_reg s) s tr.
Proof.
  intro Hpriv.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      if Sail.privLevel_is_virtual p
      then ST.Defs.read_reg (ST.R_bitvector_64 ST.vscause)
      else ST.Defs.read_reg plain_scause_reg)) s
      (ST.register_lookup plain_scause_reg s) s tr).
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s plain_scause_reg) as [tr2 Hp2].
  exists (tr1 ++ tr2)%list.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv, privLevel_is_virtual_machine.
  cbn beta iota zeta. exact Hp2.
Qed.

Definition plain_stval_addr : mword 12 := Z_to_bv 12 0x143.
Definition plain_stval_reg : ST.register := ST.R_bitvector_64 ST.stval.

Lemma sail_read_stval_exact fallback s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR plain_stval_addr) s
    (ST.register_lookup plain_stval_reg s) s tr.
Proof.
  intro Hpriv.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      if Sail.privLevel_is_virtual p
      then ST.Defs.read_reg (ST.R_bitvector_64 ST.vstval)
      else ST.Defs.read_reg plain_stval_reg)) s
      (ST.register_lookup plain_stval_reg s) s tr).
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s plain_stval_reg) as [tr2 Hp2].
  exists (tr1 ++ tr2)%list.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv, privLevel_is_virtual_machine.
  cbn beta iota zeta. exact Hp2.
Qed.

Definition plain_mepc_addr : mword 12 := Z_to_bv 12 0x341.
Definition plain_mepc_reg : ST.register := ST.R_bitvector_64 ST.mepc.

Lemma sail_read_mepc_exact fallback s :
  (exists tr, sail_run (with_registers fallback)
    (Sail.align_pc (ST.register_lookup plain_mepc_reg s)) s
    (ST.register_lookup plain_mepc_reg s) s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR plain_mepc_addr) s
    (ST.register_lookup plain_mepc_reg s) s tr.
Proof.
  intros [ta Ha].
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg plain_mepc_reg)
      (fun w => Sail.align_pc w)) s
      (ST.register_lookup plain_mepc_reg s) s tr).
  destruct (sail_read_reg_runs fallback s plain_mepc_reg) as [tr1 Hp1].
  exists (tr1 ++ ta)%list.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. exact Ha.
Qed.

Lemma plain_legalize_xepc_agrees (pc : word64) :
  Sail.legalize_xepc pc = ST.returnM (legalize_epc pc).
Proof.
  assert (Heq : @update_vec_dec 64 pc 0 (Z_to_bv 1 0) = legalize_epc pc).
  { apply bv_eq.
    change (bv_unsigned (@update_vec_dec 64 pc 0 (Z_to_bv 1 0)) =
      bv_unsigned (bv_and pc (bv_not (Z_to_bv 64 1)))).
    rewrite update_unsigned, bv_and_unsigned, uns_not1.
    symmetry. apply land_lnot1. apply bv_unsigned_in_range. }
  rewrite <- Heq. reflexivity.
Qed.

Lemma sail_write_sscratch_exact fallback s (v : word64) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR plain_sscratch_addr v) s
    (@Values.Ok word64 unit v)
    (ST.register_set plain_sscratch_reg v s) tr.
Proof.
  intro Hpriv.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      if Sail.privLevel_is_virtual p then
        ST.Defs.bind (ST.Defs.write_reg (ST.R_bitvector_64 ST.vsscratch) v)
          (fun _ => ST.Defs.bind
            (ST.Defs.read_reg (ST.R_bitvector_64 ST.vsscratch))
            (fun w => ST.returnM (@Values.Ok word64 unit w)))
      else
        ST.Defs.bind (ST.Defs.write_reg plain_sscratch_reg v)
          (fun _ => ST.Defs.bind (ST.Defs.read_reg plain_sscratch_reg)
            (fun w => ST.returnM (@Values.Ok word64 unit w))))) s
      (@Values.Ok word64 unit v)
      (ST.register_set plain_sscratch_reg v s) tr).
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (write_reg_runs fallback s plain_sscratch_reg v) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set plain_sscratch_reg v s)
    plain_sscratch_reg) as [tr2 Hr].
  exists (tr1 ++ tw ++ tr2 ++ [])%list.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv, privLevel_is_virtual_machine.
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta. rewrite register_lookup_set_same in Hr.
  eapply sail_run_bind; [exact Hr |].
  constructor.
Qed.

Lemma sail_write_mepc_exact fallback s (v : word64) :
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR plain_mepc_addr v) s
    (@Values.Ok word64 unit (legalize_epc v))
    (ST.register_set plain_mepc_reg (legalize_epc v) s) tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.legalize_xepc v) (fun target =>
      ST.Defs.bind (ST.Defs.write_reg plain_mepc_reg target)
        (fun _ => ST.returnM (@Values.Ok word64 unit target)))) s
      (@Values.Ok word64 unit (legalize_epc v))
      (ST.register_set plain_mepc_reg (legalize_epc v) s) tr).
  rewrite plain_legalize_xepc_agrees, bind_returnM_m. cbn beta iota zeta.
  destruct (write_reg_runs fallback s plain_mepc_reg (legalize_epc v)) as [tw Hw].
  exists (tw ++ [])%list.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta. constructor.
Qed.

Lemma plain_mtval_is_readonly_zero :
  Sail.mtval_is_readonly_zero tt = false.
Proof. vm_compute. reflexivity. Qed.

Lemma sail_write_mtval_exact fallback s (v : word64) :
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR plain_mtval_addr v) s
    (@Values.Ok word64 unit v)
    (ST.register_set plain_mtval_reg v s) tr.
Proof.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.write_reg plain_mtval_reg
        (if Sail.mtval_is_readonly_zero tt then Sail.zeros' 64 else v))
      (fun _ => ST.Defs.bind (ST.Defs.read_reg plain_mtval_reg)
        (fun w => ST.returnM (@Values.Ok word64 unit w)))) s
      (@Values.Ok word64 unit v)
      (ST.register_set plain_mtval_reg v s) tr).
  rewrite plain_mtval_is_readonly_zero. cbn beta iota zeta.
  destruct (write_reg_runs fallback s plain_mtval_reg v) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set plain_mtval_reg v s)
    plain_mtval_reg) as [tr2 Hr].
  exists (tw ++ tr2 ++ [])%list.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta. rewrite register_lookup_set_same in Hr.
  eapply sail_run_bind; [exact Hr |].
  constructor.
Qed.

Lemma sail_write_mcause_exact fallback s (v : word64) :
  Sail.legalize_cause (ST.register_lookup plain_mcause_reg s) v false =
    ST.returnM v ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR plain_mcause_addr v) s
    (@Values.Ok word64 unit v)
    (ST.register_set plain_mcause_reg v s) tr.
Proof.
  intro Hlegal.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg plain_mcause_reg) (fun old =>
      ST.Defs.bind (Sail.legalize_cause old v false)
        (fun w => ST.Defs.bind (ST.Defs.write_reg plain_mcause_reg w)
          (fun _ => ST.Defs.bind (ST.Defs.read_reg plain_mcause_reg)
            (fun x => ST.returnM (@Values.Ok word64 unit x)))))) s
      (@Values.Ok word64 unit v)
      (ST.register_set plain_mcause_reg v s) tr).
  destruct (sail_read_reg_runs fallback s plain_mcause_reg) as [tr0 Ho].
  destruct (write_reg_runs fallback s plain_mcause_reg v) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set plain_mcause_reg v s)
    plain_mcause_reg) as [tr2 Hr].
  exists (tr0 ++ tw ++ tr2 ++ [])%list.
  eapply sail_run_bind; [exact Ho |].
  cbn beta iota zeta. rewrite Hlegal, bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta. rewrite register_lookup_set_same in Hr.
  eapply sail_run_bind; [exact Hr |].
  constructor.
Qed.

Lemma sail_write_stval_exact fallback s (v : word64) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR plain_stval_addr v) s
    (@Values.Ok word64 unit v)
    (ST.register_set plain_stval_reg v s) tr.
Proof.
  intro Hpriv.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      if Sail.privLevel_is_virtual p then
        ST.Defs.bind (ST.Defs.write_reg (ST.R_bitvector_64 ST.vstval) v)
          (fun _ => ST.Defs.bind
            (ST.Defs.read_reg (ST.R_bitvector_64 ST.vstval))
            (fun w => ST.returnM (@Values.Ok word64 unit w)))
      else
        ST.Defs.bind (ST.Defs.write_reg plain_stval_reg v)
          (fun _ => ST.Defs.bind (ST.Defs.read_reg plain_stval_reg)
            (fun w => ST.returnM (@Values.Ok word64 unit w))))) s
      (@Values.Ok word64 unit v)
      (ST.register_set plain_stval_reg v s) tr).
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (write_reg_runs fallback s plain_stval_reg v) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set plain_stval_reg v s)
    plain_stval_reg) as [tr2 Hr].
  exists (tr1 ++ tw ++ tr2 ++ [])%list.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv, privLevel_is_virtual_machine.
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta. rewrite register_lookup_set_same in Hr.
  eapply sail_run_bind; [exact Hr |].
  constructor.
Qed.

Lemma sail_write_scause_exact fallback s (v : word64) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  Sail.legalize_cause (ST.register_lookup plain_scause_reg s) v true =
    ST.returnM v ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR plain_scause_addr v) s
    (@Values.Ok word64 unit v)
    (ST.register_set plain_scause_reg v s) tr.
Proof.
  intros Hpriv Hlegal.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      if Sail.privLevel_is_virtual p then
        ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.vscause))
          (fun old => ST.Defs.bind (Sail.legalize_cause old v true)
            (fun w => ST.Defs.bind
              (ST.Defs.write_reg (ST.R_bitvector_64 ST.vscause) w)
              (fun _ => ST.Defs.bind
                (ST.Defs.read_reg (ST.R_bitvector_64 ST.vscause))
                (fun x => ST.returnM (@Values.Ok word64 unit x)))))
      else
        ST.Defs.bind (ST.Defs.read_reg plain_scause_reg)
          (fun old => ST.Defs.bind (Sail.legalize_cause old v true)
            (fun w => ST.Defs.bind (ST.Defs.write_reg plain_scause_reg w)
              (fun _ => ST.Defs.bind (ST.Defs.read_reg plain_scause_reg)
                (fun x => ST.returnM (@Values.Ok word64 unit x))))))) s
      (@Values.Ok word64 unit v)
      (ST.register_set plain_scause_reg v s) tr).
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s plain_scause_reg) as [tr2 Hp2].
  destruct (write_reg_runs fallback s plain_scause_reg v) as [tw Hw].
  destruct (sail_read_reg_runs fallback (ST.register_set plain_scause_reg v s)
    plain_scause_reg) as [tr3 Hr].
  exists (tr1 ++ tr2 ++ tw ++ tr3 ++ [])%list.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv, privLevel_is_virtual_machine.
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp2 |].
  cbn beta iota zeta. rewrite Hlegal, bind_returnM_m.
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta. rewrite register_lookup_set_same in Hr.
  eapply sail_run_bind; [exact Hr |].
  constructor.
Qed.

Definition plain_sepc_addr : mword 12 := Z_to_bv 12 0x141.
Definition plain_sepc_reg : ST.register := ST.R_bitvector_64 ST.sepc.

Lemma sail_get_xepc_supervisor :
  Sail.get_xepc ST.Supervisor =
  ST.Defs.bind (ST.Defs.read_reg plain_sepc_reg) (fun w => Sail.align_pc w).
Proof. reflexivity. Qed.

Lemma sail_read_sepc_exact fallback s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  (exists tr, sail_run (with_registers fallback)
    (Sail.align_pc (ST.register_lookup plain_sepc_reg s)) s
    (ST.register_lookup plain_sepc_reg s) s tr) ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR plain_sepc_addr) s
    (ST.register_lookup plain_sepc_reg s) s tr.
Proof.
  intros Hpriv [ta Ha].
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      Sail.get_xepc
        (if Sail.privLevel_is_virtual p
         then ST.VirtualSupervisor else ST.Supervisor))) s
      (ST.register_lookup plain_sepc_reg s) s tr).
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s plain_sepc_reg) as [tr2 Hp2].
  exists (tr1 ++ tr2 ++ ta)%list.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv, privLevel_is_virtual_machine.
  cbn beta iota zeta. rewrite sail_get_xepc_supervisor.
  eapply sail_run_bind; [exact Hp2 |].
  cbn beta iota zeta. exact Ha.
Qed.

Lemma sail_set_xepc_supervisor (v : word64) :
  Sail.set_xepc ST.Supervisor v =
  ST.Defs.bind (Sail.legalize_xepc v) (fun target =>
    ST.Defs.bind (ST.Defs.write_reg plain_sepc_reg target)
      (fun _ => ST.returnM target)).
Proof. reflexivity. Qed.

Lemma sail_write_sepc_exact fallback s (v : word64) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR plain_sepc_addr v) s
    (@Values.Ok word64 unit (legalize_epc v))
    (ST.register_set plain_sepc_reg (legalize_epc v) s) tr.
Proof.
  intro Hpriv.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (ST.Defs.read_reg sail_priv_reg) (fun p =>
      ST.Defs.bind
        (Sail.set_xepc
          (if Sail.privLevel_is_virtual p
           then ST.VirtualSupervisor else ST.Supervisor) v)
        (fun w => ST.returnM (@Values.Ok word64 unit w)))) s
      (@Values.Ok word64 unit (legalize_epc v))
      (ST.register_set plain_sepc_reg (legalize_epc v) s) tr).
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (write_reg_runs fallback s plain_sepc_reg (legalize_epc v)) as [tw Hw].
  exists (tr1 ++ tw ++ [])%list.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta. rewrite Hpriv, privLevel_is_virtual_machine.
  cbn beta iota zeta. rewrite sail_set_xepc_supervisor.
  rewrite plain_legalize_xepc_agrees, bind_returnM_m. cbn beta iota zeta.
  eapply (sail_run_bind (S := ST.regstate) (with_registers fallback)
    (ST.Defs.write_reg plain_sepc_reg (legalize_epc v))).
  exact Hw.
  cbn beta iota zeta. constructor.
Qed.

Inductive PlainCsr :=
| Pm : PlainCsr
| Ps : PlainCsr
| Pmepc_c : PlainCsr
| Psepc_c : PlainCsr
| Pmcause_c : PlainCsr
| Pscause_c : PlainCsr
| Pmtval_c : PlainCsr
| Pstval_c : PlainCsr.

Definition plain_csr_addr (c : PlainCsr) : mword 12 :=
  match c with
  | Pm => plain_mscratch_addr
  | Ps => plain_sscratch_addr
  | Pmepc_c => plain_mepc_addr
  | Psepc_c => plain_sepc_addr
  | Pmcause_c => plain_mcause_addr
  | Pscause_c => plain_scause_addr
  | Pmtval_c => plain_mtval_addr
  | Pstval_c => plain_stval_addr
  end.

Definition plain_csr_reg (c : PlainCsr) : ST.register :=
  match c with
  | Pm => plain_mscratch_reg
  | Ps => plain_sscratch_reg
  | Pmepc_c => plain_mepc_reg
  | Psepc_c => plain_sepc_reg
  | Pmcause_c => plain_mcause_reg
  | Pscause_c => plain_scause_reg
  | Pmtval_c => plain_mtval_reg
  | Pstval_c => plain_stval_reg
  end.

Definition plain_csr_get (cs : CsrState) (c : PlainCsr) : word64 :=
  match c with
  | Pm => csr_mscratch cs
  | Ps => csr_sscratch cs
  | Pmepc_c => csr_mepc cs
  | Psepc_c => csr_sepc cs
  | Pmcause_c => csr_mcause cs
  | Pscause_c => csr_scause cs
  | Pmtval_c => csr_mtval cs
  | Pstval_c => csr_stval cs
  end.

Definition plain_csr_lookup (s : ST.regstate) (c : PlainCsr) : word64 :=
  match c with
  | Pm => ST.register_lookup plain_mscratch_reg s
  | Ps => ST.register_lookup plain_sscratch_reg s
  | Pmepc_c => ST.register_lookup plain_mepc_reg s
  | Psepc_c => ST.register_lookup plain_sepc_reg s
  | Pmcause_c => ST.register_lookup plain_mcause_reg s
  | Pscause_c => ST.register_lookup plain_scause_reg s
  | Pmtval_c => ST.register_lookup plain_mtval_reg s
  | Pstval_c => ST.register_lookup plain_stval_reg s
  end.

Definition plain_csr_set (s : ST.regstate) (c : PlainCsr) (v : word64) :
    ST.regstate :=
  match c with
  | Pm => ST.register_set plain_mscratch_reg v s
  | Ps => ST.register_set plain_sscratch_reg v s
  | Pmepc_c => ST.register_set plain_mepc_reg v s
  | Psepc_c => ST.register_set plain_sepc_reg v s
  | Pmcause_c => ST.register_set plain_mcause_reg v s
  | Pscause_c => ST.register_set plain_scause_reg v s
  | Pmtval_c => ST.register_set plain_mtval_reg v s
  | Pstval_c => ST.register_set plain_stval_reg v s
  end.

Definition R_plain_csr (cs : CsrState) (s : ST.regstate) (c : PlainCsr) : Prop :=
  plain_csr_lookup s c = plain_csr_get cs c.

Definition R_plain_csrs (cs : CsrState) (s : ST.regstate) : Prop :=
  forall c, R_plain_csr cs s c.

Lemma R_hart_plain_csr h s c : R_hart h s -> R_plain_csr (hart_csr h) s c.
Proof.
  intro H. destruct c; cbn [R_plain_csr plain_csr_lookup plain_csr_get].
  - apply R_hart_mscratch, H.
  - apply R_hart_sscratch, H.
  - apply (R_mc_mepc _ _ (R_hart_machine_csrs h s H)).
  - apply R_hart_sepc, H.
  - apply (R_mc_mcause _ _ (R_hart_machine_csrs h s H)).
  - apply R_hart_scause, H.
  - apply (R_mc_mtval _ _ (R_hart_machine_csrs h s H)).
  - apply R_hart_stval, H.
Qed.

Lemma R_hart_plain_csrs h s : R_hart h s -> R_plain_csrs (hart_csr h) s.
Proof.
  intros H c. now apply R_hart_plain_csr.
Qed.

(* [Sail.align_pc] consults the current misa.C/Zca setting, so the read
   result for the two EPC CSRs is exposed as an explicit premise: under that
   premise the Sail value is the stored value returned by [csr_read].  All
   other members of the family read a plain register. *)
Definition plain_read_aligned (fallback : effect_handler) (s : ST.regstate)
    (c : PlainCsr) : Prop :=
  match c with
  | Pmepc_c =>
      exists tr, sail_run (with_registers fallback)
        (Sail.align_pc (ST.register_lookup (plain_csr_reg Pmepc_c) s)) s
        (ST.register_lookup (plain_csr_reg Pmepc_c) s) s tr
  | Psepc_c =>
      exists tr, sail_run (with_registers fallback)
        (Sail.align_pc (ST.register_lookup (plain_csr_reg Psepc_c) s)) s
        (ST.register_lookup (plain_csr_reg Psepc_c) s) s tr
  | _ => True
  end.

Theorem sail_read_plain_csr_exact fallback s cs c :
  R_plain_csr cs s c ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  plain_read_aligned fallback s c ->
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR (plain_csr_addr c)) s
    (plain_csr_get cs c) s tr.
Proof.
  intros Hrel Hpriv Haligned.
  destruct c; cbn [plain_csr_addr plain_csr_reg plain_csr_get
    R_plain_csr plain_read_aligned] in *.
  - destruct (sail_read_mscratch_exact fallback s) as [tr H].
    exists tr. now rewrite Hrel in H.
  - destruct (sail_read_sscratch_exact fallback s Hpriv) as [tr H].
    exists tr. now rewrite Hrel in H.
  - destruct (sail_read_mepc_exact fallback s Haligned) as [tr H].
    exists tr. now rewrite Hrel in H.
  - destruct (sail_read_sepc_exact fallback s Hpriv Haligned) as [tr H].
    exists tr. now rewrite Hrel in H.
  - destruct (sail_read_mcause_exact fallback s) as [tr H].
    exists tr. now rewrite Hrel in H.
  - destruct (sail_read_scause_exact fallback s Hpriv) as [tr H].
    exists tr. now rewrite Hrel in H.
  - destruct (sail_read_mtval_exact fallback s) as [tr H].
    exists tr. now rewrite Hrel in H.
  - destruct (sail_read_stval_exact fallback s Hpriv) as [tr H].
    exists tr. now rewrite Hrel in H.
Qed.

Corollary sail_read_plain_csr_reject_effects s cs c :
  R_plain_csr cs s c ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  plain_read_aligned reject_effects s c ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.read_CSR (plain_csr_addr c)) s
    (plain_csr_get cs c) s tr.
Proof. intros. now apply sail_read_plain_csr_exact. Qed.

Lemma csr_read_plain_csr cfg cs irqs mtime c :
  csr_read cfg cs PrivM irqs mtime (plain_csr_addr c) =
  Some (plain_csr_get cs c).
Proof. destruct c; vm_compute; reflexivity. Qed.

Definition plain_csr_write_value (c : PlainCsr) (v : word64) : word64 :=
  match c with
  | Pmepc_c | Psepc_c => legalize_epc v
  | _ => v
  end.

(* [legalize_cause] can reject a malformed cause and keep the old value.
   The write theorem below is therefore parameterized by the standard case
   in which legalization returns the supplied value unchanged. *)
Definition plain_csr_write_legal (s : ST.regstate) (c : PlainCsr)
    (v : word64) : Prop :=
  match c with
  | Pmcause_c =>
      Sail.legalize_cause (ST.register_lookup (plain_csr_reg Pmcause_c) s)
        v false = ST.returnM v
  | Pscause_c =>
      Sail.legalize_cause (ST.register_lookup (plain_csr_reg Pscause_c) s)
        v true = ST.returnM v
  | _ => True
  end.

Theorem sail_write_plain_csr_exact fallback s cs c v :
  R_plain_csr cs s c ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  plain_csr_write_legal s c v ->
  exists tr, sail_run (with_registers fallback)
    (Sail.write_CSR (plain_csr_addr c) v) s
    (@Values.Ok word64 unit (plain_csr_write_value c v))
    (plain_csr_set s c (plain_csr_write_value c v)) tr.
Proof.
  intros Hrel Hpriv Hlegal.
  destruct c; cbn [plain_csr_addr plain_csr_set plain_csr_write_value
    plain_csr_write_legal] in *.
  - apply sail_write_mscratch_exact.
  - apply sail_write_sscratch_exact, Hpriv.
  - apply sail_write_mepc_exact.
  - apply sail_write_sepc_exact, Hpriv.
  - apply sail_write_mcause_exact, Hlegal.
  - apply sail_write_scause_exact; assumption.
  - apply sail_write_mtval_exact.
  - apply sail_write_stval_exact, Hpriv.
Qed.

Lemma csr_write_plain_csr_value cs c v cs' :
  csr_write cs PrivM (plain_csr_addr c) v = Some cs' ->
  plain_csr_get cs' c = plain_csr_write_value c v.
Proof.
  destruct c; cbn [plain_csr_addr plain_csr_get plain_csr_write_value];
    intro H; inversion H; reflexivity.
Qed.

Theorem sail_write_plain_csr_agrees fallback s cs cs' c v :
  R_plain_csr cs s c ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  plain_csr_write_legal s c v ->
  csr_write cs PrivM (plain_csr_addr c) v = Some cs' ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.write_CSR (plain_csr_addr c) v) s
      (@Values.Ok word64 unit (plain_csr_write_value c v))
      (plain_csr_set s c (plain_csr_write_value c v)) tr /\
    R_plain_csr cs' (plain_csr_set s c (plain_csr_write_value c v)) c.
Proof.
  intros Hrel Hpriv Hlegal Hwrite.
  destruct (sail_write_plain_csr_exact fallback s cs c v Hrel Hpriv Hlegal)
    as [tr Hrun].
  exists tr. split; [exact Hrun |].
  assert (Hget : plain_csr_get cs' c = plain_csr_write_value c v)
    by (exact (csr_write_plain_csr_value cs c v cs' Hwrite)).
  unfold R_plain_csr.
  destruct c; cbn [plain_csr_lookup plain_csr_set plain_csr_get
    plain_csr_write_value] in *;
    rewrite register_lookup_set_same; now symmetry.
Qed.

Corollary sail_write_plain_csr_reject_effects s cs c v :
  R_plain_csr cs s c ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  plain_csr_write_legal s c v ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.write_CSR (plain_csr_addr c) v) s
    (@Values.Ok word64 unit (plain_csr_write_value c v))
    (plain_csr_set s c (plain_csr_write_value c v)) tr.
Proof.
  intros Hrel Hpriv Hlegal.
  exact (sail_write_plain_csr_exact reject_effects s cs c v Hrel Hpriv Hlegal).
Qed.

Lemma csr_read_mscratch_machine cfg cs irqs mtime :
  csr_read cfg cs PrivM irqs mtime plain_mscratch_addr = Some (csr_mscratch cs).
Proof. vm_compute. reflexivity. Qed.

Lemma csr_write_mscratch_value cs cs' v :
  csr_write cs PrivM plain_mscratch_addr v = Some cs' ->
  csr_mscratch cs' = v.
Proof.
  intro H. inversion H. reflexivity.
Qed.

Lemma csr_write_mscratch_preserves_mcounteren cs cs' v :
  csr_write cs PrivM plain_mscratch_addr v = Some cs' ->
  csr_mcounteren cs' = csr_mcounteren cs.
Proof.
  intro H. inversion H. reflexivity.
Qed.

Lemma csr_write_mscratch_preserves_mcountinhibit cs cs' v :
  csr_write cs PrivM plain_mscratch_addr v = Some cs' ->
  csr_mcountinhibit cs' = csr_mcountinhibit cs.
Proof.
  intro H. inversion H. reflexivity.
Qed.

Lemma csr_write_mscratch_preserves_menvcfg cs cs' v :
  csr_write cs PrivM plain_mscratch_addr v = Some cs' ->
  csr_menvcfg cs' = csr_menvcfg cs.
Proof.
  intro H. inversion H. reflexivity.
Qed.

Theorem doCSR_mscratch_write_core fallback s rd op (src : word64) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let wv := csr_write_val op (Sail.zeros' 64) src in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) op ST.CSRWrite)
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (write_mscratch_state s wv) rd (Sail.zeros' 64)) tr.
Proof.
  intros Hpriv wv.
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
  destruct (sail_write_mscratch_exact fallback s wv) as [trw Hw].
  destruct (sail_wX_bits_runs fallback (write_mscratch_state s wv) rd
    (Sail.zeros' 64)) as [trx Hx].
  exists (tr1 ++ tr2 ++ trw ++ trx ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta.
  rewrite Hpriv.
  rewrite check_CSR_result_mscratch_machine_write.
  rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp2 |].
  cbn beta iota zeta. rewrite Hpriv, ext_check_CSR_true, sail_not_true.
  cbn beta iota zeta.
  rewrite eq_vec_mscratch_344, eq_vec_mscratch_144.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  rewrite generic_neq_csrwrite_self, generic_eq_csrwrite_csrread.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  rewrite bind0_as_bind.
  eapply sail_run_bind; [exact Hx |].
  constructor.
Qed.

Theorem doCSR_mscratch_readwrite_core fallback s rd op (src old : word64) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  ST.register_lookup plain_mscratch_reg s = old ->
  let wv := csr_write_val op old src in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) op ST.CSRReadWrite)
      s Sail.RETIRE_SUCCESS
      (sail_xwrite (write_mscratch_state s wv) rd old) tr.
Proof.
  destruct op; intros Hpriv Hold wv.
  all: destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  all: destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
  all: destruct (sail_read_mscratch_exact fallback s) as [trr Hr].
  all: rewrite Hold in Hr.
  all: destruct (sail_write_mscratch_exact fallback s wv) as [trw Hw].
  all: destruct (sail_wX_bits_runs fallback (write_mscratch_state s wv) rd old)
    as [trx Hx].
  all: exists (tr1 ++ tr2 ++ trr ++ trw ++ trx ++ [])%list.
  all: unfold Sail.doCSR.
  all: eapply sail_run_bind; [exact Hp1 |].
  all: cbn beta iota zeta.
  all: rewrite Hpriv.
  all: rewrite check_CSR_result_mscratch_machine_rw.
  all: rewrite bind_returnM_m. cbn beta iota zeta.
  all: eapply sail_run_bind; [exact Hp2 |].
  all: cbn beta iota zeta. rewrite Hpriv, ext_check_CSR_true, sail_not_true.
  all: cbn beta iota zeta.
  all: rewrite eq_vec_mscratch_344, eq_vec_mscratch_144.
  all: cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  all: eapply sail_run_bind; [exact Hr |].
  all: cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  all: repeat rewrite bind_returnM_m. cbn beta iota zeta.
  all: eapply sail_run_bind; [exact Hw |].
  all: cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  all: rewrite bind0_as_bind.
  all: eapply sail_run_bind; [exact Hx |].
  all: constructor.
Qed.

Theorem doCSR_mscratch_read_core fallback s rd op (src old : word64) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  ST.register_lookup plain_mscratch_reg s = old ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) op ST.CSRRead)
      s Sail.RETIRE_SUCCESS (sail_xwrite s rd old) tr.
Proof.
  intros Hpriv Hold.
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr1 Hp1].
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as [tr2 Hp2].
  destruct (sail_read_mscratch_exact fallback s) as [trr Hr].
  rewrite Hold in Hr.
  destruct (sail_wX_bits_runs fallback s rd old) as [trw Hw].
  exists (tr1 ++ tr2 ++ trr ++ trw ++ [])%list.
  unfold Sail.doCSR.
  eapply sail_run_bind; [exact Hp1 |].
  cbn beta iota zeta.
  rewrite Hpriv, check_CSR_result_mscratch_machine_read.
  rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hp2 |].
  cbn beta iota zeta. rewrite Hpriv, ext_check_CSR_true, sail_not_true.
  cbn beta iota zeta.
  rewrite eq_vec_mscratch_344, eq_vec_mscratch_144.
  cbn beta iota zeta. repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hr |].
  cbn beta iota zeta.
  repeat rewrite bind_returnM_m. cbn beta iota zeta.
  eapply sail_run_bind; [exact Hw |].
  constructor.
Qed.
Lemma mscratch_num_gt_50 :
  50 < ST.num_of_register_bitvector_64 ST.mscratch.
Proof. vm_compute. reflexivity. Qed.

Lemma register_mscratch_x_beq_false x :
  ST.num_of_register_bitvector_64 x <= 50 ->
  ST.register_beq plain_mscratch_reg (ST.R_bitvector_64 x) = false.
Proof.
  intros Hx. unfold plain_mscratch_reg, ST.register_beq,
    ST.register_bitvector_64_beq.
  apply Z.eqb_neq. pose proof mscratch_num_gt_50. lia.
Qed.

Lemma mscratch_xwrite_lookup s rd v :
  ST.register_lookup plain_mscratch_reg (sail_xwrite s rd v) =
  ST.register_lookup plain_mscratch_reg s.
Proof.
  apply sail_xwrite_lookup_other. intros x Hx.
  apply register_mscratch_x_beq_false.
  exact (proj2 (sail_xreg_ordinal_range rd x Hx)).
Qed.

Lemma mscratch_write_xwrite_lookup s rd v w :
  ST.register_lookup plain_mscratch_reg
    (sail_xwrite (write_mscratch_state s w) rd v) = w.
Proof.
  rewrite mscratch_xwrite_lookup.
  apply register_lookup_set_same.
Qed.

Theorem doCSR_csrrw_mscratch_machine fallback s rd (src : word64) (b : bool) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let old := ST.register_lookup plain_mscratch_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
       then sail_xwrite (write_mscratch_state s src) rd (Sail.zeros' 64)
       else sail_xwrite
         (write_mscratch_state s (csr_write_val ST.CSRRW old src)) rd old) tr.
Proof.
  intros Hpriv old.
  destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg) eqn:Hz.
  - cbn [Sail.csr_access_type].
    destruct (doCSR_mscratch_write_core fallback s rd ST.CSRRW src Hpriv)
      as [tr H].
    exists tr. cbn [csr_write_val]. exact H.
  - cbn [Sail.csr_access_type].
    destruct (doCSR_mscratch_readwrite_core fallback s rd ST.CSRRW src
      (ST.register_lookup plain_mscratch_reg s) Hpriv eq_refl) as [tr H].
    exists tr. exact H.
Qed.

Theorem doCSR_csrrs_mscratch_machine fallback s rd (src : word64) (z : bool) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let old := ST.register_lookup plain_mscratch_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) ST.CSRRS
        (Sail.csr_access_type ST.CSRRS
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd old
       else sail_xwrite
         (write_mscratch_state s (bv_or old src)) rd old) tr.
Proof.
  intros Hpriv old.
  destruct z.
  - assert (Hacc : Sail.csr_access_type ST.CSRRS
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true = ST.CSRRead)
      by reflexivity.
    rewrite Hacc. cbn.
    destruct (doCSR_mscratch_read_core fallback s rd ST.CSRRS src old Hpriv eq_refl)
      as [tr H].
    exact (ex_intro _ tr H).
  - assert (Hacc : Sail.csr_access_type ST.CSRRS
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false = ST.CSRReadWrite)
      by reflexivity.
    rewrite Hacc. cbn.
    destruct (doCSR_mscratch_readwrite_core fallback s rd ST.CSRRS src old Hpriv eq_refl)
      as [tr H].
    exists tr. cbn [csr_write_val]. exact H.
Qed.

Theorem doCSR_csrrc_mscratch_machine fallback s rd (src : word64) (z : bool) :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let old := ST.register_lookup plain_mscratch_reg s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) ST.CSRRC
        (Sail.csr_access_type ST.CSRRC
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) z))
      s Sail.RETIRE_SUCCESS
      (if z then sail_xwrite s rd old
       else sail_xwrite
         (write_mscratch_state s (bv_and old (bv_not src))) rd old) tr.
Proof.
  intros Hpriv old.
  destruct z.
  - assert (Hacc : Sail.csr_access_type ST.CSRRC
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) true = ST.CSRRead)
      by reflexivity.
    rewrite Hacc. cbn.
    destruct (doCSR_mscratch_read_core fallback s rd ST.CSRRC src old Hpriv eq_refl)
      as [tr H].
    exact (ex_intro _ tr H).
  - assert (Hacc : Sail.csr_access_type ST.CSRRC
        (Instances.generic_eq (ST.Regidx rd) Sail.zreg) false = ST.CSRReadWrite)
      by reflexivity.
    rewrite Hacc. cbn.
    destruct (doCSR_mscratch_readwrite_core fallback s rd ST.CSRRC src old Hpriv eq_refl)
      as [tr H].
    exists tr. cbn [csr_write_val]. exact H.
Qed.

Corollary doCSR_csrrwi_mscratch_machine fallback s rd uimm :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr (Sail.zero_extend' 64 uimm)
        (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg)
          (eq_vec uimm (Sail.zeros' 5))))
      s Sail.RETIRE_SUCCESS
      (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
       then sail_xwrite
         (write_mscratch_state s (Sail.zero_extend' 64 uimm))
         rd (Sail.zeros' 64)
       else sail_xwrite
         (write_mscratch_state s (Sail.zero_extend' 64 uimm)) rd
         (ST.register_lookup plain_mscratch_reg s)) tr.
Proof.
  intro Hpriv.
  exact (doCSR_csrrw_mscratch_machine fallback s rd
    (Sail.zero_extend' 64 uimm) (eq_vec uimm (Sail.zeros' 5)) Hpriv).
Qed.

Corollary doCSR_csrrsi_mscratch_machine fallback s rd uimm :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr (Sail.zero_extend' 64 uimm)
        (ST.Regidx rd) ST.CSRRS
        (Sail.csr_access_type ST.CSRRS
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg)
          (eq_vec uimm (Sail.zeros' 5))))
      s Sail.RETIRE_SUCCESS
      (if eq_vec uimm (Sail.zeros' 5)
       then sail_xwrite s rd (ST.register_lookup plain_mscratch_reg s)
       else sail_xwrite
         (write_mscratch_state s
           (bv_or (ST.register_lookup plain_mscratch_reg s)
             (Sail.zero_extend' 64 uimm)))
         rd (ST.register_lookup plain_mscratch_reg s)) tr.
Proof.
  intro Hpriv.
  exact (doCSR_csrrs_mscratch_machine fallback s rd
    (Sail.zero_extend' 64 uimm) (eq_vec uimm (Sail.zeros' 5)) Hpriv).
Qed.

Corollary doCSR_csrrci_mscratch_machine fallback s rd uimm :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr (Sail.zero_extend' 64 uimm)
        (ST.Regidx rd) ST.CSRRC
        (Sail.csr_access_type ST.CSRRC
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg)
          (eq_vec uimm (Sail.zeros' 5))))
      s Sail.RETIRE_SUCCESS
      (if eq_vec uimm (Sail.zeros' 5)
       then sail_xwrite s rd (ST.register_lookup plain_mscratch_reg s)
       else sail_xwrite
         (write_mscratch_state s
           (bv_and (ST.register_lookup plain_mscratch_reg s)
             (bv_not (Sail.zero_extend' 64 uimm))))
         rd (ST.register_lookup plain_mscratch_reg s)) tr.
Proof.
  intro Hpriv.
  exact (doCSR_csrrc_mscratch_machine fallback s rd
    (Sail.zero_extend' 64 uimm) (eq_vec uimm (Sail.zeros' 5)) Hpriv).
Qed.

Corollary csr_read_mscratch_machine_lookup cfg cs irqs mtime s :
  R_plain_csr cs s Pm ->
  csr_read cfg cs PrivM irqs mtime plain_mscratch_addr =
  Some (plain_csr_lookup s Pm).
Proof.
  intro Hrel. rewrite csr_read_mscratch_machine.
  unfold R_plain_csr in Hrel. now rewrite Hrel.
Qed.

Lemma mscratch_body_lookup_write s rd v w :
  ST.register_lookup plain_mscratch_reg
    (sail_xwrite (write_mscratch_state s w) rd v) = w.
Proof.
  rewrite mscratch_xwrite_lookup. apply register_lookup_set_same.
Qed.

Corollary doCSR_csrrw_mscratch_machine_agrees fallback s cs cs' rd src b :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  R_plain_csr cs s Pm ->
  csr_write cs PrivM plain_mscratch_addr src = Some cs' ->
  exists s_body tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) ST.CSRRW
        (Sail.csr_access_type ST.CSRRW
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS s_body tr /\
    R_plain_csr cs' s_body Pm.
Proof.
  intros Hpriv Hrel Hwrite.
  destruct (doCSR_csrrw_mscratch_machine fallback s rd src b Hpriv)
    as [tr Hrun].
  exists (if Instances.generic_eq (ST.Regidx rd) Sail.zreg
          then sail_xwrite (write_mscratch_state s src) rd (Sail.zeros' 64)
          else sail_xwrite (write_mscratch_state s src) rd
            (ST.register_lookup plain_mscratch_reg s)), tr.
  split; [exact Hrun |].
  destruct (Instances.generic_eq (ST.Regidx rd) Sail.zreg) eqn:Hz;
    unfold R_plain_csr; cbn [plain_csr_lookup plain_csr_get];
    rewrite mscratch_body_lookup_write;
    rewrite (csr_write_mscratch_value cs cs' src Hwrite); reflexivity.
Qed.

Corollary doCSR_csrrs_mscratch_machine_read_agrees fallback s cs rd src b :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  R_plain_csr cs s Pm ->
  b = true ->
  exists s_body tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) ST.CSRRS
        (Sail.csr_access_type ST.CSRRS
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS s_body tr /\
    R_plain_csr cs s_body Pm.
Proof.
  intros Hpriv Hrel Hb. subst b.
  destruct (doCSR_csrrs_mscratch_machine fallback s rd src true Hpriv)
    as [tr Hrun].
  exists (sail_xwrite s rd (ST.register_lookup plain_mscratch_reg s)), tr.
  split; [exact Hrun |].
  unfold R_plain_csr; cbn [plain_csr_lookup plain_csr_get].
  rewrite mscratch_xwrite_lookup. now rewrite Hrel.
Qed.

Corollary doCSR_csrrs_mscratch_machine_readwrite_agrees fallback s cs cs' rd src b :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  R_plain_csr cs s Pm ->
  b = false ->
  csr_write cs PrivM plain_mscratch_addr
    (bv_or (ST.register_lookup plain_mscratch_reg s) src) = Some cs' ->
  exists s_body tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) ST.CSRRS
        (Sail.csr_access_type ST.CSRRS
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS s_body tr /\
    R_plain_csr cs' s_body Pm.
Proof.
  intros Hpriv Hrel Hb Hwrite. subst b.
  destruct (doCSR_csrrs_mscratch_machine fallback s rd src false Hpriv)
    as [tr Hrun].
  exists (sail_xwrite
    (write_mscratch_state s (bv_or (ST.register_lookup plain_mscratch_reg s) src))
    rd (ST.register_lookup plain_mscratch_reg s)), tr.
  split; [exact Hrun |].
  unfold R_plain_csr; cbn [plain_csr_lookup plain_csr_get].
  rewrite mscratch_body_lookup_write.
  rewrite (csr_write_mscratch_value cs cs'
    (bv_or (ST.register_lookup plain_mscratch_reg s) src) Hwrite).
  reflexivity.
Qed.

Corollary doCSR_csrrc_mscratch_machine_read_agrees fallback s cs rd src b :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  R_plain_csr cs s Pm ->
  b = true ->
  exists s_body tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) ST.CSRRC
        (Sail.csr_access_type ST.CSRRC
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS s_body tr /\
    R_plain_csr cs s_body Pm.
Proof.
  intros Hpriv Hrel Hb. subst b.
  destruct (doCSR_csrrc_mscratch_machine fallback s rd src true Hpriv)
    as [tr Hrun].
  exists (sail_xwrite s rd (ST.register_lookup plain_mscratch_reg s)), tr.
  split; [exact Hrun |].
  unfold R_plain_csr; cbn [plain_csr_lookup plain_csr_get].
  rewrite mscratch_xwrite_lookup. now rewrite Hrel.
Qed.

Corollary doCSR_csrrc_mscratch_machine_readwrite_agrees fallback s cs cs' rd src b :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  R_plain_csr cs s Pm ->
  b = false ->
  csr_write cs PrivM plain_mscratch_addr
    (bv_and (ST.register_lookup plain_mscratch_reg s) (bv_not src)) = Some cs' ->
  exists s_body tr,
    sail_run (with_registers fallback)
      (Sail.doCSR plain_mscratch_addr src (ST.Regidx rd) ST.CSRRC
        (Sail.csr_access_type ST.CSRRC
          (Instances.generic_eq (ST.Regidx rd) Sail.zreg) b))
      s Sail.RETIRE_SUCCESS s_body tr /\
    R_plain_csr cs' s_body Pm.
Proof.
  intros Hpriv Hrel Hb Hwrite. subst b.
  destruct (doCSR_csrrc_mscratch_machine fallback s rd src false Hpriv)
    as [tr Hrun].
  exists (sail_xwrite
    (write_mscratch_state s
      (bv_and (ST.register_lookup plain_mscratch_reg s) (bv_not src)))
    rd (ST.register_lookup plain_mscratch_reg s)), tr.
  split; [exact Hrun |].
  unfold R_plain_csr; cbn [plain_csr_lookup plain_csr_get].
  rewrite mscratch_body_lookup_write.
  rewrite (csr_write_mscratch_value cs cs'
    (bv_and (ST.register_lookup plain_mscratch_reg s) (bv_not src)) Hwrite).
  reflexivity.
Qed.

