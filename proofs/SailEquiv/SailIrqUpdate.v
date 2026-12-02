From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamReadAdapter.

Open Scope Z_scope.

(* A checked symbolic no-pending-interrupt case for the generated Sail
   update_mip prelude, without full-model evaluation.  The proof runs the
   actual generated monad with [with_registers]; every effect in this
   fragment is a register read or the final register write to mip. *)

Definition sail_zero64 : mword 64 := Z_to_bv 64 0.

Definition r_mip : ST.register := ST.R_bitvector_64 ST.mip.
Definition r_misa : ST.register := ST.R_bitvector_64 ST.misa.
Definition r_mcycle : ST.register := ST.R_bitvector_64 ST.mcycle.
Definition r_mtime : ST.register := ST.R_bitvector_64 ST.mtime.
Definition r_mtimecmp : ST.register := ST.R_bitvector_64 ST.mtimecmp.
Definition r_menvcfg : ST.register := ST.R_bitvector_64 ST.menvcfg.
Definition r_stimecmp : ST.register := ST.R_bitvector_64 ST.stimecmp.
Definition r_mie : ST.register := ST.R_bitvector_64 ST.mie.
Definition r_msip : ST.register := ST.R_bitvector_32 ST.msip.
Definition r_sig_msip : ST.register := ST.R_bitvector_1 ST.sig_msip.
Definition r_pc : ST.register := ST.R_bitvector_64 ST.PC.
Definition r_priv : ST.register := ST.R_Privilege ST.cur_privilege.

Local Ltac reduce_regs :=
  cbn [run_sail with_registers ST.Defs.bind ST.Interface.iMon_bind ST.Defs.and_boolM
       ST.Defs.or_boolM ST.Defs.returnm ST.returnM ST.Defs.read_reg ST.Defs.write_reg].

(* Compose two relational runs without committing to a concrete trace up
   front.  This keeps the highly branched update_mip reduction local. *)
Lemma bind_exists {S A B} (handle : effect_handler_on S) (m : ST.M A)
    (k : A -> ST.M B) s v s1 r s2 :
  (exists tr, sail_run handle m s v s1 tr) ->
  (exists tr, sail_run handle (k v) s1 r s2 tr) ->
  exists tr, sail_run handle (ST.Defs.bind m k) s r s2 tr.
Proof.
  intros [t1 h1] [t2 h2]. exists (t1 ++ t2)%list.
  eapply sail_run_bind; eassumption.
Qed.

Lemma read_reg_runs fallback s r :
  exists tr, sail_run (with_registers fallback) (ST.Defs.read_reg r)
    s (ST.register_lookup r s) s tr.
Proof. eexists. eapply run_sail_sound with (fuel := 2%nat); reduce_regs; reflexivity. Qed.

Lemma write_reg_runs fallback s r v :
  exists tr, sail_run (with_registers fallback) (ST.Defs.write_reg r v)
    s tt (ST.register_set r v s) tr.
Proof. eexists. eapply run_sail_sound with (fuel := 2%nat); reduce_regs; reflexivity. Qed.

Lemma return_runs fallback s {A : Type} (v : A) :
  exists tr, sail_run (with_registers fallback) (ST.returnM v) s v s tr.
Proof. eexists. exact (@SailRunRet ST.regstate (with_registers fallback) A v s). Qed.

Lemma get_mtime_runs fallback s :
  exists tr, sail_run (with_registers fallback) (Sail.get_mtime tt) s
    (ST.register_lookup r_mtime s) s tr.
Proof.
  eexists. eapply run_sail_sound with (fuel := 4%nat).
  cbn [Sail.get_mtime Sail.clint_get_mtime Sail.plat_have_clint];
    reduce_regs; reflexivity.
Qed.

Lemma get_mtimecmp_runs fallback s :
  exists tr, sail_run (with_registers fallback) (Sail.get_hart_mtimecmp tt) s
    (ST.register_lookup r_mtimecmp s) s tr.
Proof.
  eexists. eapply run_sail_sound with (fuel := 4%nat).
  cbn [Sail.get_hart_mtimecmp Sail.clint_get_hart_mtimecmp Sail.plat_have_clint];
    reduce_regs; reflexivity.
Qed.

Lemma msi_pending_runs fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.machine_software_interrupt_pending tt) s
    (or_vec (access_vec_dec (ST.register_lookup r_msip s) 0)
            (ST.register_lookup r_sig_msip s)) s tr.
Proof.
  eexists. eapply run_sail_sound with (fuel := 8%nat).
  cbn [Sail.machine_software_interrupt_pending
       Sail.clint_machine_software_interrupt_pending
       Sail.sig_machine_software_interrupt_pending
       Sail.plat_have_clint Sail.plat_have_sig]; reduce_regs; reflexivity.
Qed.

(* Closed extension queries used by update_mip.  These are small targeted
   evaluations, not reductions over the whole run relation. *)
Lemma H_false : Sail.currentlyEnabled ST.Ext_H = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Lemma Sstc_true : Sail.currentlyEnabled ST.Ext_Sstc = ST.returnM true.
Proof. vm_compute. reflexivity. Qed.

Lemma Sscofpmf_false : Sail.currentlyEnabled ST.Ext_Sscofpmf = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Lemma stce_disabled_runs fallback s
    (Hstce : @eq_vec 1
      (Sail._get_MEnvcfg_STCE (ST.register_lookup r_menvcfg s)) ('b"1") = false) :
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Sstc)
      (ST.Defs.bind (ST.Defs.read_reg r_menvcfg)
        (fun w => ST.returnM (@eq_vec 1 (Sail._get_MEnvcfg_STCE w) ('b"1")))))
    s false s tr.
Proof.
  rewrite Sstc_true. unfold ST.Defs.and_boolM.
  eapply bind_exists. { apply return_runs. }
  cbn beta iota.
  eapply bind_exists. { apply read_reg_runs. }
  cbn beta. rewrite Hstce. apply return_runs.
Qed.

Definition sail_platform_mask : mword 64 :=
  Sail._update_Minterrupts_LCOFI
    (Sail._update_Minterrupts_SGEI
      (Sail._update_Minterrupts_STI
        (Sail._update_Minterrupts_SSI
          (Sail._update_Minterrupts_SEI
            (Sail._update_Minterrupts_MTI
              (Sail._update_Minterrupts_MSI
                (Sail._update_Minterrupts_MEI
                  (Sail.Mk_Minterrupts (Sail.ones 64))
                  (Sail.bool_to_bit Sail.plat_has_mei))
                (Sail.bool_to_bit Sail.plat_has_msi))
              (Sail.bool_to_bit Sail.plat_has_mti))
            (Sail.bool_to_bit Sail.plat_has_sei))
          (Sail.bool_to_bit Sail.plat_has_ssi))
        (Sail.bool_to_bit Sail.plat_has_sti))
      (Sail.bool_to_bit (Z.gtb Sail.geilen 0)))
    ('b"0").

Definition sail_supported_mask (i : mword 64) : mword 64 :=
  and_vec sail_platform_mask i.

Lemma supported_mask_zero : sail_supported_mask sail_zero64 = sail_zero64.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma supported_mask_runs fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.supported_interrupts_mask sail_zero64) s sail_zero64 s tr.
Proof.
  unfold Sail.supported_interrupts_mask.
  rewrite Sscofpmf_false.
  eapply bind_exists. { apply return_runs. }
  cbn beta iota.
  change (exists tr, sail_run (with_registers fallback)
    (ST.returnM (sail_supported_mask sail_zero64)) s sail_zero64 s tr).
  rewrite supported_mask_zero.
  apply return_runs.
Qed.

Lemma update_msi_zero :
  update_subrange_vec_dec sail_zero64 3 3 ('b"0") = sail_zero64.
Proof. vm_compute. reflexivity. Qed.

Lemma update_timer_zero :
  update_subrange_vec_dec sail_zero64 7 7 ('b"0") = sail_zero64.
Proof. vm_compute. reflexivity. Qed.

Lemma neq_zero : neq_vec sail_zero64 sail_zero64 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma or_zero_zero : or_vec ('b"0") ('b"0") = ('b"0").
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma stce_eq_false : @eq_vec 1 ('b"0") ('b"1") = false.
Proof. apply eq_vec_false_iff. intro H. vm_compute in H. discriminate H. Qed.

Lemma bool_to_bit_false : Sail.bool_to_bit false = ('b"0").
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

(* The timer/STCE branch of update_mip, isolated so the main proof does not
   reduce through the supervisor timer read unless STCE is enabled. *)
Definition sail_timer_branch (m hmt cm : mword 64) : ST.M (mword 64) :=
  ST.Defs.bind
    (ST.Defs.and_boolM (Sail.currentlyEnabled ST.Ext_Sstc)
      (ST.Defs.bind (ST.Defs.read_reg r_menvcfg)
        (fun w => ST.returnM (@eq_vec 1 (Sail._get_MEnvcfg_STCE w) ('b"1")))))
    (fun w => if w then
       ST.Defs.bind (ST.Defs.read_reg r_stimecmp) (fun w4 =>
         ST.returnM (update_subrange_vec_dec
           (update_subrange_vec_dec m 7 7
             (Sail.bool_to_bit (Sail.zopz0zIzJ_u hmt cm))) 5 5
           (Sail.bool_to_bit (Sail.zopz0zIzJ_u w4 cm))))
     else ST.returnM (update_subrange_vec_dec m 7 7
       (Sail.bool_to_bit (Sail.zopz0zIzJ_u hmt cm)))).

Lemma timer_branch_no_irq_runs fallback s m hmt cm
    (Htimer : Sail.zopz0zIzJ_u hmt cm = false)
    (Hstce : @eq_vec 1
      (Sail._get_MEnvcfg_STCE (ST.register_lookup r_menvcfg s)) ('b"1") = false) :
  exists tr, sail_run (with_registers fallback) (sail_timer_branch m hmt cm) s
    (update_subrange_vec_dec m 7 7 ('b"0")) s tr.
Proof.
  unfold sail_timer_branch. rewrite Htimer, bool_to_bit_false.
  eapply bind_exists with (v := false) (s1 := s).
  { apply stce_disabled_runs. exact Hstce. }
  cbn beta iota. apply return_runs.
Qed.

(* No pending interrupt bits.  The premises are exactly the branch outcomes
   used by update_mip:
   - mip is zero;
   - both machine-software pending inputs are zero;
   - mtimecmp <= mtime is false (so the timer bit is not raised);
   - menvcfg.STCE is zero (so the supervisor timer branch is off).
   Under these premises the generated update_mip runs to tt and its only
   state write stores zero back into mip. *)
Lemma update_mip_no_irq fallback s
    (Hmip : ST.register_lookup r_mip s = sail_zero64)
    (Hmsip : access_vec_dec (ST.register_lookup r_msip s) 0 = ('b"0"))
    (Hsig : ST.register_lookup r_sig_msip s = ('b"0"))
    (Htimer : Sail.zopz0zIzJ_u (ST.register_lookup r_mtimecmp s)
      (ST.register_lookup r_mtime s) = false)
    (Hstce : Sail._get_MEnvcfg_STCE (ST.register_lookup r_menvcfg s) = ('b"0")) :
  exists tr, sail_run (with_registers fallback) (Sail.update_mip tt) s tt
    (ST.register_set r_mip sail_zero64 s) tr.
Proof.
  unfold Sail.update_mip.
  eapply bind_exists with (v := ST.register_lookup r_mip s) (s1 := s).
  { apply read_reg_runs. }
  cbn beta. rewrite Hmip.
  eapply bind_exists with (v := ST.register_lookup r_mtime s) (s1 := s).
  { apply get_mtime_runs. }
  cbn beta.
  eapply bind_exists with (v := ST.register_lookup r_mtimecmp s) (s1 := s).
  { apply get_mtimecmp_runs. }
  cbn beta.
  eapply bind_exists with (v := ST.register_lookup r_mip s) (s1 := s).
  { apply read_reg_runs. }
  cbn beta. rewrite Hmip.
  eapply bind_exists with
    (v := or_vec (access_vec_dec (ST.register_lookup r_msip s) 0)
            (ST.register_lookup r_sig_msip s)) (s1 := s).
  { apply msi_pending_runs. }
  cbn beta. rewrite Hmsip, Hsig, or_zero_zero.
  cbn beta iota.
  cbn [Sail.plat_have_clint].
  rewrite update_msi_zero.
  eapply bind_exists with
    (v := update_subrange_vec_dec sail_zero64 7 7 ('b"0")) (s1 := s).
  { change (exists tr, sail_run (with_registers fallback)
      (sail_timer_branch sail_zero64 (ST.register_lookup r_mtimecmp s)
        (ST.register_lookup r_mtime s)) s
      (update_subrange_vec_dec sail_zero64 7 7 ('b"0")) s tr).
    apply timer_branch_no_irq_runs.
    - exact Htimer.
    - rewrite Hstce. apply stce_eq_false. }
  cbn beta iota.
  rewrite update_timer_zero.
  eapply bind_exists with (v := false) (s1 := s).
  { rewrite H_false. apply return_runs. }
  cbn beta iota.
  eapply bind_exists with (v := sail_zero64) (s1 := s).
  { apply return_runs. }
  cbn beta iota.
  eapply bind_exists with (v := sail_zero64) (s1 := s).
  { apply supported_mask_runs. }
  cbn beta iota.
  unfold ST.Defs.bind0.
  eapply bind_exists with
    (v := ST.register_lookup r_mip (ST.register_set r_mip sail_zero64 s))
    (s1 := ST.register_set r_mip sail_zero64 s).
  { eapply bind_exists with (v := tt)
      (s1 := ST.register_set r_mip sail_zero64 s).
    { apply write_reg_runs. }
    cbn beta. apply read_reg_runs. }
  cbn beta.
  rewrite register_lookup_set_same.
  rewrite neq_zero.
  cbn beta iota. apply return_runs.
Qed.

(* Quiescent interrupt dispatch.  getPendingSet short-circuits immediately
   when mie is zero, so no platform interrupt, mip read, delegation, or
   privilege-state branch is evaluated.  This is deliberately weaker than
   requiring mip = 0: the tested dispatch path only needs the enable mask to
   be empty. *)
Lemma zeros64_eq : Sail.zeros' 64 = sail_zero64.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma eq_zero_true : @eq_vec 64 sail_zero64 sail_zero64 = true.
Proof. apply eq_vec_true_iff. reflexivity. Qed.

Lemma getPendingSet_zero_runs fallback p s
    (Hmie : ST.register_lookup r_mie s = sail_zero64) :
  exists tr, sail_run (with_registers fallback) (Sail.getPendingSet p)
    s None s tr.
Proof.
  unfold Sail.getPendingSet.
  eapply bind_exists with (v := ST.register_lookup r_mie s) (s1 := s).
  { apply read_reg_runs. }
  cbn beta. rewrite Hmie, zeros64_eq, eq_zero_true.
  cbn beta iota. apply return_runs.
Qed.

Lemma dispatchInterrupt_zero_runs fallback p s
    (Hmie : ST.register_lookup r_mie s = sail_zero64) :
  exists tr, sail_run (with_registers fallback) (Sail.dispatchInterrupt p)
    s None s tr.
Proof.
  unfold Sail.dispatchInterrupt.
  eapply bind_exists with (v := None) (s1 := s).
  { apply getPendingSet_zero_runs. exact Hmie. }
  cbn beta iota. apply return_runs.
Qed.

(* The strict register view used by ActiveOpImm's run_hart_active premise. *)
Lemma dispatchInterrupt_quiescent_machine_runs base size s ram p
    (Hmie : ST.register_lookup r_mie s = sail_zero64) :
  exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt p) (s, ram) None (s, ram) tr.
Proof.
  destruct (dispatchInterrupt_zero_runs reject_effects p s Hmie) as [tr H].
  exists tr. now apply (register_run_embeds_into_ram_reads base size ram).
Qed.

Lemma dispatchInterrupt_quiescent_machine base size s ram
    (Hmie : ST.register_lookup r_mie s = sail_zero64) :
  exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.dispatchInterrupt ST.Machine) (s, ram) None (s, ram) tr.
Proof. apply dispatchInterrupt_quiescent_machine_runs. exact Hmie. Qed.

(* With Sdtrig fixed to No_reentrancy_support, the breakpoint reentrance
   query has no state effect and returns false for every privilege. *)
Lemma prevent_reentrance_breakpoint_any (p : ST.Privilege) :
  Sail.prevent_reentrance ST.TA_Breakpoint p = ST.returnM false.
Proof. destruct p; vm_compute; reflexivity. Qed.

Lemma prevent_reentrance_breakpoint_machine :
  Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine = ST.returnM false.
Proof. apply prevent_reentrance_breakpoint_any. Qed.

Lemma prevent_reentrance_breakpoint_runs fallback s p :
  exists tr, sail_run (with_registers fallback)
    (Sail.prevent_reentrance ST.TA_Breakpoint p) s false s tr.
Proof.
  rewrite prevent_reentrance_breakpoint_any. apply return_runs.
Qed.

Lemma prevent_reentrance_breakpoint_runs_ram base size s ram p :
  exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint p) (s, ram) false (s, ram) tr.
Proof.
  destruct (prevent_reentrance_breakpoint_runs reject_effects s p) as [tr H].
  exists tr. now apply (register_run_embeds_into_ram_reads base size ram).
Qed.

Lemma prevent_reentrance_breakpoint_machine_runs fallback s :
  exists tr, sail_run (with_registers fallback)
    (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine) s false s tr.
Proof. apply prevent_reentrance_breakpoint_runs. Qed.

Lemma prevent_reentrance_breakpoint_machine_runs_ram base size s ram :
  exists tr, sail_run (registers_and_ram_reads base size)
    (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
    (s, ram) false (s, ram) tr.
Proof. apply prevent_reentrance_breakpoint_runs_ram. Qed.

(* Architectural frame for the no-pending case.  The final state is the
   register-set result, but every register lookup agrees with the input. *)
Lemma update_mip_state_preserves_mip s
    (Hmip : ST.register_lookup r_mip s = sail_zero64) :
  ST.register_lookup r_mip (ST.register_set r_mip sail_zero64 s) =
  ST.register_lookup r_mip s.
Proof.
  rewrite register_lookup_set_same. symmetry. exact Hmip.
Qed.

Lemma update_mip_state_lookup_other r s
    (Hr : ST.register_beq r r_mip = false) :
  ST.register_lookup r (ST.register_set r_mip sail_zero64 s) =
  ST.register_lookup r s.
Proof.
  eapply register_lookup_set_other. exact Hr.
Qed.

Lemma update_mip_state_preserves_misa s :
  ST.register_lookup r_misa (ST.register_set r_mip sail_zero64 s) =
  ST.register_lookup r_misa s.
Proof. apply update_mip_state_lookup_other. reflexivity. Qed.

Lemma update_mip_state_preserves_mcycle s :
  ST.register_lookup r_mcycle (ST.register_set r_mip sail_zero64 s) =
  ST.register_lookup r_mcycle s.
Proof. apply update_mip_state_lookup_other. reflexivity. Qed.

Lemma update_mip_state_preserves_mtime s :
  ST.register_lookup r_mtime (ST.register_set r_mip sail_zero64 s) =
  ST.register_lookup r_mtime s.
Proof. apply update_mip_state_lookup_other. reflexivity. Qed.

Lemma update_mip_state_preserves_mtimecmp s :
  ST.register_lookup r_mtimecmp (ST.register_set r_mip sail_zero64 s) =
  ST.register_lookup r_mtimecmp s.
Proof. apply update_mip_state_lookup_other. reflexivity. Qed.

Lemma update_mip_state_preserves_menvcfg s :
  ST.register_lookup r_menvcfg (ST.register_set r_mip sail_zero64 s) =
  ST.register_lookup r_menvcfg s.
Proof. apply update_mip_state_lookup_other. reflexivity. Qed.

Lemma update_mip_state_preserves_pc s :
  ST.register_lookup r_pc (ST.register_set r_mip sail_zero64 s) =
  ST.register_lookup r_pc s.
Proof. apply update_mip_state_lookup_other. reflexivity. Qed.

Lemma update_mip_state_preserves_priv s :
  ST.register_lookup r_priv (ST.register_set r_mip sail_zero64 s) =
  ST.register_lookup r_priv s.
Proof. apply update_mip_state_lookup_other. reflexivity. Qed.

(* Packaged frame: the generated no-pending update runs to tt; mip is
   logically unchanged, and every other register is unchanged by the final
   write.  update_mip contains no memory/bus effect, so with_registers never
   invokes the fallback handler in this run. *)
Theorem update_mip_no_irq_frame fallback s
    (Hmip : ST.register_lookup r_mip s = sail_zero64)
    (Hmsip : access_vec_dec (ST.register_lookup r_msip s) 0 = ('b"0"))
    (Hsig : ST.register_lookup r_sig_msip s = ('b"0"))
    (Htimer : Sail.zopz0zIzJ_u (ST.register_lookup r_mtimecmp s)
      (ST.register_lookup r_mtime s) = false)
    (Hstce : Sail._get_MEnvcfg_STCE (ST.register_lookup r_menvcfg s) = ('b"0")) :
  exists tr,
    sail_run (with_registers fallback) (Sail.update_mip tt) s tt
      (ST.register_set r_mip sail_zero64 s) tr /\
    ST.register_lookup r_mip (ST.register_set r_mip sail_zero64 s) =
      ST.register_lookup r_mip s /\
    (forall r, ST.register_beq r r_mip = false ->
      ST.register_lookup r (ST.register_set r_mip sail_zero64 s) =
      ST.register_lookup r s).
Proof.
  destruct (update_mip_no_irq fallback s Hmip Hmsip Hsig Htimer Hstce)
    as [tr Hrun].
  exists tr. split; [exact Hrun|]. split.
  - now apply update_mip_state_preserves_mip.
  - intros r Hr. now apply update_mip_state_lookup_other.
Qed.
