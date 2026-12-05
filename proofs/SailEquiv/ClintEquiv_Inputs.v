From Stdlib Require Import ZArith.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import FloatOps CSR.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun XRegBridge
  ClockBridge SailPostlude SailIrqUpdate PmpEquivTor MacroSchedule ClintEquiv_Profile.

Open Scope Z_scope.

(** The CLINT inputs to an architectural step use the pre-step clock.
    External interrupt pins and WFI exit are supplied separately. *)
Record R_clint_step_inputs (mtime : word64) (irqs : IrqLines) (s : ST.regstate) : Prop := {
  R_clint_input_mtime : mtime = ST.register_lookup sail_mtime_reg s;
  R_clint_input_mtip : irq_mtip irqs =
    @Sail.zopz0zIzJ_u 64 (ST.register_lookup r_mtimecmp s) (ST.register_lookup r_mtime s);
  R_clint_input_msip :
    @Operators_mwords.access_vec_dec 32 (ST.register_lookup r_msip s) 0 =
      bool_to_bv 1 (irq_msip irqs)
}.

Lemma clint_hart_zero_step_inputs st s meip seip exit_wait :
  R_clint_hart_zero st s ->
  R_clint_step_inputs (clint_mtime st)
    (with_wfi_exit (mkIrqLines (clint_get_msip st 0) (clint_get_mtip st 0) meip seip)
      exit_wait) s.
Proof.
  intros [Hmsip Hcmp Htime]. constructor.
  - symmetry. exact Htime.
  - change (clint_get_mtip st 0 =
      @Sail.zopz0zIzJ_u 64 (ST.register_lookup r_mtimecmp s)
        (ST.register_lookup sail_mtime_reg s)).
    rewrite Hcmp, Htime. unfold clint_get_mtip, Sail.zopz0zIzJ_u.
    rewrite !sail_uint_unsigned. apply bool_decide_Zle.
  - change (@Operators_mwords.access_vec_dec 32 (ST.register_lookup r_msip s) 0 =
      bool_to_bv 1 (clint_get_msip st 0)).
    rewrite Hmsip. destruct (clint_get_msip st 0); apply bv_eq; reflexivity.
Qed.

Lemma sail_clint_virt_step_inputs ram_size sys s exit_wait :
  R_clint_hart_zero (sys_clint sys) s ->
  R_clint_step_inputs (clint_mtime (sys_clint sys))
    (with_wfi_exit (derive_irqs (sail_clint_virt_config ram_size) sys 0) exit_wait) s.
Proof.
  unfold derive_irqs. apply clint_hart_zero_step_inputs.
Qed.

Lemma sail_clint_exec_step_inputs ram_size esys s exit_wait :
  R_clint_hart_zero (esys_clint esys) s ->
  R_clint_step_inputs (clint_mtime (esys_clint esys))
    (with_wfi_exit (exec_derive_irqs (sail_clint_virt_config ram_size) esys 0) exit_wait) s.
Proof.
  unfold exec_derive_irqs. apply clint_hart_zero_step_inputs.
Qed.

(** The generated machine-software input also includes the signal device.
    With a clear signal MSIP, the generated reads return the common inputs. *)
Theorem sail_clint_step_inputs_reads fallback mtime irqs s :
  R_clint_step_inputs mtime irqs s ->
  ST.register_lookup r_sig_msip s = bool_to_bv 1 false ->
  (exists tr, sail_run (with_registers fallback) (Sail.get_mtime tt) s mtime s tr) /\
  (exists tr, sail_run (with_registers fallback) (Sail.machine_software_interrupt_pending tt)
    s (bool_to_bv 1 (irq_msip irqs)) s tr).
Proof.
  intros [Htime _ Hmsip] Hsig. split.
  - rewrite Htime. apply get_mtime_runs.
  - destruct (msi_pending_runs fallback s) as [tr Hrun].
    rewrite Hmsip, Hsig in Hrun.
    assert (Hor :
      @or_vec 1 (bool_to_bv 1 (irq_msip irqs)) (bool_to_bv 1 false) =
        bool_to_bv 1 (irq_msip irqs)).
    { destruct (irq_msip irqs); apply bv_eq; reflexivity. }
    rewrite Hor in Hrun. now exists tr.
Qed.

Definition sail_clint_virt_macro_input ram_size sys step_no exit_wait : macro_input :=
  {| input_irqs := derive_irqs (sail_clint_virt_config ram_size) sys 0;
     input_mtime := clint_mtime (sys_clint sys);
     input_step_no := step_no;
     input_exit_wait := exit_wait;
     input_tick := fun _ => true |}.

Theorem sail_clint_virt_macro_input_agrees ram_size sys step_no exit_wait s :
  R_clint_hart_zero (sys_clint sys) s ->
  let i := sail_clint_virt_macro_input ram_size sys step_no exit_wait in
  macro_clock_inputs_agree i s /\
  R_clint_step_inputs (input_mtime i) (input_hart_irqs i) s.
Proof.
  intro Hclint. split.
  - split.
    + intro waiting. reflexivity.
    + symmetry. exact (R_clint_mtime _ _ Hclint).
  - apply sail_clint_virt_step_inputs. exact Hclint.
Qed.

Definition virt_clint_advance (_ : macro_input) (before after : SysState) : Prop :=
  after = BuildSysState (sys_harts before) (sys_rom before) (sys_ram before)
    (clint_tick (sys_clint before)) (sys_plic before) (sys_uart before) (sys_blk before) (sys_sig before).

Lemma virt_clint_advance_sys_step `{FloatOps} board input before after :
  virt_clint_advance input before after ->
  sys_step board before EvSilent after.
Proof. unfold virt_clint_advance. intros ->. apply Sys_ClintTick. Qed.

(* Relate the board's pure post-CPU device tick to the actual generated
   clock effects, retaining the board's other device and RAM state. *)
Theorem sail_clint_virt_advance fallback input before s :
  R_clint_hart_zero (sys_clint before) s ->
  exists after tr,
    virt_clint_advance input before after /\
    sail_run (with_registers fallback) (Sail.tick_clock tt)
      s tt (tick_clock_state s) tr /\
    R_clint_hart_zero (sys_clint after) (tick_clock_state s).
Proof.
  intro Hclint.
  destruct (sail_tick_clock_exact fallback s) as [tr Htick].
  eexists _, tr. split; [reflexivity |]. split; [exact Htick |].
  now apply clint_clock_tick_preserves_R_hart_zero.
Qed.

Lemma sail_read_csr_time_from_clock fallback s :
  Sail.privLevel_is_virtual (ST.register_lookup ClockBridge.sail_priv_reg s) = false ->
  exists tr,
    sail_run (with_registers fallback) (Sail.read_CSR (Z_to_bv 12 0xc01))
      s (ST.register_lookup sail_mtime_reg s) s tr.
Proof.
  intro Hpriv.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.get_mtime tt) (fun time =>
      ST.Defs.bind (Sail.inVirtualPrivilege tt) (fun virt =>
        ST.Defs.bind
          (if virt then ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.htimedelta))
            (fun delta => ST.returnM (subrange_vec_dec delta (Z.sub Sail.xlen 1) 0))
           else ST.returnM (Sail.zeros' 64))
          (fun delta => ST.returnM (add_vec (subrange_vec_dec time (Z.sub Sail.xlen 1) 0) delta)))))
    s (ST.register_lookup sail_mtime_reg s) s tr).
  destruct (get_mtime_runs fallback s) as [tm Htime].
  destruct (SailPostlude.sail_read_reg_runs fallback s ClockBridge.sail_priv_reg) as [tp Hp].
  eexists. eapply sail_run_bind; [exact Htime |].
  unfold Sail.inVirtualPrivilege.
  eapply sail_run_bind.
  { eapply sail_run_bind; [exact Hp | constructor]. }
  rewrite Hpriv. cbn beta iota zeta.
  assert (Hword : add_vec
    (subrange_vec_dec (ST.register_lookup sail_mtime_reg s) (Z.sub Sail.xlen 1) 0)
    (Sail.zeros' 64) = ST.register_lookup sail_mtime_reg s).
  { assert (Hzero : Sail.zeros' 64 = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
    rewrite Hzero.
    change (bv_add (bv_extract 0 64 (ST.register_lookup sail_mtime_reg s))
      (Z_to_bv 64 0) = ST.register_lookup sail_mtime_reg s).
    apply bv_eq. rewrite bv_add_unsigned, bv_extract_0_unsigned.
    change (bv_wrap 64 (bv_wrap 64 (bv_unsigned (ST.register_lookup sail_mtime_reg s)) + 0) =
      bv_unsigned (ST.register_lookup sail_mtime_reg s)).
    rewrite Z.add_0_r.
    pose proof (bv_wrap_small 64 _
      (bv_unsigned_in_range 64 (ST.register_lookup sail_mtime_reg s))) as Hun.
    transitivity (bv_wrap 64 (bv_unsigned (ST.register_lookup sail_mtime_reg s)));
      [f_equal; exact Hun | exact Hun]. }
  eapply sail_run_bind; [constructor |].
  cbn beta.
  change (ST.register_lookup sail_mtime_reg s) with (ST.register_lookup r_mtime s) in Hword.
  rewrite Hword. constructor.
Qed.

Theorem csr_time_read_uses_common_pre_step_clock cfg cs priv irqs mtime fallback s :
  R_clint_step_inputs mtime irqs s ->
  counter_accessible cs priv 1 = true ->
  Sail.privLevel_is_virtual (ST.register_lookup ClockBridge.sail_priv_reg s) = false ->
  csr_read cfg cs priv irqs mtime (Z_to_bv 12 0xc01) = Some mtime /\
  exists tr, sail_run (with_registers fallback)
    (Sail.read_CSR (Z_to_bv 12 0xc01)) s mtime s tr.
Proof.
  intros Hinputs Haccess Hpriv. split.
  - destruct priv.
    all: lazymatch type of Haccess with
    | counter_accessible _ ?p _ = true =>
        change ((if counter_accessible cs p 1 then Some mtime else None) = Some mtime)
    end; now rewrite Haccess.
  - rewrite (R_clint_input_mtime _ _ _ Hinputs).
    now apply sail_read_csr_time_from_clock.
Qed.
