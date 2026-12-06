(** * Execution-body equivalence for [ECALL] and [EBREAK]

    This file relates the generated Sail instruction bodies

      [Sail.execute (ST.ECALL tt)] and [Sail.execute (ST.EBREAK tt)]

    to the handwritten trap-entry rules [Step_ECALL] and [Step_EBREAK] in
    [src/ISA/Hart.v], and it relates the Sail machine trap handler to the
    handwritten [take_trap] body.  The results are body-level, in the same
    sense as [PrivEquiv_MretSret] and [FenceEquiv]:

      - the Sail instruction body only reads [cur_privilege] (and [PC] for
        [EBREAK]) and returns a [Trap] result; it does not advance [PC] or
        bump the retirement counters;
      - the handwritten [hart_step] rule installs the trap target and applies
        [apply_trap] (including the counter/wait/reservation suffix);
      - the Sail trap handler run is compared with a body-level
        [take_trap]-only state, leaving the counter/wait/reservation effects
        to the surrounding pipeline.

    {b Source-level differences:}  the machine-handler comparison writes
    [mepc = pc] while RocqVM writes [legalize_epc pc], so the concrete
    [R_hart] theorems assume [legalize_epc (hart_pc h) = hart_pc h].  Sail's
    handler also writes [mstatus.MPV] and [mstatus.GVA]; the comparison
    assumes those bits are already clear, which is the machine synchronous
    profile. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable numbers bitvector.definitions
  bitvector.tactics.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import Ast CSR Hart.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailRunDeterminism SailIrqUpdate Bitfield TrapEquivEntry
  TrapEquivRegisters TrapEquivProjection TrapEquivMtiRun SailPostlude
  ClockBridge PCBridge XRegBridge MachineRegisterEquiv HartStateEquiv
  PrivEquiv_MretSret.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Import ListNotations.
Open Scope Z_scope.
Local Notation "m >>= k" := (ST.Defs.bind m k) (at level 50, left associativity).

(* [Step_ECall] and [Step_EBreak] are polymorphic in the floating-point
   operations instance.  The chosen instance is irrelevant to the integer
   trap body, so use the project instance. *)
Local Instance ecall_ebreak_float_ops : FloatOps.FloatOps := SailFloatOps.

(* ------------------------------------------------------------------ *)
(* Sail privilege register and exception contexts                     *)
(* ------------------------------------------------------------------ *)

Definition sail_priv_reg_eb : ST.register := ST.R_Privilege ST.cur_privilege.

Definition ecall_type (p : ST.Privilege) : ST.ExceptionType :=
  match p with
  | ST.User => ST.E_U_EnvCall tt
  | ST.Supervisor => ST.E_S_EnvCall tt
  | ST.Machine => ST.E_M_EnvCall tt
  | ST.VirtualUser => ST.E_U_EnvCall tt
  | ST.VirtualSupervisor => ST.E_VS_EnvCall tt
  end.

Definition ecall_ctx (p : ST.Privilege) : ST.ExceptionContext :=
  {| ST.ExceptionContext_trap := ecall_type p;
     ST.ExceptionContext_excinfo_is_gva := false;
     ST.ExceptionContext_excinfo := Sail.zeros' 64;
     ST.ExceptionContext_excinfo2 := None;
     ST.ExceptionContext_excinst := None;
     ST.ExceptionContext_excinst_offset := Sail.zeros' 5;
     ST.ExceptionContext_ext := None |}.

Definition ebreak_ctx (p : ST.Privilege) (pc : word64) : ST.ExceptionContext :=
  {| ST.ExceptionContext_trap := ST.E_Breakpoint ST.Brk_Software;
     ST.ExceptionContext_excinfo_is_gva := Sail.privLevel_is_virtual p;
     ST.ExceptionContext_excinfo := pc;
     ST.ExceptionContext_excinfo2 := None;
     ST.ExceptionContext_excinst := None;
     ST.ExceptionContext_excinst_offset := Sail.zeros' 5;
     ST.ExceptionContext_ext := None |}.

Lemma sail_execute_ECALL_runs (s : ST.regstate) (p : ST.Privilege) :
  ST.register_lookup sail_priv_reg_eb s = p ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.execute (ST.ECALL tt)) s
    (ST.Trap (p, ecall_ctx p, ST.register_lookup sail_pc_reg s)) s tr.
Proof.
  intro H.
  eexists.
  eapply run_sail_sound with (fuel := 5%nat).
  change (Sail.execute (ST.ECALL tt)) with (Sail.execute_ECALL tt).
  unfold Sail.execute_ECALL, ecall_ctx, ecall_type.
  cbn [run_sail with_registers reject_effects ST.Defs.bind ST.Defs.bind0
       ST.Interface.iMon_bind ST.Defs.read_reg ST.Defs.write_reg
       ST.returnM ST.Defs.returnm Sail.trap].
  unfold sail_priv_reg_eb in H. rewrite H.
  destruct p; reflexivity.
Qed.

Lemma sail_execute_EBREAK_runs (s : ST.regstate) (p : ST.Privilege) :
  ST.register_lookup sail_priv_reg_eb s = p ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.execute (ST.EBREAK tt)) s
    (ST.Trap (p, ebreak_ctx p (ST.register_lookup sail_pc_reg s),
        ST.register_lookup sail_pc_reg s)) s tr.
Proof.
  intro H.
  eexists.
  eapply run_sail_sound with (fuel := 6%nat).
  change (Sail.execute (ST.EBREAK tt)) with (Sail.execute_EBREAK tt).
  unfold Sail.execute_EBREAK, ebreak_ctx, Sail.exception_context.
  cbn [run_sail with_registers reject_effects ST.Defs.bind ST.Defs.bind0
       ST.Interface.iMon_bind ST.Defs.read_reg ST.Defs.write_reg
       ST.returnM ST.Defs.returnm Sail.trap Sail.inVirtualPrivilege
       Sail.privLevel_is_virtual].
  unfold sail_priv_reg_eb in H. rewrite H.
  destruct p; reflexivity.
Qed.

(* The Sail instruction bodies only read registers.  In particular the
   explicit [Trap] result leaves the architectural state unchanged. *)

Lemma sail_ECALL_body_preserves_R_hart h s tr :
  R_hart h s ->
  sail_run (with_registers reject_effects)
    (Sail.execute (ST.ECALL tt)) s
    (ST.Trap (ST.register_lookup sail_priv_reg_eb s,
       ecall_ctx (ST.register_lookup sail_priv_reg_eb s),
       ST.register_lookup sail_pc_reg s)) s tr ->
  R_hart h s.
Proof. intros Hh _. exact Hh. Qed.

Lemma sail_EBREAK_body_preserves_R_hart h s tr :
  R_hart h s ->
  sail_run (with_registers reject_effects)
    (Sail.execute (ST.EBREAK tt)) s
    (ST.Trap (ST.register_lookup sail_priv_reg_eb s,
       ebreak_ctx (ST.register_lookup sail_priv_reg_eb s)
         (ST.register_lookup sail_pc_reg s),
       ST.register_lookup sail_pc_reg s)) s tr ->
  R_hart h s.
Proof. intros Hh _. exact Hh. Qed.

(* ------------------------------------------------------------------ *)
(* Exception code and trap-word bridges                               *)
(* ------------------------------------------------------------------ *)

Definition ecall_exception (p : PrivilegeMode) : Exception :=
  match p with
  | PrivU => ExcECallU
  | PrivS => ExcECallS
  | PrivM => ExcECallM
  end.

Lemma ecall_exception_code_range (p : PrivilegeMode) :
  0 <= exception_code (ecall_exception p) < 64.
Proof. destruct p; cbn; lia. Qed.

Lemma ebreak_exception_code_range :
  0 <= exception_code ExcBreakpoint < 64.
Proof. cbn. lia. Qed.

Lemma ecall_cause_bits (p : PrivilegeMode) :
  Sail.trapCause_bits
    (ST.Exception (ecall_ctx (sail_privilege_of p))) =
  Z_to_bv 6 (exception_code (ecall_exception p)).
Proof. destruct p; vm_compute; reflexivity. Qed.

Lemma ebreak_cause_bits (p : ST.Privilege) (pc : word64) :
  Sail.trapCause_bits (ST.Exception (ebreak_ctx p pc)) = Z_to_bv 6 3.
Proof. vm_compute; reflexivity. Qed.

Lemma ecall_tval_zero (p : ST.Privilege) :
  Sail.tval (Sail.xtval_exception_value (ecall_type p) (Sail.zeros' 64)) =
  Z_to_bv 64 0.
Proof.
  destruct p; apply bv_eq; reflexivity.
Qed.

Lemma ebreak_tval_pc (p : ST.Privilege) (pc : word64) :
  Sail.tval (Sail.xtval_exception_value (ST.E_Breakpoint ST.Brk_Software) pc) =
  pc.
Proof. vm_compute; reflexivity. Qed.

Lemma ecall_not_interrupt (p : ST.Privilege) :
  Sail.trapCause_is_interrupt (ST.Exception (ecall_ctx p)) = false.
Proof. reflexivity. Qed.

Lemma ebreak_not_interrupt (p : ST.Privilege) (pc : word64) :
  Sail.trapCause_is_interrupt (ST.Exception (ebreak_ctx p pc)) = false.
Proof. reflexivity. Qed.

Lemma ecall_mcause_is_interrupt_zero (pm : PrivilegeMode) :
  Sail._get_Mcause_IsInterrupt
    (Z_to_bv 64 (exception_code (ecall_exception pm))) = Z_to_bv 1 0.
Proof. destruct pm; vm_compute; reflexivity. Qed.

Lemma ebreak_mcause_is_interrupt_zero :
  Sail._get_Mcause_IsInterrupt (Z_to_bv 64 3) = Z_to_bv 1 0.
Proof. vm_compute; reflexivity. Qed.

(* Generic synchronous [mtvec] entry facts. *)

Lemma tvec_addr_sync_direct (tvec c : mword 64) :
  _get_Mtvec_Mode tvec = Z_to_bv 2 0 ->
  tvec_addr tvec c = Some (bv_and tvec (bv_not (Z_to_bv 64 3))).
Proof.
  intro Hmode. unfold tvec_addr. rewrite Hmode.
  cbn [trapVectorMode_forwards]. rewrite mtvec_base_eq. reflexivity.
Qed.

Lemma tvec_addr_sync_vectored (tvec c : mword 64) :
  _get_Mtvec_Mode tvec = Z_to_bv 2 1 ->
  _get_Mcause_IsInterrupt c = Z_to_bv 1 0 ->
  tvec_addr tvec c = Some (bv_and tvec (bv_not (Z_to_bv 64 3))).
Proof.
  intros Hmode His. unfold tvec_addr. rewrite Hmode.
  cbn [trapVectorMode_forwards]. rewrite His. cbn.
  rewrite mtvec_base_eq. reflexivity.
Qed.

Lemma trap_vector_pc_sync (tvec : mword 64) (code : Z) :
  trap_vector_pc tvec false code = bv_and tvec (bv_not (Z_to_bv 64 3)).
Proof. unfold trap_vector_pc. cbn. reflexivity. Qed.

Lemma tvec_addr_sync_direct_agrees (tvec c : mword 64) (code : Z) :
  _get_Mtvec_Mode tvec = Z_to_bv 2 0 ->
  tvec_addr tvec c = Some (trap_vector_pc tvec false code).
Proof.
  intro Hmode. rewrite (tvec_addr_sync_direct tvec c Hmode).
  rewrite trap_vector_pc_sync. reflexivity.
Qed.

Lemma tvec_addr_sync_vectored_agrees (tvec c : mword 64) (code : Z) :
  _get_Mtvec_Mode tvec = Z_to_bv 2 1 ->
  _get_Mcause_IsInterrupt c = Z_to_bv 1 0 ->
  tvec_addr tvec c = Some (trap_vector_pc tvec false code).
Proof.
  intros Hmode His.
  rewrite (tvec_addr_sync_vectored tvec c Hmode His).
  rewrite trap_vector_pc_sync. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Handwritten [Step_ECALL] and [Step_EBREAK]                          *)
(* ------------------------------------------------------------------ *)

Section StepRules.
Context `{HF : FloatOps.FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64).

Lemma step_ecall_exact h txns len raw tlb1 ic1
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns
      (FetchOk len raw (Some I_ECall) tlb1 ic1)) :
  let exc :=
    match hart_priv h with
    | PrivU => ExcECallU
    | PrivS => ExcECallS
    | PrivM => ExcECallM
    end in
  hart_step cfg irqs mtime h (HBus txns)
    (apply_trap (set_icache (set_tlb h tlb1) ic1) false
      (exception_code exc) (Z_to_bv 64 0)).
Proof.
  eapply Step_ECall; eassumption.
Qed.

Lemma step_ebreak_exact h txns len raw tlb1 ic1
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns
      (FetchOk len raw (Some I_EBreak) tlb1 ic1)) :
  hart_step cfg irqs mtime h (HBus txns)
    (apply_trap (set_icache (set_tlb h tlb1) ic1) false
      (exception_code ExcBreakpoint) (hart_pc h)).
Proof.
  eapply Step_EBreak; eassumption.
Qed.

End StepRules.

(* ------------------------------------------------------------------ *)
(* Machine trap-entry field correspondence                            *)
(* ------------------------------------------------------------------ *)

Lemma ecall_trap_entry_mcause h tval (Hpriv : hart_priv h = PrivM) :
  csr_mcause (hart_csr (apply_trap h false
    (exception_code (ecall_exception (hart_priv h))) tval)) =
  Z_to_bv 64 (exception_code (ecall_exception (hart_priv h))).
Proof.
  rewrite TrapEquivEntry.apply_trap_machine_mcause by exact Hpriv.
  unfold trap_cause_word. reflexivity.
Qed.

Lemma ebreak_trap_entry_mcause h tval (Hpriv : hart_priv h = PrivM) :
  csr_mcause (hart_csr (apply_trap h false
    (exception_code ExcBreakpoint) tval)) =
  Z_to_bv 64 3.
Proof.
  rewrite TrapEquivEntry.apply_trap_machine_mcause by exact Hpriv.
  unfold trap_cause_word. vm_compute. reflexivity.
Qed.

Lemma ecall_trap_entry_mepc h tval (Hpriv : hart_priv h = PrivM) :
  csr_mepc (hart_csr (apply_trap h false
    (exception_code (ecall_exception (hart_priv h))) tval)) =
  legalize_epc (hart_pc h).
Proof. apply TrapEquivProjection.apply_trap_machine_mepc. exact Hpriv. Qed.

Lemma ebreak_trap_entry_mepc h tval (Hpriv : hart_priv h = PrivM) :
  csr_mepc (hart_csr (apply_trap h false
    (exception_code ExcBreakpoint) tval)) =
  legalize_epc (hart_pc h).
Proof. apply TrapEquivProjection.apply_trap_machine_mepc. exact Hpriv. Qed.

Lemma ecall_trap_entry_mtval h tval (Hpriv : hart_priv h = PrivM) :
  csr_mtval (hart_csr (apply_trap h false
    (exception_code (ecall_exception (hart_priv h))) tval)) = tval.
Proof. apply TrapEquivProjection.apply_trap_machine_mtval. exact Hpriv. Qed.

Lemma ebreak_trap_entry_mtval h tval (Hpriv : hart_priv h = PrivM) :
  csr_mtval (hart_csr (apply_trap h false
    (exception_code ExcBreakpoint) tval)) = tval.
Proof. apply TrapEquivProjection.apply_trap_machine_mtval. exact Hpriv. Qed.

Lemma ecall_trap_entry_priv h tval (Hpriv : hart_priv h = PrivM) :
  hart_priv (apply_trap h false
    (exception_code (ecall_exception (hart_priv h))) tval) = PrivM.
Proof. apply TrapEquivProjection.apply_trap_machine_priv. exact Hpriv. Qed.

Lemma ebreak_trap_entry_priv h tval (Hpriv : hart_priv h = PrivM) :
  hart_priv (apply_trap h false
    (exception_code ExcBreakpoint) tval) = PrivM.
Proof. apply TrapEquivProjection.apply_trap_machine_priv. exact Hpriv. Qed.

Lemma ecall_trap_entry_pc_direct h tval
    (Hpriv : hart_priv h = PrivM)
    (Hmode : bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0) :
  tvec_addr (csr_mtvec (hart_csr h))
    (Z_to_bv 64 (exception_code (ecall_exception (hart_priv h)))) =
  Some (hart_pc (apply_trap h false
    (exception_code (ecall_exception (hart_priv h))) tval)).
Proof.
  rewrite TrapEquivEntry.apply_trap_machine_pc by exact Hpriv.
  rewrite (tvec_addr_sync_direct_agrees _ _
    (exception_code (ecall_exception (hart_priv h)))).
  - reflexivity.
  - rewrite TrapEquivEntry.get_Mtvec_Mode_extract. exact Hmode.
Qed.

Lemma ecall_trap_entry_pc_vectored h tval
    (Hpriv : hart_priv h = PrivM)
    (Hmode : bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) :
  tvec_addr (csr_mtvec (hart_csr h))
    (Z_to_bv 64 (exception_code (ecall_exception (hart_priv h)))) =
  Some (hart_pc (apply_trap h false
    (exception_code (ecall_exception (hart_priv h))) tval)).
Proof.
  rewrite TrapEquivEntry.apply_trap_machine_pc by exact Hpriv.
  rewrite (tvec_addr_sync_vectored_agrees _ _
    (exception_code (ecall_exception (hart_priv h)))).
  - reflexivity.
  - rewrite TrapEquivEntry.get_Mtvec_Mode_extract. exact Hmode.
  - apply ecall_mcause_is_interrupt_zero.
Qed.

Lemma ebreak_trap_entry_pc_direct h tval
    (Hpriv : hart_priv h = PrivM)
    (Hmode : bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0) :
  tvec_addr (csr_mtvec (hart_csr h)) (Z_to_bv 64 3) =
  Some (hart_pc (apply_trap h false (exception_code ExcBreakpoint) tval)).
Proof.
  rewrite TrapEquivEntry.apply_trap_machine_pc by exact Hpriv.
  rewrite (tvec_addr_sync_direct_agrees _ _ (exception_code ExcBreakpoint)).
  - reflexivity.
  - rewrite TrapEquivEntry.get_Mtvec_Mode_extract. exact Hmode.
Qed.

Lemma ebreak_trap_entry_pc_vectored h tval
    (Hpriv : hart_priv h = PrivM)
    (Hmode : bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) :
  tvec_addr (csr_mtvec (hart_csr h)) (Z_to_bv 64 3) =
  Some (hart_pc (apply_trap h false (exception_code ExcBreakpoint) tval)).
Proof.
  rewrite TrapEquivEntry.apply_trap_machine_pc by exact Hpriv.
  rewrite (tvec_addr_sync_vectored_agrees _ _ (exception_code ExcBreakpoint)).
  - reflexivity.
  - rewrite TrapEquivEntry.get_Mtvec_Mode_extract. exact Hmode.
  - apply ebreak_mcause_is_interrupt_zero.
Qed.

(* ------------------------------------------------------------------ *)
(* Generated machine trap handler: synchronous exception write block   *)
(* ------------------------------------------------------------------ *)

Definition sail_mcause_reg : ST.register := ST.R_bitvector_64 ST.mcause.
Definition sail_mstatus_reg : ST.register := ST.R_bitvector_64 ST.mstatus.
Definition sail_mepc_reg : ST.register := ST.R_bitvector_64 ST.mepc.
Definition sail_mtval_reg : ST.register := ST.R_bitvector_64 ST.mtval.
Definition sail_mtval2_reg : ST.register := ST.R_bitvector_64 ST.mtval2.
Definition sail_mtinst_reg : ST.register := ST.R_bitvector_64 ST.mtinst.

Definition sync_write_fragment (cause : mword 6) (tv : word64) (pc : word64) : ST.M unit :=
  ST.Defs.read_reg sail_mcause_reg >>= fun m =>
  ST.Defs.write_reg sail_mcause_reg
    (MachineWord.update_slice m 63 (Z_to_bv 1 0)) >>= fun _ =>
  ST.Defs.read_reg sail_mcause_reg >>= fun m1 =>
  ST.Defs.write_reg sail_mcause_reg
    (MachineWord.update_slice m1 0 (Sail.zero_extend' 63 cause)) >>= fun _ =>
  ST.Defs.read_reg sail_mstatus_reg >>= fun x2 =>
  ST.Defs.read_reg sail_mstatus_reg >>= fun x3 =>
  ST.Defs.write_reg sail_mstatus_reg
    (MachineWord.update_slice x2 7 (Sail._get_Mstatus_MIE x3)) >>= fun _ =>
  ST.Defs.read_reg sail_mstatus_reg >>= fun x4 =>
  ST.Defs.write_reg sail_mstatus_reg
    (MachineWord.update_slice x4 3 (Z_to_bv 1 0)) >>= fun _ =>
  ST.Defs.read_reg sail_mstatus_reg >>= fun x5 =>
  ST.Defs.read_reg sail_priv_reg_eb >>= fun x6 =>
  ST.Defs.write_reg sail_mstatus_reg
    (MachineWord.update_slice x5 11 (Sail.privLevel_to_bits x6)) >>= fun _ =>
  ST.Defs.read_reg sail_mstatus_reg >>= fun x7 =>
  (Sail.inVirtualPrivilege tt) >>= fun x8 =>
  ST.Defs.write_reg sail_mstatus_reg
    (MachineWord.update_slice x7 39 (Sail.bool_to_bit x8)) >>= fun _ =>
  ST.Defs.read_reg sail_mstatus_reg >>= fun x9 =>
  ST.Defs.write_reg sail_mstatus_reg
    (MachineWord.update_slice x9 38 (Z_to_bv 1 0)) >>= fun _ =>
  ST.Defs.write_reg sail_mtval_reg tv >>= fun _ =>
  ST.Defs.write_reg sail_mtval2_reg (MachineWord.zeros 64) >>= fun _ =>
  ST.Defs.write_reg sail_mtinst_reg (MachineWord.zeros 64) >>= fun _ =>
  ST.Defs.write_reg sail_mepc_reg pc >>= fun _ =>
  ST.Defs.write_reg sail_priv_reg_eb ST.Machine.

Definition sync_post_mcause (s : ST.regstate) (cause : mword 6) : word64 :=
  let m := ST.register_lookup sail_mcause_reg s in
  let m1 := MachineWord.update_slice m 63 (Z_to_bv 1 0) in
  MachineWord.update_slice m1 0 (Sail.zero_extend' 63 cause).

Definition sync_post_mstatus (s : ST.regstate) : word64 :=
  let ms := ST.register_lookup sail_mstatus_reg s in
  let p := ST.register_lookup sail_priv_reg_eb s in
  let ms1 := MachineWord.update_slice ms 7 (Sail._get_Mstatus_MIE ms) in
  let ms2 := MachineWord.update_slice ms1 3 (Z_to_bv 1 0) in
  let ms3 := MachineWord.update_slice ms2 11 (Sail.privLevel_to_bits p) in
  let ms4 := MachineWord.update_slice ms3 39 (Sail.bool_to_bit (Sail.privLevel_is_virtual p)) in
  MachineWord.update_slice ms4 38 (Z_to_bv 1 0).

Definition sync_write_state (s : ST.regstate) (pc : word64) (cause : mword 6) (tv : word64) : ST.regstate :=
  let m := ST.register_lookup sail_mcause_reg s in
  let m1 := MachineWord.update_slice m 63 (Z_to_bv 1 0) in
  let m2 := MachineWord.update_slice m1 0 (Sail.zero_extend' 63 cause) in
  let ms := ST.register_lookup sail_mstatus_reg s in
  let p := ST.register_lookup sail_priv_reg_eb s in
  let ms1 := MachineWord.update_slice ms 7 (Sail._get_Mstatus_MIE ms) in
  let ms2 := MachineWord.update_slice ms1 3 (Z_to_bv 1 0) in
  let ms3 := MachineWord.update_slice ms2 11 (Sail.privLevel_to_bits p) in
  let ms4 := MachineWord.update_slice ms3 39 (Sail.bool_to_bit (Sail.privLevel_is_virtual p)) in
  let ms5 := MachineWord.update_slice ms4 38 (Z_to_bv 1 0) in
  ST.register_set sail_priv_reg_eb ST.Machine
    (ST.register_set sail_mepc_reg pc
      (ST.register_set sail_mtinst_reg (MachineWord.zeros 64)
        (ST.register_set sail_mtval2_reg (MachineWord.zeros 64)
          (ST.register_set sail_mtval_reg tv
            (ST.register_set sail_mstatus_reg ms5
              (ST.register_set sail_mstatus_reg ms4
                (ST.register_set sail_mstatus_reg ms3
                  (ST.register_set sail_mstatus_reg ms2
                    (ST.register_set sail_mstatus_reg ms1
                      (ST.register_set sail_mcause_reg m2
                        (ST.register_set sail_mcause_reg m1 s))))))))))).

Lemma sync_write_fragment_exact_run (s : ST.regstate) (pc : word64)
    (cause : mword 6) (tv : word64) :
  exists tr, sail_run (with_registers reject_effects)
    (sync_write_fragment cause tv pc) s tt (sync_write_state s pc cause tv) tr.
Proof.
  eexists.
  unfold sync_write_fragment, sync_write_state.
  repeat frag_step.
  all: try (repeat (try (rewrite register_lookup_set_other by reflexivity);
                      try (rewrite register_lookup_set_same))).
  all: constructor.
Qed.

Lemma sync_write_state_mcause (s : ST.regstate) (pc : word64)
    (cause : mword 6) (tv : word64) :
  ST.register_lookup sail_mcause_reg (sync_write_state s pc cause tv) =
  sync_post_mcause s cause.
Proof.
  unfold sync_write_state, sync_post_mcause. cbn.
  repeat rewrite register_lookup_set_other by reflexivity.
  rewrite register_lookup_set_same. reflexivity.
Qed.

Lemma sync_write_state_mstatus (s : ST.regstate) (pc : word64)
    (cause : mword 6) (tv : word64) :
  ST.register_lookup sail_mstatus_reg (sync_write_state s pc cause tv) =
  sync_post_mstatus s.
Proof.
  unfold sync_write_state, sync_post_mstatus. cbn.
  repeat rewrite register_lookup_set_other by reflexivity.
  rewrite register_lookup_set_same. reflexivity.
Qed.

Lemma sync_write_state_mepc (s : ST.regstate) (pc : word64)
    (cause : mword 6) (tv : word64) :
  ST.register_lookup sail_mepc_reg (sync_write_state s pc cause tv) = pc.
Proof.
  unfold sync_write_state. cbn.
  repeat rewrite register_lookup_set_other by reflexivity.
  rewrite register_lookup_set_same. reflexivity.
Qed.

Lemma sync_write_state_mtval (s : ST.regstate) (pc : word64)
    (cause : mword 6) (tv : word64) :
  ST.register_lookup sail_mtval_reg (sync_write_state s pc cause tv) = tv.
Proof.
  unfold sync_write_state. cbn.
  repeat rewrite register_lookup_set_other by reflexivity.
  rewrite register_lookup_set_same. reflexivity.
Qed.

Lemma sync_write_state_priv (s : ST.regstate) (pc : word64)
    (cause : mword 6) (tv : word64) :
  ST.register_lookup sail_priv_reg_eb (sync_write_state s pc cause tv) = ST.Machine.
Proof.
  unfold sync_write_state. cbn.
  rewrite register_lookup_set_same. reflexivity.
Qed.

Lemma sync_write_state_preserves_mtvec (s : ST.regstate) (pc : word64)
    (cause : mword 6) (tv : word64) :
  ST.register_lookup TrapEquivEntry.sail_mtvec_reg (sync_write_state s pc cause tv) =
  ST.register_lookup TrapEquivEntry.sail_mtvec_reg s.
Proof.
  unfold sync_write_state. cbn.
  repeat rewrite register_lookup_set_other by reflexivity.
  reflexivity.
Qed.

Definition gen_sync_core (cause : mword 6) (tv : word64) (pc : word64)
    (tr : ST.ExceptionType) : ST.M (mword 64) :=
  ST.Defs.read_reg sail_priv_reg_eb >>= fun prev_priv =>
  ST.Defs.bind (Sail.match_icount_triggers prev_priv false) (fun _ =>
  ST.Defs.bind (sync_write_fragment cause tv pc) (fun _ =>
  ST.Defs.bind (Sail.currentlyEnabled ST.Ext_Sdtrig) (fun w13 =>
  ST.Defs.bind (if w13 then Sail.tcontrol_trap_into_mmode tt else ST.returnM tt) (fun _ =>
  ST.Defs.bind (Sail.track_trap ST.Machine false cause) (fun _ =>
  ST.Defs.bind (ST.Defs.read_reg sail_mcause_reg) (fun w14 =>
  ST.Defs.bind (Sail.prepare_trap_vector ST.Machine w14) (fun tvec =>
  ST.Defs.bind (Sail.match_etrigger_triggers tr prev_priv ST.Machine)
    (fun _ => ST.returnM tvec)))))))).

Lemma ce_sdtrig_eb : Sail.currentlyEnabled ST.Ext_Sdtrig = ST.returnM false.
Proof. vm_compute. reflexivity. Qed.

Lemma mit_disabled_eb p r : Sail.match_icount_triggers p r = ST.returnM tt.
Proof. unfold Sail.match_icount_triggers. rewrite ce_sdtrig_eb. reflexivity. Qed.

Lemma etrigger_disabled_eb tr from to :
  Sail.match_etrigger_triggers tr from to = ST.returnM tt.
Proof. unfold Sail.match_etrigger_triggers. rewrite ce_sdtrig_eb. reflexivity. Qed.

Lemma read_reg_eb_runs fallback s r :
  exists tr, sail_run (with_registers fallback) (ST.Defs.read_reg r) s
    (ST.register_lookup r s) s tr.
Proof. eexists. econstructor; [reflexivity | constructor]. Qed.

Lemma match_icount_eb_runs fallback s p r :
  exists tr, sail_run (with_registers fallback) (Sail.match_icount_triggers p r) s tt s tr.
Proof. exists []. rewrite mit_disabled_eb. constructor. Qed.

Lemma match_etrigger_eb_runs fallback s tr0 from to :
  exists tr, sail_run (with_registers fallback)
    (Sail.match_etrigger_triggers tr0 from to) s tt s tr.
Proof. exists []. rewrite etrigger_disabled_eb. constructor. Qed.

Lemma zero_extend6_64 (code : Z) :
  0 <= code < 64 ->
  Sail.zero_extend' 64 (Z_to_bv 6 code : mword 6) = Z_to_bv 64 code.
Proof.
  intros Hc. apply bv_eq.
  unfold Sail.zero_extend', zero_extend, extz_vec, MachineWord.zero_extend,
    MachineWord.Z_idx.
  cbn [Z.to_N].
  rewrite bv_zero_extend_unsigned', Z_to_bv_unsigned, Z_to_bv_unsigned.
  rewrite bv_wrap_small with (n := 6%N) by (change (bv_modulus 6%N) with 64; lia).
  reflexivity.
Qed.

Lemma zero_extend63_64 (v : mword 6) :
  Sail.zero_extend' 64 (Sail.zero_extend' 63 v) = Sail.zero_extend' 64 v.
Proof.
  apply bv_eq.
  unfold Sail.zero_extend', zero_extend, extz_vec, MachineWord.zero_extend,
    MachineWord.Z_idx.
  cbn [Z.to_N].
  rewrite !bv_zero_extend_unsigned'.
  assert (Hx : 0 <= bv_unsigned v < 64).
  { pose proof (bv_unsigned_in_range 6 v) as H.
    change (bv_modulus 6%N) with 64 in H. exact H. }
  unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  change ((bv_unsigned v mod 9223372036854775808) mod
            18446744073709551616 =
          bv_unsigned v mod 18446744073709551616).
  assert (Hx63 : bv_unsigned v mod 9223372036854775808 = bv_unsigned v).
  { apply Z.mod_small. lia. }
  assert (Hx64 : bv_unsigned v mod 18446744073709551616 = bv_unsigned v).
  { apply Z.mod_small. lia. }
  rewrite Hx63, Hx64. reflexivity.
Qed.

Lemma update_mcause_sync (w : bv 64) (cause : mword 6) :
  MachineWord.update_slice (MachineWord.update_slice w 63 (Z_to_bv 1 0 : mword 1)) 0
    (Sail.zero_extend' 63 cause) = Sail.zero_extend' 64 cause.
Proof.
  rewrite TrapEquivProjection.update_zero_63.
  assert (Hext : bv_extract 63 1
      (MachineWord.update_slice w 63 (Z_to_bv 1 0 : mword 1)) =
    (Z_to_bv 1 0 : mword 1)).
  { exact (TrapEquivProjection.extract_update_slice_same w 63%N 1%N
      (Z_to_bv 1 0 : mword 1) ltac:(lia)). }
  rewrite Hext.
  rewrite bv_concat_0.
  - apply zero_extend63_64.
  - reflexivity.
Qed.

Lemma sync_post_mcause_eq (s : ST.regstate) (cause : mword 6) :
  sync_post_mcause s cause = Sail.zero_extend' 64 cause.
Proof. unfold sync_post_mcause. apply update_mcause_sync. Qed.

Lemma gen_sync_core_run (s : ST.regstate) (pc dest : word64) (cause : mword 6)
    (tv : word64) (tr0 : ST.ExceptionType)
    (H : tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg s)
      (Sail.zero_extend' 64 cause) = Some dest) :
  exists tr, sail_run (with_registers reject_effects)
    (gen_sync_core cause tv pc tr0) s dest (sync_write_state s pc cause tv) tr.
Proof.
  set (post := sync_write_state s pc cause tv).
  assert (Hpost_mtvec :
    ST.register_lookup TrapEquivEntry.sail_mtvec_reg post =
    ST.register_lookup TrapEquivEntry.sail_mtvec_reg s).
  { subst post. apply sync_write_state_preserves_mtvec. }
  assert (Hpost_mcause :
    ST.register_lookup sail_mcause_reg post = sync_post_mcause s cause).
  { subst post. apply sync_write_state_mcause. }
  assert (Htvec :
    tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg post)
      (Sail.zero_extend' 64 cause) = Some dest).
  { rewrite Hpost_mtvec. exact H. }
  destruct (read_reg_eb_runs reject_effects s sail_priv_reg_eb) as [t1 h1].
  destruct (match_icount_eb_runs reject_effects s
    (ST.register_lookup sail_priv_reg_eb s) false) as [t2 h2].
  destruct (sync_write_fragment_exact_run s pc cause tv) as [t3 h3].
  destruct (track_trap_machine_runs reject_effects post cause) as [t4 h4].
  destruct (read_reg_eb_runs reject_effects post sail_mcause_reg) as [t5 h5].
  rewrite Hpost_mcause, sync_post_mcause_eq in h5.
  destruct (prepare_trap_vector_machine_runs reject_effects post
    (Sail.zero_extend' 64 cause) dest Htvec) as [t6 h6].
  destruct (match_etrigger_eb_runs reject_effects post tr0
    (ST.register_lookup sail_priv_reg_eb s) ST.Machine) as [t7 h7].
  eexists.
  unfold gen_sync_core.
  eapply sail_run_bind with (tr1 := t1); [exact h1 |].
  cbn beta iota.
  eapply sail_run_bind with (tr1 := t2); [exact h2 |].
  cbn beta iota.
  eapply sail_run_bind with (tr1 := t3); [exact h3 |].
  cbn beta iota.
  eapply sail_run_bind with (tr1 := []); [rewrite ce_sdtrig_eb; constructor |].
  cbn beta iota.
  eapply sail_run_bind with (tr1 := []); [constructor |].
  cbn beta iota.
  eapply sail_run_bind with (tr1 := t4); [exact h4 |].
  cbn beta iota.
  eapply sail_run_bind with (tr1 := t5); [exact h5 |].
  cbn beta iota.
  eapply sail_run_bind with (tr1 := t6); [exact h6 |].
  cbn beta iota.
  eapply sail_run_bind with (tr1 := t7); [exact h7 |].
  cbn beta iota.
  constructor.
Qed.

(* The generated handler body for the two machine synchronous exceptions. *)

Lemma trap_handler_ecall_machine_eq (pc : word64) :
  Sail.trap_handler_inner ST.Machine
    (ST.Exception (ecall_ctx ST.Machine)) pc =
  gen_sync_core (Z_to_bv 6 11 : mword 6) (MachineWord.zeros 64) pc (ST.E_M_EnvCall tt).
Proof.
  unfold Sail.trap_handler_inner, gen_sync_core, sync_write_fragment,
    ecall_ctx, ecall_type.
  cbn [Sail.get_config_print_exception Sail.get_config_print_interrupt
       Sail.hartSupports Sail.currentlyEnabled Sail.prevent_reentrance
       Sail.generate_trap_event Sail.generate_event
       Sail.zicfilp_preserve_elp_on_trap Sail.reset_elp Sail.inVirtualPrivilege
       Sail.xtval_exception_value Sail.xtval_is_gva
       Instances.generic_neq Instances.generic_eq bool_decide decide_rel
       ST.Defs.bind0].
  reflexivity.
Qed.

Lemma trap_handler_ebreak_machine_eq (pc : word64) :
  Sail.trap_handler_inner ST.Machine
    (ST.Exception (ebreak_ctx ST.Machine pc)) pc =
  gen_sync_core (Z_to_bv 6 3 : mword 6) pc pc (ST.E_Breakpoint ST.Brk_Software).
Proof.
  unfold Sail.trap_handler_inner, gen_sync_core, sync_write_fragment,
    ebreak_ctx.
  cbn [Sail.get_config_print_exception Sail.get_config_print_interrupt
       Sail.hartSupports Sail.currentlyEnabled Sail.prevent_reentrance
       Sail.generate_trap_event Sail.generate_event
       Sail.zicfilp_preserve_elp_on_trap Sail.reset_elp Sail.inVirtualPrivilege
       Sail.privLevel_is_virtual
       Sail.xtval_exception_value Sail.xtval_is_gva
       Instances.generic_neq Instances.generic_eq bool_decide decide_rel
       ST.Defs.bind0].
  reflexivity.
Qed.

Theorem sail_trap_handler_ecall_machine_runs (s : ST.regstate) (pc dest : word64) :
  tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg s)
    (Z_to_bv 64 11) = Some dest ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Machine
      (ST.Exception (ecall_ctx ST.Machine)) pc)
    s dest (sync_write_state s pc (Z_to_bv 6 11 : mword 6) (MachineWord.zeros 64)) tr.
Proof.
  intro Hdest.
  assert (Hdest' : tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg s)
      (Sail.zero_extend' 64 (Z_to_bv 6 11 : mword 6)) = Some dest).
  { rewrite (zero_extend6_64 11 ltac:(lia)). exact Hdest. }
  destruct (gen_sync_core_run s pc dest (Z_to_bv 6 11 : mword 6)
    (MachineWord.zeros 64) (ST.E_M_EnvCall tt) Hdest') as [tr Hrun].
  exists tr. rewrite trap_handler_ecall_machine_eq. exact Hrun.
Qed.

Theorem sail_trap_handler_ebreak_machine_runs (s : ST.regstate) (pc dest : word64) :
  tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg s)
    (Z_to_bv 64 3) = Some dest ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.trap_handler_inner ST.Machine
      (ST.Exception (ebreak_ctx ST.Machine pc)) pc)
    s dest (sync_write_state s pc (Z_to_bv 6 3 : mword 6) pc) tr.
Proof.
  intro Hdest.
  assert (Hdest' : tvec_addr (ST.register_lookup TrapEquivEntry.sail_mtvec_reg s)
      (Sail.zero_extend' 64 (Z_to_bv 6 3 : mword 6)) = Some dest).
  { rewrite (zero_extend6_64 3 ltac:(lia)). exact Hdest. }
  destruct (gen_sync_core_run s pc dest (Z_to_bv 6 3 : mword 6) pc
    (ST.E_Breakpoint ST.Brk_Software) Hdest') as [tr Hrun].
  exists tr. rewrite trap_handler_ebreak_machine_eq. exact Hrun.
Qed.

Definition trap_body_hart (h : HartState) (is_irq : bool) (code : Z)
    (tval : word64) : HartState :=
  let '(priv', pc', cs') :=
    take_trap (hart_csr h) (hart_priv h) (hart_pc h) is_irq code tval in
  mkHartState priv' pc' (hart_xregs h) (hart_fregs h) cs'
    (hart_reservation h) (hart_wait h) (hart_sbuf h) (hart_tlb h)
    (hart_icache h).

(* ------------------------------------------------------------------ *)
(* mstatus: the generated synchronous write sequence versus [take_trap] *)
(* ------------------------------------------------------------------ *)

Definition sync_post_mstatus_word (ms : word64) (p : ST.Privilege) : word64 :=
  let ms1 := MachineWord.update_slice ms 7 (Sail._get_Mstatus_MIE ms) in
  let ms2 := MachineWord.update_slice ms1 3 (Z_to_bv 1 0) in
  let ms3 := MachineWord.update_slice ms2 11 (Sail.privLevel_to_bits p) in
  let ms4 := MachineWord.update_slice ms3 39 (Sail.bool_to_bit (Sail.privLevel_is_virtual p)) in
  MachineWord.update_slice ms4 38 (Z_to_bv 1 0).

Definition take_trap_mstatus_pre (ms : word64) (pm : PrivilegeMode) : word64 :=
  bv_set_field
    (bv_set_bit (bv_set_bit ms mstatus_MPIE_bit
      (bv_bit ms mstatus_MIE_bit)) mstatus_MIE_bit false)
    mstatus_MPP_lo (priv_to_bv pm).

Lemma take_trap_mstatus_pre_preserves_sd ms mode :
  mstatus_sync_sd ms = ms ->
  mstatus_sync_sd (take_trap_mstatus_pre ms mode) = take_trap_mstatus_pre ms mode.
Proof.
  intro Hsd. apply mstatus_sync_sd_preserves with (ms := ms).
  - exact Hsd.
  - unfold take_trap_mstatus_pre.
    rewrite bv_extract_13_2_set_field by (unfold mstatus_MPP_lo; lia).
    rewrite !bv_extract_13_2_set_bit by
      (unfold mstatus_MPIE_bit, mstatus_MIE_bit, mstatus_SD_bit; lia).
    reflexivity.
  - unfold take_trap_mstatus_pre.
    rewrite bv_bit_bv_set_field by (unfold mstatus_MPP_lo, mstatus_SD_bit; lia).
    rewrite !bv_bit_bv_set_bit by (unfold mstatus_MPIE_bit, mstatus_MIE_bit, mstatus_SD_bit; lia).
    reflexivity.
Qed.

Definition take_trap_mstatus_word (ms : word64) (pm : PrivilegeMode) : word64 :=
  mstatus_sync_sd (take_trap_mstatus_pre ms pm).

Lemma get_Mstatus_MIE_bit (ms : mword 64) :
  eq_vec (Sail._get_Mstatus_MIE ms) ('b"1") = bv_bit ms 3%N.
Proof.
  change (eq_vec (subrange_vec_dec ms 3 3) ('b"1") = bv_bit ms 3%N).
  mword1_bit_eq_vec 3%N.
Qed.

Lemma bool_to_bit_eq_vec (b : bool) :
  eq_vec (Sail.bool_to_bit b) ('b"1") = b.
Proof. destruct b; reflexivity. Qed.

Lemma zero_bit_eq_vec :
  eq_vec (Z_to_bv 1 0 : mword 1) ('b"1") = false.
Proof. reflexivity. Qed.

Ltac n_simpl :=
  repeat match goal with
  | H : (?a <= ?b)%N |- context [(?a <=? ?b)%N] =>
      rewrite (proj2 (N.leb_le a b) H)
  | H : (?b < ?a)%N |- context [(?a <=? ?b)%N] =>
      rewrite (proj2 (N.leb_gt a b) H)
  | H : (?a < ?b)%N |- context [(?a <? ?b)%N] =>
      rewrite (proj2 (N.ltb_lt a b) H)
  | H : (?b <= ?a)%N |- context [(?a <? ?b)%N] =>
      rewrite (proj2 (N.ltb_ge a b) H)
  | H : (?a <> ?b) |- context [(?a =? ?b)%N] =>
      rewrite (proj2 (N.eqb_neq a b) H)
  | H : (?b <> ?a) |- context [(?a =? ?b)%N] =>
      rewrite (proj2 (N.eqb_neq a b) (fun E => H (eq_sym E)))
  end.

Lemma sync_mstatus_word_eq (ms : mword 64) (p : ST.Privilege) (pm : PrivilegeMode)
    (Hp : Sail.privLevel_to_bits p = priv_to_bv pm)
    (Hvirt : Sail.privLevel_is_virtual p = false)
    (H39 : bv_bit ms 39%N = false)
    (H38 : bv_bit ms 38%N = false) :
  sync_post_mstatus_word ms p = take_trap_mstatus_pre ms pm.
Proof.
  unfold sync_post_mstatus_word, take_trap_mstatus_pre.
  change mstatus_MPIE_bit with 7%N.
  change mstatus_MIE_bit with 3%N.
  change mstatus_MPP_lo with 11%N.
  rewrite (update_slice_1_eq_bv_set_bit _ 7%N _ ltac:(lia)).
  rewrite get_Mstatus_MIE_bit.
  rewrite (update_slice_1_eq_bv_set_bit _ 3%N _ ltac:(lia)).
  rewrite zero_bit_eq_vec.
  rewrite (update_slice_eq_bv_set_field _ 11%N 2%N _ ltac:(lia)).
  rewrite Hp.
  rewrite (update_slice_1_eq_bv_set_bit _ 39%N _ ltac:(lia)).
  rewrite bool_to_bit_eq_vec.
  rewrite (update_slice_1_eq_bv_set_bit _ 38%N _ ltac:(lia)).
  rewrite zero_bit_eq_vec.
  apply bv64_eq_by_testbit. intros j Hj.
  repeat rewrite bv_bit_bv_set_field by lia.
  repeat rewrite bv_bit_bv_set_bit by lia.
  repeat match goal with
  | |- context [N.leb ?a ?b] => destruct (N.leb_spec a b)
  | |- context [N.ltb ?a ?b] => destruct (N.ltb_spec a b)
  | |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b)
  end.
  all: try (exfalso; lia).
  all: try subst j.
  all: try (repeat rewrite bv_bit_bv_set_field by lia).
  all: try (repeat rewrite bv_bit_bv_set_bit by lia).
  all: try n_simpl.
  all: try cbn [andb].
  all: try (rewrite Hvirt).
  all: try (rewrite H39).
  all: try (rewrite H38).
  all: try (apply H39).
  all: try (apply (eq_sym H39)).
  all: try (apply H38).
  all: try (apply (eq_sym H38)).
  all: reflexivity.
Qed.

Lemma trap_body_hart_mstatus (h : HartState) (code : Z) (tval : word64)
    (Hpriv : hart_priv h = PrivM) :
  csr_mstatus (hart_csr (trap_body_hart h false code tval)) =
  take_trap_mstatus_word (csr_mstatus (hart_csr h)) (hart_priv h).
Proof.
  unfold trap_body_hart, take_trap, take_trap_mstatus_word.
  rewrite Hpriv. cbn. reflexivity.
Qed.

Lemma sync_post_mstatus_eq_take (h : HartState) (s : ST.regstate)
    (code : Z) (tval : word64) (Hpriv : hart_priv h = PrivM)
    (Hms : ST.register_lookup sail_mstatus_reg s = csr_mstatus (hart_csr h))
    (Hp : ST.register_lookup sail_priv_reg_eb s = sail_privilege_of (hart_priv h))
    (Hpbits : Sail.privLevel_to_bits (sail_privilege_of (hart_priv h)) =
      priv_to_bv (hart_priv h))
    (Hvirt : Sail.privLevel_is_virtual (sail_privilege_of (hart_priv h)) = false)
    (H39 : bv_bit (csr_mstatus (hart_csr h)) 39%N = false)
    (H38 : bv_bit (csr_mstatus (hart_csr h)) 38%N = false)
    (Hsd : mstatus_sync_sd (take_trap_mstatus_pre (csr_mstatus (hart_csr h))
      (hart_priv h)) = take_trap_mstatus_pre (csr_mstatus (hart_csr h)) (hart_priv h)) :
  sync_post_mstatus s =
  csr_mstatus (hart_csr (trap_body_hart h false code tval)).
Proof.
  unfold sync_post_mstatus.
  rewrite Hms, Hp.
  change (sync_post_mstatus_word (csr_mstatus (hart_csr h))
    (sail_privilege_of (hart_priv h)) =
    csr_mstatus (hart_csr (trap_body_hart h false code tval))).
  rewrite (sync_mstatus_word_eq _ _ _ Hpbits Hvirt H39 H38).
  rewrite (trap_body_hart_mstatus h code tval Hpriv).
  unfold take_trap_mstatus_word. rewrite Hsd. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Framing the generated machine write block                          *)
(* ------------------------------------------------------------------ *)

Lemma register_beq_false_of_neq (a b : ST.register) :
  a <> b -> ST.register_beq a b = false.
Proof.
  intros H. destruct a, b; cbn [ST.register_beq]; try reflexivity;
    apply Bool.not_true_is_false; intro E;
    autorewrite with register_beq_iffs in E; congruence.
Qed.

Lemma sync_write_state_frame (s : ST.regstate) (pc : word64)
    (cause : mword 6) (tv : word64) (q : ST.register) :
  q <> sail_mcause_reg ->
  q <> sail_mstatus_reg ->
  q <> sail_mepc_reg ->
  q <> sail_mtval_reg ->
  q <> sail_mtval2_reg ->
  q <> sail_mtinst_reg ->
  q <> sail_priv_reg_eb ->
  ST.register_lookup q (sync_write_state s pc cause tv) =
  ST.register_lookup q s.
Proof.
  intros Hmc Hms Hmepc Hmtval Hmtval2 Hmtinst Hpriv.
  unfold sync_write_state.
  cbn.
  repeat rewrite register_lookup_set_other by
    (apply register_beq_false_of_neq; assumption).
  reflexivity.
Qed.

Lemma put_sail_pc_lookup_other (q : ST.register) (s : ST.regstate) (v : word64) :
  q <> sail_pc_reg ->
  ST.register_lookup q (put_sail_pc s v) = ST.register_lookup q s.
Proof.
  intro Hq. unfold put_sail_pc.
  apply register_lookup_set_other.
  apply register_beq_false_of_neq. exact Hq.
Qed.

(* The x registers occupy ordinals 20..50; the changed CSRs and PC are
   outside that range. *)

Lemma sail_xreg_neq_changed (r : reg_id) (x : ST.register_bitvector_64)
    (Hx : sail_xreg r = Some x) :
  ST.R_bitvector_64 x <> sail_mcause_reg /\
  ST.R_bitvector_64 x <> sail_mstatus_reg /\
  ST.R_bitvector_64 x <> sail_mepc_reg /\
  ST.R_bitvector_64 x <> sail_mtval_reg /\
  ST.R_bitvector_64 x <> sail_mtval2_reg /\
  ST.R_bitvector_64 x <> sail_mtinst_reg /\
  ST.R_bitvector_64 x <> sail_pc_reg.
Proof.
  pose proof (sail_xreg_ordinal_range r x Hx) as Hr.
  repeat split; intro E; injection E as E;
    apply (f_equal ST.num_of_register_bitvector_64) in E;
    cbn [ST.num_of_register_bitvector_64] in E; lia.
Qed.

Lemma sail_xreg_neq_priv (r : reg_id) (x : ST.register_bitvector_64)
    (Hx : sail_xreg r = Some x) :
  ST.R_bitvector_64 x <> sail_priv_reg_eb.
Proof.
  intro E. discriminate E.
Qed.

Lemma sail_freg_ordinal_range (r : freg_id) :
  96 <= ST.num_of_register_bitvector_64 (sail_freg r) <= 127.
Proof.
  unfold sail_freg.
  pose proof (bv_unsigned_in_range 5 r) as Hr.
  change (0 <= bv_unsigned r < 32) in Hr.
  assert (Hlen : (Z.to_nat (bv_unsigned r) < length sail_freg_names)%nat)
    by (change (length sail_freg_names) with 32%nat; lia).
  assert (Hfor : Forall
      (fun f => 96 <= ST.num_of_register_bitvector_64 f <= 127)
      sail_freg_names).
  { unfold sail_freg_names. cbn. repeat constructor; cbn; lia. }
  rewrite Forall_forall in Hfor.
  apply Hfor, nth_In. exact Hlen.
Qed.

Lemma sail_freg_neq_changed (r : freg_id) :
  ST.R_bitvector_64 (sail_freg r) <> sail_mcause_reg /\
  ST.R_bitvector_64 (sail_freg r) <> sail_mstatus_reg /\
  ST.R_bitvector_64 (sail_freg r) <> sail_mepc_reg /\
  ST.R_bitvector_64 (sail_freg r) <> sail_mtval_reg /\
  ST.R_bitvector_64 (sail_freg r) <> sail_mtval2_reg /\
  ST.R_bitvector_64 (sail_freg r) <> sail_mtinst_reg /\
  ST.R_bitvector_64 (sail_freg r) <> sail_pc_reg.
Proof.
  pose proof (sail_freg_ordinal_range r) as Hr.
  repeat split; intro E; injection E as E;
    apply (f_equal ST.num_of_register_bitvector_64) in E;
    cbn [ST.num_of_register_bitvector_64] in E; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Reassembling [R_hart] for a body-level machine trap                *)
(* ------------------------------------------------------------------ *)

Lemma R_hart_trap_body_with_cause_nondelegated (h : HartState) (s s_trap : ST.regstate)
    (is_irq : bool) (code : Z) (tval : word64)
    (Hh : R_hart h s)
    (Hnondeleg : (negb (bool_decide (hart_priv h = PrivM)) &&
      bv_bit (if is_irq then csr_mideleg (hart_csr h) else csr_medeleg (hart_csr h))
        (Z.to_N code))%bool = false)
    (Hpc : sail_pc s_trap =
      hart_pc (trap_body_hart h is_irq code tval))
    (Hprivs : ST.register_lookup sail_priv_reg_eb s_trap =
      sail_privilege_of (hart_priv (trap_body_hart h is_irq code tval)))
    (Hms : ST.register_lookup sail_mstatus_reg s_trap =
      csr_mstatus (hart_csr (trap_body_hart h is_irq code tval)))
    (Hmepc : ST.register_lookup sail_mepc_reg s_trap =
      csr_mepc (hart_csr (trap_body_hart h is_irq code tval)))
    (Hmcause : ST.register_lookup sail_mcause_reg s_trap =
      csr_mcause (hart_csr (trap_body_hart h is_irq code tval)))
    (Hmtval : ST.register_lookup sail_mtval_reg s_trap =
      csr_mtval (hart_csr (trap_body_hart h is_irq code tval)))
    (Hframe : forall q : ST.register,
      q <> sail_mcause_reg ->
      q <> sail_mstatus_reg ->
      q <> sail_mepc_reg ->
      q <> sail_mtval_reg ->
      q <> sail_mtval2_reg ->
      q <> sail_mtinst_reg ->
      q <> sail_priv_reg_eb ->
      q <> sail_pc_reg ->
      ST.register_lookup q s_trap = ST.register_lookup q s) :
  R_hart (trap_body_hart h is_irq code tval) s_trap.
Proof.
  set (h' := trap_body_hart h is_irq code tval).
  assert (Hxregs : hart_xregs h' = hart_xregs h).
  { unfold h', trap_body_hart.
    destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) is_irq code tval)
      as [[priv' pc'] cs']. reflexivity. }
  assert (Hfregs : hart_fregs h' = hart_fregs h).
  { unfold h', trap_body_hart.
    destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) is_irq code tval)
      as [[priv' pc'] cs']. reflexivity. }
  assert (Hwait : hart_wait h' = hart_wait h).
  { unfold h', trap_body_hart.
    destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) is_irq code tval)
      as [[priv' pc'] cs']. reflexivity. }
  assert (Hsbuf : hart_sbuf h' = hart_sbuf h).
  { unfold h', trap_body_hart.
    destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) is_irq code tval)
      as [[priv' pc'] cs']. reflexivity. }
  constructor.
  - unfold R_pc. rewrite Hpc. unfold h'. reflexivity.
  - intro r. pose proof (R_hart_xregs h s Hh r) as Hrx.
    unfold read_xreg in Hrx |- *.
    rewrite Hxregs, Hrx. unfold sail_xread.
    destruct (sail_xreg r) as [x|] eqn:Hx; [|reflexivity].
    destruct (sail_xreg_neq_changed r x Hx) as
      [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    symmetry.
    apply (Hframe (ST.R_bitvector_64 x) H1 H2 H3 H4 H5 H6
      (sail_xreg_neq_priv r x Hx) H7).
  - unfold R_privilege.
    change (ST.register_lookup sail_priv_reg_eb s_trap =
      sail_privilege_of (hart_priv h')).
    rewrite Hprivs. unfold h'. reflexivity.
  - destruct (R_hart_machine_csrs h s Hh) as
      [Hmisa Hms0 Hmie Hmideleg Hmedeleg Hmtvec Hmepc0 Hmcause0 Hmtval0].
    constructor.
    + rewrite (Hframe SailPostlude.sail_misa_reg
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hmisa.
    + exact Hms.
    + rewrite (Hframe (ST.R_bitvector_64 ST.mie)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hmie.
    + rewrite (Hframe (ST.R_bitvector_64 ST.mideleg)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hmideleg.
    + rewrite (Hframe (ST.R_bitvector_64 ST.medeleg)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hmedeleg.
    + rewrite (Hframe (ST.R_bitvector_64 ST.mtvec)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hmtvec.
    + exact Hmepc.
    + exact Hmcause.
    + exact Hmtval.
  - destruct (R_hart_supervisor_csrs h s Hh) as
      [Hstvec Hsscratch Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg Hstimecmp].
    constructor.
    + rewrite (Hframe (ST.R_bitvector_64 ST.stvec)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hstvec.
    + rewrite (Hframe (ST.R_bitvector_64 ST.sscratch)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hsscratch.
    + rewrite (Hframe (ST.R_bitvector_64 ST.sepc)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hsepc.
    + rewrite (Hframe (ST.R_bitvector_64 ST.scause)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hscause.
    + rewrite (Hframe (ST.R_bitvector_64 ST.stval)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hstval.
    + rewrite (Hframe (ST.R_bitvector_64 ST.satp)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hsatp.
    + rewrite (Hframe (ST.R_bitvector_32 ST.scounteren)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hscounteren.
    + rewrite (Hframe (ST.R_bitvector_64 ST.senvcfg)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hsenvcfg.
    + rewrite (Hframe (ST.R_bitvector_64 ST.stimecmp)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hstimecmp.
  - destruct (R_hart_machine_extra_csrs h s Hh) as
      [Hmscratch Hmcounteren Hmcountinhibit Hmenvcfg].
    constructor.
    + rewrite (Hframe (ST.R_bitvector_64 ST.mscratch)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hmscratch.
    + rewrite (Hframe (ST.R_bitvector_32 ST.mcounteren)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hmcounteren.
    + rewrite (Hframe (ST.R_bitvector_32 ST.mcountinhibit)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hmcountinhibit.
    + rewrite (Hframe (ST.R_bitvector_64 ST.menvcfg)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hmenvcfg.
  - destruct (R_hart_counters h s Hh) as [Hcy Hir].
    constructor.
    + rewrite (Hframe ClockBridge.sail_mcycle_reg
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hcy.
    + rewrite (Hframe ClockBridge.sail_minstret_reg
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hir.
  - unfold R_counter_inhibit.
    pose proof (R_hart_counter_inhibit h s Hh) as Hci.
    unfold R_counter_inhibit in Hci.
    rewrite (Hframe ClockBridge.sail_mcountinhibit_reg
      ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      ltac:(discriminate) ltac:(discriminate)).
    unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hci.
  - intro r. pose proof (R_hart_fregs h s Hh r) as Hrf.
    unfold R_fregs in *. unfold sail_fread in *.
    rewrite Hfregs, Hrf. symmetry.
    destruct (sail_freg_neq_changed r) as
      [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    apply (Hframe (ST.R_bitvector_64 (sail_freg r)) H1 H2 H3 H4 H5 H6
      ltac:(intro E; discriminate E) H7).
  - unfold R_fcsr.
    rewrite (Hframe (ST.R_bitvector_32 ST.fcsr)
      ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      ltac:(discriminate) ltac:(discriminate)).
    unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn;
      exact (R_hart_fcsr h s Hh).
  - destruct (R_hart_pmp h s Hh) as [Hcfg Haddr].
    constructor; intro i.
    + unfold sail_pmpcfg_at.
      rewrite (Hframe (ST.R_vector_64_bitvector_8 ST.pmpcfg_n)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap;
        cbn beta zeta; rewrite Hnondeleg; cbn; exact (Hcfg i).
    + unfold sail_pmpaddr_at.
      rewrite (Hframe (ST.R_vector_64_bitvector_64 ST.pmpaddr_n)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      unfold h', trap_body_hart, take_trap;
        cbn beta zeta; rewrite Hnondeleg; cbn; exact (Haddr i).
  - unfold R_wait, sail_hart_state.
    rewrite (Hframe SailPostlude.sail_hart_state_reg
      ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      ltac:(discriminate) ltac:(discriminate)).
    unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn;
      exact (R_hart_wait h s Hh).
  - destruct (R_hart_boundary_rel h s Hh) as [Hsb Htrig Hev Help].
    constructor.
    + unfold h', trap_body_hart, take_trap; cbn beta zeta; rewrite Hnondeleg; cbn; exact Hsb.
    + rewrite (Hframe SailPostlude.sail_written_trigger_index_reg
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      exact Htrig.
    + rewrite (Hframe SailPostlude.sail_written_event_index_reg
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      exact Hev.
    + rewrite (Hframe (ST.R_bitvector_1 ST.elp)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        ltac:(discriminate) ltac:(discriminate)).
      exact Help.
Qed.

Lemma R_hart_trap_body_with_cause (h : HartState) (s s_trap : ST.regstate)
    (is_irq : bool) (code : Z) (tval : word64)
    (Hh : R_hart h s)
    (Hpriv : hart_priv h = PrivM)
    (Hpc : sail_pc s_trap =
      hart_pc (trap_body_hart h is_irq code tval))
    (Hprivs : ST.register_lookup sail_priv_reg_eb s_trap =
      sail_privilege_of (hart_priv (trap_body_hart h is_irq code tval)))
    (Hms : ST.register_lookup sail_mstatus_reg s_trap =
      csr_mstatus (hart_csr (trap_body_hart h is_irq code tval)))
    (Hmepc : ST.register_lookup sail_mepc_reg s_trap =
      csr_mepc (hart_csr (trap_body_hart h is_irq code tval)))
    (Hmcause : ST.register_lookup sail_mcause_reg s_trap =
      csr_mcause (hart_csr (trap_body_hart h is_irq code tval)))
    (Hmtval : ST.register_lookup sail_mtval_reg s_trap =
      csr_mtval (hart_csr (trap_body_hart h is_irq code tval)))
    (Hframe : forall q : ST.register,
      q <> sail_mcause_reg ->
      q <> sail_mstatus_reg ->
      q <> sail_mepc_reg ->
      q <> sail_mtval_reg ->
      q <> sail_mtval2_reg ->
      q <> sail_mtinst_reg ->
      q <> sail_priv_reg_eb ->
      q <> sail_pc_reg ->
      ST.register_lookup q s_trap = ST.register_lookup q s) :
  R_hart (trap_body_hart h is_irq code tval) s_trap.
Proof.
  apply (R_hart_trap_body_with_cause_nondelegated h s s_trap is_irq code tval Hh);
    try assumption.
  rewrite Hpriv. reflexivity.
Qed.

Lemma R_hart_trap_body (h : HartState) (s s_trap : ST.regstate)
    (code : Z) (tval : word64)
    (Hh : R_hart h s)
    (Hpriv : hart_priv h = PrivM)
    (Hpc : sail_pc s_trap =
      hart_pc (trap_body_hart h false code tval))
    (Hprivs : ST.register_lookup sail_priv_reg_eb s_trap =
      sail_privilege_of (hart_priv (trap_body_hart h false code tval)))
    (Hms : ST.register_lookup sail_mstatus_reg s_trap =
      csr_mstatus (hart_csr (trap_body_hart h false code tval)))
    (Hmepc : ST.register_lookup sail_mepc_reg s_trap =
      csr_mepc (hart_csr (trap_body_hart h false code tval)))
    (Hmcause : ST.register_lookup sail_mcause_reg s_trap =
      csr_mcause (hart_csr (trap_body_hart h false code tval)))
    (Hmtval : ST.register_lookup sail_mtval_reg s_trap =
      csr_mtval (hart_csr (trap_body_hart h false code tval)))
    (Hframe : forall q : ST.register,
      q <> sail_mcause_reg ->
      q <> sail_mstatus_reg ->
      q <> sail_mepc_reg ->
      q <> sail_mtval_reg ->
      q <> sail_mtval2_reg ->
      q <> sail_mtinst_reg ->
      q <> sail_priv_reg_eb ->
      q <> sail_pc_reg ->
      ST.register_lookup q s_trap = ST.register_lookup q s) :
  R_hart (trap_body_hart h false code tval) s_trap.
Proof.
  exact (R_hart_trap_body_with_cause h s s_trap false code tval
    Hh Hpriv Hpc Hprivs Hms Hmepc Hmcause Hmtval Hframe).
Qed.

Lemma trap_body_hart_priv (h : HartState) (code : Z) (tval : word64)
    (Hpriv : hart_priv h = PrivM) :
  hart_priv (trap_body_hart h false code tval) = PrivM.
Proof.
  unfold trap_body_hart, take_trap. rewrite Hpriv. cbn. reflexivity.
Qed.

Lemma trap_body_hart_pc (h : HartState) (code : Z) (tval : word64)
    (Hpriv : hart_priv h = PrivM) :
  hart_pc (trap_body_hart h false code tval) =
  trap_vector_pc (csr_mtvec (hart_csr h)) false code.
Proof.
  unfold trap_body_hart, take_trap. rewrite Hpriv. cbn. reflexivity.
Qed.

Lemma trap_body_hart_mepc (h : HartState) (code : Z) (tval : word64)
    (Hpriv : hart_priv h = PrivM) :
  csr_mepc (hart_csr (trap_body_hart h false code tval)) =
  legalize_epc (hart_pc h).
Proof.
  unfold trap_body_hart, take_trap. rewrite Hpriv. cbn. reflexivity.
Qed.

Lemma trap_body_hart_mcause (h : HartState) (code : Z) (tval : word64)
    (Hpriv : hart_priv h = PrivM) :
  csr_mcause (hart_csr (trap_body_hart h false code tval)) =
  trap_cause_word false code.
Proof.
  unfold trap_body_hart, take_trap, trap_cause_word.
  rewrite Hpriv. cbn. reflexivity.
Qed.

Lemma trap_body_hart_mtval (h : HartState) (code : Z) (tval : word64)
    (Hpriv : hart_priv h = PrivM) :
  csr_mtval (hart_csr (trap_body_hart h false code tval)) = tval.
Proof.
  unfold trap_body_hart, take_trap. rewrite Hpriv. cbn. reflexivity.
Qed.

Definition ecall_machine_code (h : HartState) : Z :=
  exception_code (ecall_exception (hart_priv h)).

Lemma ecall_machine_code_eq (h : HartState) (Hpriv : hart_priv h = PrivM) :
  ecall_machine_code h = 11.
Proof. unfold ecall_machine_code. rewrite Hpriv. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Body-level correspondence: Sail [execute] and handwritten step      *)
(* ------------------------------------------------------------------ *)

Theorem ecall_body_equiv_R_hart `{FO : FloatOps}
    (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    h s txns len raw tlb1 ic1
    (Hh : R_hart h s)
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns
      (FetchOk len raw (Some I_ECall) tlb1 ic1)) :
  exists tr,
    sail_run (with_registers reject_effects) (Sail.execute (ST.ECALL tt))
      s (ST.Trap (sail_privilege_of (hart_priv h),
          ecall_ctx (sail_privilege_of (hart_priv h)),
          hart_pc h)) s tr /\
    hart_step cfg irqs mtime h (HBus txns)
      (apply_trap (set_icache (set_tlb h tlb1) ic1) false
        (ecall_machine_code h) (Z_to_bv 64 0)) /\
    R_hart h s /\
    Sail.trapCause_bits
      (ST.Exception (ecall_ctx (sail_privilege_of (hart_priv h)))) =
    Z_to_bv 6 (ecall_machine_code h) /\
    Sail.tval (Sail.xtval_exception_value
      (ecall_type (sail_privilege_of (hart_priv h))) (Sail.zeros' 64)) =
    Z_to_bv 64 0.
Proof.
  pose proof (R_hart_privilege h s Hh) as Hp.
  pose proof (R_hart_pc h s Hh) as Hpc.
  pose proof (eq_sym Hpc) as Hpc'.
  unfold sail_pc in Hpc'.
  destruct (sail_execute_ECALL_runs s (sail_privilege_of (hart_priv h)) Hp)
    as [tr Hrun].
  rewrite Hpc' in Hrun.
  exists tr. repeat match goal with |- _ /\ _ => split end.
  - exact Hrun.
  - unfold ecall_machine_code.
    eapply Step_ECall; try eassumption.
  - exact Hh.
  - apply ecall_cause_bits.
  - apply ecall_tval_zero.
Qed.

Theorem ebreak_body_equiv_R_hart `{FO : FloatOps}
    (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    h s txns len raw tlb1 ic1
    (Hh : R_hart h s)
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns
      (FetchOk len raw (Some I_EBreak) tlb1 ic1)) :
  exists tr,
    sail_run (with_registers reject_effects) (Sail.execute (ST.EBREAK tt))
      s (ST.Trap (sail_privilege_of (hart_priv h),
          ebreak_ctx (sail_privilege_of (hart_priv h)) (hart_pc h),
          hart_pc h)) s tr /\
    hart_step cfg irqs mtime h (HBus txns)
      (apply_trap (set_icache (set_tlb h tlb1) ic1) false
        (exception_code ExcBreakpoint) (hart_pc h)) /\
    R_hart h s /\
    Sail.trapCause_bits
      (ST.Exception (ebreak_ctx (sail_privilege_of (hart_priv h))
        (hart_pc h))) = Z_to_bv 6 3 /\
    Sail.tval (Sail.xtval_exception_value
      (ST.E_Breakpoint ST.Brk_Software) (hart_pc h)) = hart_pc h.
Proof.
  pose proof (R_hart_privilege h s Hh) as Hp.
  pose proof (R_hart_pc h s Hh) as Hpc.
  pose proof (eq_sym Hpc) as Hpc'.
  unfold sail_pc in Hpc'.
  destruct (sail_execute_EBREAK_runs s (sail_privilege_of (hart_priv h)) Hp)
    as [tr Hrun].
  rewrite Hpc' in Hrun.
  exists tr. repeat match goal with |- _ /\ _ => split end.
  - exact Hrun.
  - eapply Step_EBreak; try eassumption.
  - exact Hh.
  - reflexivity.
  - apply (ebreak_tval_pc (sail_privilege_of (hart_priv h)) (hart_pc h)).
Qed.

(* ------------------------------------------------------------------ *)
(* Trap-handler correspondence and [R_hart] preservation               *)
(* ------------------------------------------------------------------ *)

Theorem ecall_trap_handler_R_hart `{FO : FloatOps}
    (h : HartState) (s : ST.regstate)
    (Hh : R_hart h s)
    (Hpriv : hart_priv h = PrivM)
    (Hsd : mstatus_sync_sd
      (take_trap_mstatus_pre (csr_mstatus (hart_csr h)) (hart_priv h)) =
      take_trap_mstatus_pre (csr_mstatus (hart_csr h)) (hart_priv h))
    (H39 : bv_bit (csr_mstatus (hart_csr h)) 39%N = false)
    (H38 : bv_bit (csr_mstatus (hart_csr h)) 38%N = false)
    (Hlegal : legalize_epc (hart_pc h) = hart_pc h)
    (Hmode : bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
             bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) :
  let h' := trap_body_hart h false (ecall_machine_code h) (MachineWord.zeros 64) in
  exists tr s_trap,
    sail_run (with_registers reject_effects)
      (Sail.trap_handler_inner ST.Machine
        (ST.Exception (ecall_ctx ST.Machine)) (sail_pc s))
      s (hart_pc h') s_trap tr /\
    s_trap = sync_write_state s (sail_pc s)
      (Z_to_bv 6 11 : mword 6) (MachineWord.zeros 64) /\
    R_hart h' (put_sail_pc s_trap (hart_pc h')).
Proof.
  intros h'.
  pose proof (R_hart_machine_csrs h s Hh) as Hmc.
  pose proof (R_hart_privilege h s Hh) as Hp.
  pose proof (R_hart_pc h s Hh) as Hpc.
  pose proof (eq_sym Hpc) as Hpc'.
  unfold sail_pc in Hpc'.
  assert (Hcode : ecall_machine_code h = 11)
    by (apply ecall_machine_code_eq; exact Hpriv).
  assert (Htvec0 : tvec_addr (csr_mtvec (hart_csr h))
      (Z_to_bv 64 (ecall_machine_code h)) = Some (hart_pc h')).
  { unfold h'. destruct Hmode as [Hd | Hv].
    - rewrite (tvec_addr_sync_direct_agrees _ _ (ecall_machine_code h)).
      + rewrite <- (trap_body_hart_pc h (ecall_machine_code h) (MachineWord.zeros 64) Hpriv).
        reflexivity.
      + rewrite TrapEquivEntry.get_Mtvec_Mode_extract. exact Hd.
    - rewrite (tvec_addr_sync_vectored_agrees _ _ (ecall_machine_code h)).
      + rewrite <- (trap_body_hart_pc h (ecall_machine_code h) (MachineWord.zeros 64) Hpriv).
        reflexivity.
      + rewrite TrapEquivEntry.get_Mtvec_Mode_extract. exact Hv.
      + unfold ecall_machine_code. apply ecall_mcause_is_interrupt_zero. }
  assert (Htvec : tvec_addr
      (ST.register_lookup (ST.R_bitvector_64 ST.mtvec) s)
      (Z_to_bv 64 11) = Some (hart_pc h')).
  { change (ST.register_lookup (ST.R_bitvector_64 ST.mtvec) s) with
      (SailBridge.ST.register_lookup
        (SailBridge.ST.R_bitvector_64 SailBridge.ST.mtvec) s).
    rewrite (R_mc_mtvec _ _ Hmc).
    rewrite <- Hcode. exact Htvec0. }
  destruct (sail_trap_handler_ecall_machine_runs s (sail_pc s) (hart_pc h') Htvec)
    as [tr Hrun].
  exists tr, (sync_write_state s (sail_pc s) (Z_to_bv 6 11 : mword 6) (MachineWord.zeros 64)).
  split; [exact Hrun | split; [reflexivity |]].
  eapply R_hart_trap_body with (s := s)
    (code := ecall_machine_code h) (tval := MachineWord.zeros 64).
  - exact Hh.
  - exact Hpriv.
  - rewrite sail_pc_put_pc. reflexivity.
  - rewrite put_sail_pc_lookup_other by (intro E; discriminate E).
    rewrite sync_write_state_priv, trap_body_hart_priv by exact Hpriv.
    reflexivity.
  - rewrite put_sail_pc_lookup_other by (intro E; discriminate E).
    rewrite sync_write_state_mstatus.
    unfold ecall_machine_code.
    assert (Hpbits : Sail.privLevel_to_bits (sail_privilege_of (hart_priv h)) =
      priv_to_bv (hart_priv h)) by (rewrite Hpriv; reflexivity).
    assert (Hvirt : Sail.privLevel_is_virtual
      (sail_privilege_of (hart_priv h)) = false) by (rewrite Hpriv; reflexivity).
    exact (sync_post_mstatus_eq_take h s (ecall_machine_code h)
      (MachineWord.zeros 64) Hpriv (R_mc_mstatus _ _ Hmc) Hp
      Hpbits Hvirt H39 H38 Hsd).
  - rewrite put_sail_pc_lookup_other by (intro E; discriminate E).
    rewrite sync_write_state_mepc.
    rewrite trap_body_hart_mepc by exact Hpriv.
    change (ST.register_lookup sail_pc_reg s = legalize_epc (hart_pc h)).
    rewrite Hpc', Hlegal. reflexivity.
  - rewrite put_sail_pc_lookup_other by (intro E; discriminate E).
    rewrite sync_write_state_mcause, sync_post_mcause_eq.
    rewrite (zero_extend6_64 11 ltac:(lia)).
    rewrite trap_body_hart_mcause by exact Hpriv.
    rewrite Hcode. unfold trap_cause_word. reflexivity.
  - rewrite put_sail_pc_lookup_other by (intro E; discriminate E).
    rewrite sync_write_state_mtval, trap_body_hart_mtval by exact Hpriv.
    reflexivity.
  - intros q Hmc0 Hms0 Hmepc0 Hmtval0 Hmtval20 Hmtinst0 Hpriv0 Hpc0.
    rewrite put_sail_pc_lookup_other by exact Hpc0.
    eapply sync_write_state_frame; eassumption.
Qed.

Theorem ebreak_trap_handler_R_hart `{FO : FloatOps}
    (h : HartState) (s : ST.regstate)
    (Hh : R_hart h s)
    (Hpriv : hart_priv h = PrivM)
    (Hsd : mstatus_sync_sd
      (take_trap_mstatus_pre (csr_mstatus (hart_csr h)) (hart_priv h)) =
      take_trap_mstatus_pre (csr_mstatus (hart_csr h)) (hart_priv h))
    (H39 : bv_bit (csr_mstatus (hart_csr h)) 39%N = false)
    (H38 : bv_bit (csr_mstatus (hart_csr h)) 38%N = false)
    (Hlegal : legalize_epc (hart_pc h) = hart_pc h)
    (Hmode : bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
             bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) :
  let h' := trap_body_hart h false 3 (sail_pc s) in
  exists tr s_trap,
    sail_run (with_registers reject_effects)
      (Sail.trap_handler_inner ST.Machine
        (ST.Exception (ebreak_ctx ST.Machine (sail_pc s))) (sail_pc s))
      s (hart_pc h') s_trap tr /\
    s_trap = sync_write_state s (sail_pc s) (Z_to_bv 6 3 : mword 6) (sail_pc s) /\
    R_hart h' (put_sail_pc s_trap (hart_pc h')).
Proof.
  intros h'.
  pose proof (R_hart_machine_csrs h s Hh) as Hmc.
  pose proof (R_hart_privilege h s Hh) as Hp.
  pose proof (R_hart_pc h s Hh) as Hpc.
  pose proof (eq_sym Hpc) as Hpc'.
  unfold sail_pc in Hpc'.
  assert (Htvec0 : tvec_addr (csr_mtvec (hart_csr h))
      (Z_to_bv 64 3) = Some (hart_pc h')).
  { unfold h'. destruct Hmode as [Hd | Hv].
    - rewrite (tvec_addr_sync_direct_agrees _ _ 3).
      + rewrite <- (trap_body_hart_pc h 3 (sail_pc s) Hpriv).
        reflexivity.
      + rewrite TrapEquivEntry.get_Mtvec_Mode_extract. exact Hd.
    - rewrite (tvec_addr_sync_vectored_agrees _ _ 3).
      + rewrite <- (trap_body_hart_pc h 3 (sail_pc s) Hpriv).
        reflexivity.
      + rewrite TrapEquivEntry.get_Mtvec_Mode_extract. exact Hv.
      + apply ebreak_mcause_is_interrupt_zero. }
  assert (Htvec : tvec_addr
      (ST.register_lookup (ST.R_bitvector_64 ST.mtvec) s)
      (Z_to_bv 64 3) = Some (hart_pc h')).
  { change (ST.register_lookup (ST.R_bitvector_64 ST.mtvec) s) with
      (SailBridge.ST.register_lookup
        (SailBridge.ST.R_bitvector_64 SailBridge.ST.mtvec) s).
    rewrite (R_mc_mtvec _ _ Hmc). exact Htvec0. }
  destruct (sail_trap_handler_ebreak_machine_runs s (sail_pc s) (hart_pc h') Htvec)
    as [tr Hrun].
  exists tr, (sync_write_state s (sail_pc s) (Z_to_bv 6 3 : mword 6) (sail_pc s)).
  split; [exact Hrun | split; [reflexivity |]].
  eapply R_hart_trap_body with (s := s) (code := 3) (tval := sail_pc s).
  - exact Hh.
  - exact Hpriv.
  - rewrite sail_pc_put_pc. reflexivity.
  - rewrite put_sail_pc_lookup_other by (intro E; discriminate E).
    rewrite sync_write_state_priv, trap_body_hart_priv by exact Hpriv.
    reflexivity.
  - rewrite put_sail_pc_lookup_other by (intro E; discriminate E).
    rewrite sync_write_state_mstatus.
    assert (Hpbits : Sail.privLevel_to_bits (sail_privilege_of (hart_priv h)) =
      priv_to_bv (hart_priv h)) by (rewrite Hpriv; reflexivity).
    assert (Hvirt : Sail.privLevel_is_virtual
      (sail_privilege_of (hart_priv h)) = false) by (rewrite Hpriv; reflexivity).
    exact (sync_post_mstatus_eq_take h s 3 (sail_pc s)
      Hpriv (R_mc_mstatus _ _ Hmc) Hp Hpbits Hvirt H39 H38 Hsd).
  - rewrite put_sail_pc_lookup_other by (intro E; discriminate E).
    rewrite sync_write_state_mepc, trap_body_hart_mepc by exact Hpriv.
    unfold sail_pc. rewrite Hpc', Hlegal. reflexivity.
  - rewrite put_sail_pc_lookup_other by (intro E; discriminate E).
    rewrite sync_write_state_mcause, sync_post_mcause_eq.
    rewrite (zero_extend6_64 3 ltac:(lia)).
    rewrite trap_body_hart_mcause by exact Hpriv.
    unfold trap_cause_word. vm_compute. reflexivity.
  - rewrite put_sail_pc_lookup_other by (intro E; discriminate E).
    rewrite sync_write_state_mtval, trap_body_hart_mtval by exact Hpriv.
    reflexivity.
  - intros q Hmc0 Hms0 Hmepc0 Hmtval0 Hmtval20 Hmtinst0 Hpriv0 Hpc0.
    rewrite put_sail_pc_lookup_other by exact Hpc0.
    eapply sync_write_state_frame; eassumption.
Qed.
