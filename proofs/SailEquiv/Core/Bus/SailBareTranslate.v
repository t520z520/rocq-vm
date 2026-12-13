From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn RamReadAdapter.

Open Scope Z_scope.

(* The instruction-fetch access used by the Sail fetch path. *)
Definition sail_fetch_access : ST.MemoryAccessType ST.mem_payload :=
  ST.InstructionFetch tt.

(* Instruction fetch is an implicit access, so effectivePrivilege ignores
   mstatus.MPRV and returns the current privilege unchanged. *)
Lemma effectivePrivilege_ifetch (m : mword 64) (p : ST.Privilege) :
  Sail.effectivePrivilege sail_fetch_access m p = ST.returnM p.
Proof.
  unfold sail_fetch_access, Sail.effectivePrivilege, ST.is_implicit_access.
  cbn [ST.not]. reflexivity.
Qed.

Lemma effectivePrivilege_ifetch_runs {S} (handle : effect_handler_on S)
    (s : S) (m : mword 64) (p : ST.Privilege) :
  exists tr, sail_run handle (Sail.effectivePrivilege sail_fetch_access m p)
    s p s tr.
Proof.
  rewrite effectivePrivilege_ifetch.
  eexists. exact (@SailRunRet S handle ST.Privilege p s).
Qed.

Lemma eq_machine_machine : Instances.generic_eq ST.Machine ST.Machine = true.
Proof. vm_compute. reflexivity. Qed.

Lemma or_boolM_true (m : ST.M bool) :
  ST.Defs.or_boolM (ST.returnM true) m = ST.returnM true.
Proof. reflexivity. Qed.

(* For Machine, satp_mode is immediately Bare and does not read satp or any
   extension state. *)
Lemma satp_mode_machine :
  Sail.satp_mode ST.Machine = ST.returnM ST.Bare.
Proof.
  unfold Sail.satp_mode.
  cbn [ST.Defs.or_boolM ST.Defs.bind ST.Defs.returnm ST.returnM].
  rewrite eq_machine_machine. cbn beta iota.
  rewrite or_boolM_true. cbn beta iota. reflexivity.
Qed.

Lemma is_shadow_stack_access_ifetch :
  Sail.is_shadow_stack_access sail_fetch_access = ST.returnM false.
Proof.
  unfold sail_fetch_access, Sail.is_shadow_stack_access. reflexivity.
Qed.

Lemma eq_machine_virtual_user :
  Instances.generic_eq ST.Machine ST.VirtualUser = false.
Proof. vm_compute. reflexivity. Qed.

Lemma eq_machine_virtual_supervisor :
  Instances.generic_eq ST.Machine ST.VirtualSupervisor = false.
Proof. vm_compute. reflexivity. Qed.

Lemma eq_bare_bare : Instances.generic_eq ST.Bare ST.Bare = true.
Proof. vm_compute. reflexivity. Qed.

Lemma bind_return {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

(* The simple Bare translation path inside translateAddr for Machine fetch.
   The returned physical address is the zero-extended virtual address and the
   PBMT is the architectural default PBMT_PMA.  The whole computation is
   pure: satp_mode Machine is Bare, so no satp read or page-table walk occurs. *)
Definition sail_bare_vs_translation (gva : ST.virtaddr) :
    result (mword ((if 64 =? 32 then 34 else 64)) *
              ST.page_based_mem_type * unit)
      (ST.PTW_Error * unit) :=
  Ok ((Sail.zero_extend' 64 (Sail.bits_of_virtaddr gva),
       ST.PBMT_PMA, Sail.init_ext_ptw)).

Lemma translate_vs_stage_machine_bare (gva : ST.virtaddr) :
  Sail.translate_vs_stage gva sail_fetch_access ST.Machine =
    ST.returnM (sail_bare_vs_translation gva).
Proof.
  unfold Sail.translate_vs_stage, sail_bare_vs_translation.
  cbn [ST.Defs.or_boolM ST.Defs.bind ST.Defs.returnm ST.returnM].
  rewrite eq_machine_virtual_supervisor, eq_machine_virtual_user.
  cbn [orb]; cbn beta iota.
  rewrite satp_mode_machine. cbn [orb]; cbn beta iota.
  rewrite bind_return. cbn beta iota.
  rewrite bind_return. cbn beta iota.
  rewrite eq_bare_bare. cbn beta iota.
  reflexivity.
Qed.

Lemma translate_vs_stage_machine_bare_runs {S} (handle : effect_handler_on S)
    (s : S) (gva : ST.virtaddr) :
  exists tr, sail_run handle
    (Sail.translate_vs_stage gva sail_fetch_access ST.Machine)
    s (sail_bare_vs_translation gva) s tr.
Proof.
  rewrite translate_vs_stage_machine_bare.
  eexists. exact (@SailRunRet S handle
    (result (mword ((if 64 =? 32 then 34 else 64)) *
               ST.page_based_mem_type * unit)
      (ST.PTW_Error * unit))
    (sail_bare_vs_translation gva) s).
Qed.

(* The result projection: same virtual address, zero-extended; default PBMT. *)
Lemma sail_bare_vs_translation_paddr (gva : ST.virtaddr) :
  exists pa,
    sail_bare_vs_translation gva =
      Ok ((pa, ST.PBMT_PMA, Sail.init_ext_ptw)) /\
    pa = Sail.zero_extend' 64 (Sail.bits_of_virtaddr gva).
Proof.
  exists (Sail.zero_extend' 64 (Sail.bits_of_virtaddr gva)).
  split; [reflexivity | reflexivity].
Qed.

Lemma zero_extend_64_id (w : mword 64) :
  Sail.zero_extend' 64 w = w.
Proof.
  apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
  cbn. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma and_boolM_false_left (m : ST.M bool) :
  ST.Defs.and_boolM (ST.returnM false) m = ST.returnM false.
Proof. reflexivity. Qed.

Local Lemma eq_priv_machine_vuser :
  Instances.generic_eq ST.Machine ST.VirtualUser = false.
Proof. vm_compute. reflexivity. Qed.

Local Lemma neq_bare_bare :
  Instances.generic_neq ST.Bare ST.Bare = false.
Proof. vm_compute. reflexivity. Qed.

Lemma read_senvcfg_runs base size s ram :
  exists v tr,
    sail_run (registers_and_ram_reads base size) (Sail.read_senvcfg tt)
      (s, ram) v (s, ram) tr.
Proof.
  unfold Sail.read_senvcfg, Sail.inVirtualPrivilege.
  destruct (Sail.privLevel_is_virtual (ST.register_lookup (ST.R_Privilege ST.cur_privilege) s)) eqn:Hvirt.
  - eexists. eexists.
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
    rewrite Hvirt. cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
    econstructor; [reflexivity | constructor].
  - eexists. eexists.
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
    econstructor; [reflexivity |].
    rewrite Hvirt. cbn [ST.Defs.bind ST.Interface.iMon_bind ST.Defs.returnm ST.returnM].
    constructor.
Qed.

Lemma is_svukte_qualified_machine_bare_runs base size s ram :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.is_svukte_qualified sail_fetch_access ST.Machine ST.Bare)
      (s, ram) false (s, ram) tr.
Proof.
  unfold Sail.is_svukte_qualified.
  rewrite eq_priv_machine_vuser.
  rewrite and_boolM_false_left.
  rewrite bind_return. cbn beta iota.
  destruct (read_senvcfg_runs base size s ram) as (v & tr & Hread).
  eexists.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hread | constructor].
  - rewrite neq_bare_bare. cbn [andb]. constructor.
Qed.

Theorem translateAddr_machine_bare_runs base size s ram (addr : word64) :
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.translateAddr (ST.Virtaddr addr) sail_fetch_access ST.Machine)
      (s, ram) (Values.Ok (ST.Physaddr addr, ST.PBMT_PMA, tt)) (s, ram) tr.
Proof.
  unfold Sail.translateAddr.
  rewrite eq_machine_virtual_supervisor, eq_machine_virtual_user.
  cbn [orb].
  rewrite satp_mode_machine, mr_lift_return, mr_bind_return.
  rewrite is_shadow_stack_access_ifetch, mr_lift_return, mr_bind_return.
  cbn beta iota zeta.
  rewrite mr_seq_return.
  unfold ST.Defs.and_boolM.
  destruct (is_svukte_qualified_machine_bare_runs base size s ram) as (ts & Hs).
  eexists.
  eapply run_lift_then_catch2; [intros; reflexivity | exact Hs |].
  cbn beta iota zeta.
  rewrite mr_bind_returnm.
  cbn beta iota zeta.
  rewrite translate_vs_stage_machine_bare, mr_lift_return, mr_bind_return.
  unfold sail_bare_vs_translation.
  cbn [Sail.bits_of_virtaddr].
  rewrite zero_extend_64_id.
  constructor.
Qed.
