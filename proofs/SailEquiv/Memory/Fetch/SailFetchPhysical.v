From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values TypeCasts.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  RamReadAdapter ClockBridge.

Open Scope Z_scope.

Definition sail_fetch_access : ST.MemoryAccessType ST.mem_payload :=
  ST.InstructionFetch tt.

Definition sail_mstatus_reg : ST.register := ST.R_bitvector_64 ST.mstatus.

Local Ltac fetch_phys_step H :=
  eapply run_lift_then_catch; [intros; reflexivity | exact H | cbn beta iota zeta].

Local Ltac fetch_phys_reg :=
  eapply run_lift_then_catch; [intros; reflexivity |
    econstructor; [reflexivity | constructor] | cbn beta iota zeta].

(* The actual four-byte fetch wrapper. The callers prove effective privilege,
   translation and a checked read separately. The states are deliberately
   threaded across the stages, not assumed equal by the wrapper. *)
Theorem sail_fetch_bytes4_from_read base size start addr s0 s1 s2 s3 ram
    eff pa pbmt (word : word32) te tx tm :
  sail_run (registers_and_ram_reads base size)
    (Sail.effectivePrivilege sail_fetch_access (ST.register_lookup sail_mstatus_reg s0)
      (ST.register_lookup sail_priv_reg s0))
    (s0, ram) eff (s1, ram) te ->
  sail_run (registers_and_ram_reads base size)
    (Sail.translateAddr (ST.Virtaddr addr) sail_fetch_access eff)
    (s1, ram) (Values.Ok (pa, pbmt, tt)) (s2, ram) tx ->
  sail_run (registers_and_ram_reads base size)
    (Sail.mem_read sail_fetch_access pbmt eff pa 4 false false false)
    (s2, ram) (Values.Ok word) (s3, ram) tm ->
  exists tr,
    sail_run (registers_and_ram_reads base size) (Sail.fetch_bytes start addr 4)
      (s0, ram) (ST.FetchBytes_Success (width := 4) word) (s3, ram) tr.
Proof.
  intros He Hx Hm. eexists.
  unfold Sail.fetch_bytes. cbn [Sail.ext_fetch_check_pc].
  rewrite mr_seq_return.
  fetch_phys_reg. fetch_phys_reg. fetch_phys_step He.
  fetch_phys_step Hx. rewrite mr_bind_return.
  cbn beta iota zeta. fetch_phys_step Hm.
  rewrite autocast_refl. constructor.
Qed.
