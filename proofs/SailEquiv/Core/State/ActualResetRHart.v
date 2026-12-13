(** * Full related Hart state after the generated reset sequence

    The reset fixture starts from the configured initial register payload
    and preloads its reset PC and an LR/SC reservation. *)
From Stdlib Require Import List ZArith Lia Logic.Eqdep_dec.
From SailStdpp Require Import Values.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun InitHartEquiv
  HartStateEquiv LrScEquiv PCBridge XRegBridge MachineRegisterEquiv ClockBridge.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition reset_pc : word64 := Z_to_bv 64 0x80000000.
Local Definition reset_dtb : word64 := Z_to_bv 64 0x1000.

Local Definition seeded_reset_state (reservation : option word64) : ST.regstate :=
  ST.register_set (ST.R_bitvector_64 ST.pc_reset_address) reset_pc
    (ST.register_set sail_reservation_addr_reg reservation
      (sail_boot_state [] reset_pc reset_dtb 0)).

Local Definition reset_and_boot : ST.M unit :=
  ST.Defs.bind (Sail.reset tt) (fun _ => Sail.init_boot_requirements tt).

Local Definition actual_reset_fixture :=
  run_sail 1024 (with_registers reject_effects)
    reset_and_boot (seeded_reset_state (Some (Z_to_bv 64 0x80000400))).

Local Definition actual_reset_final :=
  match actual_reset_fixture with
  | inl (_, s, _) => s
  | inr _ => ST.init_regstate
  end.

(** Enumerate one finite register bank while keeping its index arbitrary in
    the statement. This is needed for the quantified X/F-register clauses. *)
Local Ltac reset_reg_index_cases index value remaining :=
  lazymatch remaining with
  | O => lia
  | S ?n =>
      let Hneq := fresh "Hneq" in
      destruct (Z.eq_dec index value) as [-> | Hneq];
      [apply bv_eq; vm_compute; reflexivity |
       let next := eval compute in (value + 1) in
       reset_reg_index_cases index next n]
  end.

Local Ltac reset_reg_cases r :=
  let bound := fresh "Hbound" in
  let index := fresh "index" in
  let E := fresh "Eindex" in
  pose proof (bv_unsigned_in_range 5 r) as bound;
  remember (bv_unsigned r) as index eqn:E;
  replace r with (Z_to_bv 5 index) by (rewrite E; apply Z_to_bv_bv_unsigned);
  clear E r;
  change (0 <= index < 32) in bound;
  reset_reg_index_cases index 0 32%nat.

Local Lemma reset_vec_eq {A n} (u v : Values.vec A n) :
  projT1 u = projT1 v -> u = v.
Proof.
  destruct u as [u Hu], v as [v Hv]. cbn. intros ->.
  rewrite (UIP_dec Nat.eq_dec Hu Hv). reflexivity.
Qed.

(** These equality facts cover only registers observed by [R_hart]. The
    generated reset sets VILL and resets other vector state as well, so whole
    register-file equality to [sail_boot_state] is neither claimed nor needed. *)
Theorem actual_reset_establishes_full_R_hart :
  R_hart (init_hart_state reset_pc reset_dtb 0) actual_reset_final.
Proof.
  constructor.
  - unfold R_pc, sail_pc, sail_pc_reg, init_hart_state. vm_compute. reflexivity.
  - intro r. unfold R_xregs, read_xreg, sail_xread, sail_xreg.
    cbn [init_hart_state]. reset_reg_cases r.
  - unfold R_privilege, sail_privilege_of, init_hart_state. vm_compute. reflexivity.
  - constructor; try apply bv_eq; vm_compute; reflexivity.
  - constructor; try apply bv_eq; vm_compute; reflexivity.
  - constructor; try apply bv_eq; vm_compute; reflexivity.
  - unfold R_counters, init_hart_state. split; apply bv_eq; vm_compute; reflexivity.
  - unfold R_counter_inhibit, init_hart_state. apply bv_eq. vm_compute. reflexivity.
  - intro r. unfold R_fregs, sail_fread, sail_freg, init_hart_state.
    cbn [hart_fregs]. reset_reg_cases r.
  - unfold R_fcsr, init_hart_state. apply bv_eq. vm_compute. reflexivity.
  - assert (Hcfg : ST.register_lookup
      (ST.R_vector_64_bitvector_8 ST.pmpcfg_n)
      actual_reset_final =
      ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n)
        (sail_boot_state [] (Z_to_bv 64 0x80000000) (Z_to_bv 64 0x1000) 0)).
    { unfold actual_reset_final, actual_reset_fixture, reset_and_boot,
        seeded_reset_state, reset_pc, reset_dtb.
      apply reset_vec_eq. vm_compute.
      repeat first [reflexivity | solve [apply bv_eq; reflexivity] | progress f_equal]. }
    assert (Haddr : ST.register_lookup
      (ST.R_vector_64_bitvector_64 ST.pmpaddr_n)
      actual_reset_final =
      ST.register_lookup (ST.R_vector_64_bitvector_64 ST.pmpaddr_n)
        (sail_boot_state [] (Z_to_bv 64 0x80000000) (Z_to_bv 64 0x1000) 0)).
    { unfold actual_reset_final, actual_reset_fixture, reset_and_boot,
        seeded_reset_state, reset_pc, reset_dtb.
      apply reset_vec_eq. vm_compute.
      repeat first [reflexivity | solve [apply bv_eq; reflexivity] | progress f_equal]. }
    pose proof (sail_boot_pmp [] (Z_to_bv 64 0x80000000)
      (Z_to_bv 64 0x1000) 0) as Hpmp.
    destruct Hpmp as [Hcfg_boot Haddr_boot].
    constructor.
    + intro i. unfold sail_pmpcfg_at. rewrite Hcfg. apply Hcfg_boot.
    + intro i. unfold sail_pmpaddr_at. rewrite Haddr. apply Haddr_boot.
  - unfold R_wait, sail_hart_state. split.
    + split.
      * intro H. discriminate H.
      * intros (reason & info & H). vm_compute in H. discriminate H.
    + split; intros; reflexivity.
  - constructor.
    + reflexivity.
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
Qed.

(** Reset's CSR/PMP boundary for this seed, recorded explicitly to explain
    why the observed-field proof is profile-specific:

    - `reset_sys` writes Machine privilege, clears MIE and MPV, forces the
      supported `mtvec` mode, legalizes `misa` against active feature flags,
      resets `mcause`, and resets `mseccfg`/stateen state.  It preserves the
      seeded `mstatus` payload outside those fields, the `mtvec` base, and the
      other unmentioned machine/supervisor CSRs.  Their values must therefore
      come from `init_csr_state`; arbitrary CSR pre-state is not covered.
    - `reset_pmp` writes every `pmpcfg_n` entry's A field to OFF and L field
      to zero, while preserving its R/W/X payload.  The seed's entries are
      zero, so the resulting entries equal `init_pmp_state`.  The generated
      reset does not write `pmpaddr_n`; the seed's `init_regstate` value is
      zero and is required for agreement with the zero PMP addresses in
      `init_pmp_state`.
    - `reset_vmem` writes vsatp/hgatp zero and resets the TLB; `reset_elp`
      writes the no-landing-pad value. `cancel_reservation` clears the seeded
      nonempty reservation. `init_boot_requirements` then writes x10 from
      mhartid and x11 from the DTB constant, matching hart zero's boot
      convention.

    The component proof checks the Hart-observed PC/nextPC-related PC,
    privilege, CSR, counter, PMP, wait, and clean-boundary fields directly.
    Reset's other writes, including VILL=1 in vtype, are outside [R_hart]. *)
