From Stdlib Require Import ZArith.
From stdpp Require Import base gmap bitvector.definitions.
From SailStdpp Require Import Values TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate
  SailBareTranslate ClintEquiv_Profile.

Open Scope Z_scope.

Theorem sail_clint_mtime_w8_load_agrees fallback st s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.clint_load (ST.Load ST.Data) (ST.Physaddr (Z_to_bv 64 0x0200BFF8)) 8)
      s (Values.Ok (clint_mtime st)) s tr /\
    sail_clint_transaction 0x02000000 0xC0000
      (BusLoad (Z_to_bv 64 0x0200BFF8) W8 RData) st =
      (BusOk (clint_mtime st), st).
Proof.
  intros Hhart [_ _ Htime].
  eexists. split; [|reflexivity].
  unfold Sail.clint_load.
  do 3 (eapply SailRunNext; [reflexivity |]; cbn beta zeta; rewrite Hhart).
  eapply SailRunNext; [reflexivity |].
  cbn beta zeta.
  change (ST.register_lookup r_mtime s = clint_mtime st) in Htime.
  lazymatch goal with
  | |- sail_run _ _ _ _ _ ?tr =>
      change (sail_run (with_registers fallback)
        (ST.returnM (@Values.Ok word64 (ST.physaddr * ST.ExceptionType)
          (@Sail.zero_extend' 64 64 (ST.register_lookup r_mtime s))))
        s (Values.Ok (clint_mtime st)) s tr)
  end.
  rewrite zero_extend_64_id, Htime. constructor.
Qed.

Theorem sail_clint_mtimecmp_w8_load_agrees fallback st s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.clint_load (ST.Load ST.Data) (ST.Physaddr (Z_to_bv 64 0x02004000)) 8)
      s (Values.Ok (clint_get_mtimecmp st 0)) s tr /\
    sail_clint_transaction 0x02000000 0xC0000
      (BusLoad (Z_to_bv 64 0x02004000) W8 RData) st =
      (BusOk (clint_get_mtimecmp st 0), st).
Proof.
  intros Hhart [_ Hcmp _].
  eexists. split; [|reflexivity].
  unfold Sail.clint_load.
  do 3 (eapply SailRunNext; [reflexivity |]; cbn beta zeta; rewrite Hhart).
  eapply SailRunNext; [reflexivity |].
  cbn beta zeta.
  lazymatch goal with
  | |- sail_run _ _ _ _ _ ?tr =>
      change (sail_run (with_registers fallback)
        (ST.returnM (@Values.Ok word64 (ST.physaddr * ST.ExceptionType)
          (@Sail.zero_extend' 64 64 (ST.register_lookup r_mtimecmp s))))
        s (Values.Ok (clint_get_mtimecmp st 0)) s tr)
  end.
  rewrite zero_extend_64_id, Hcmp. constructor.
Qed.

Theorem sail_clint_mtime_w8_store_agrees fallback st s (data : word64) :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  let st' := mkClintState (clint_msip_map st) (clint_mtimecmp_map st) data in
  let s' := ST.register_set r_mtime data s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.clint_store (ST.Physaddr (Z_to_bv 64 0x0200BFF8)) 8 data)
      s (Values.Ok true) s' tr /\
    sail_clint_transaction 0x02000000 0xC0000
      (BusStore (Z_to_bv 64 0x0200BFF8) W8 data) st =
      (BusOk (Z_to_bv 64 0), st') /\
    R_clint_hart_zero st' s'.
Proof.
  intros Hhart [Hmsip Hcmp Htime] st' s'.
  eexists. split.
  - unfold Sail.clint_store.
    do 3 (eapply SailRunNext; [reflexivity |]; cbn beta zeta; rewrite Hhart).
    lazymatch goal with
    | |- sail_run _ _ _ _ _ ?tr =>
        change (sail_run (with_registers fallback)
          (ST.Defs.bind (ST.Defs.write_reg r_mtime (autocast (T := mword) (m := 64) (n := 64) data))
            (fun _ => ST.returnM (@Values.Ok bool (ST.physaddr * ST.ExceptionType) true)))
          s (Values.Ok true) s' tr)
    end.
    rewrite autocast_refl. eapply SailRunNext; [reflexivity | constructor].
  - split; [reflexivity |]. unfold st', s'. constructor.
    + rewrite register_lookup_set_other by reflexivity. exact Hmsip.
    + rewrite register_lookup_set_other by reflexivity. exact Hcmp.
    + change (ST.register_lookup r_mtime (ST.register_set r_mtime data s) = data).
      apply register_lookup_set_same.
Qed.

Theorem sail_clint_mtimecmp_w8_store_agrees fallback st s (data : word64) :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  let st' := mkClintState (clint_msip_map st)
    (<[0%nat := data]> (clint_mtimecmp_map st)) (clint_mtime st) in
  let s' := ST.register_set r_mtimecmp data s in
  exists tr,
    sail_run (with_registers fallback)
      (Sail.clint_store (ST.Physaddr (Z_to_bv 64 0x02004000)) 8 data)
      s (Values.Ok true) s' tr /\
    sail_clint_transaction 0x02000000 0xC0000
      (BusStore (Z_to_bv 64 0x02004000) W8 data) st =
      (BusOk (Z_to_bv 64 0), st') /\
    R_clint_hart_zero st' s'.
Proof.
  intros Hhart [Hmsip Hcmp Htime] st' s'.
  eexists. split.
  - unfold Sail.clint_store.
    do 3 (eapply SailRunNext; [reflexivity |]; cbn beta zeta; rewrite Hhart).
    lazymatch goal with
    | |- sail_run _ _ _ _ _ ?tr =>
        change (sail_run (with_registers fallback)
          (ST.Defs.bind (ST.Defs.write_reg r_mtimecmp (@Sail.zero_extend' 64 64 data))
            (fun _ => ST.returnM (@Values.Ok bool (ST.physaddr * ST.ExceptionType) true)))
          s (Values.Ok true) s' tr)
    end.
    rewrite zero_extend_64_id. eapply SailRunNext; [reflexivity | constructor].
  - split; [reflexivity |]. unfold st', s'. constructor.
    + rewrite register_lookup_set_other by reflexivity. exact Hmsip.
    + rewrite register_lookup_set_same.
      unfold clint_get_mtimecmp. cbn [clint_mtimecmp_map]. rewrite (lookup_insert_eq (clint_mtimecmp_map st) 0%nat data).
      reflexivity.
    + rewrite register_lookup_set_other by reflexivity. exact Htime.
Qed.
