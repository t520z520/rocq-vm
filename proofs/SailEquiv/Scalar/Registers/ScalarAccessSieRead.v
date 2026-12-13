(** * The generated supervisor interrupt-enable projection. *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge SailPostlude
  CsrEquiv_TrapCsrs CsrEquiv_SupervisorRw CsrEquiv_SupervisorVecSatp
  PrivEquiv_MretSret IrqEquivMtiComposition IrqEquivSelect ScalarAccessMieGeneralMask.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_sie_addr : mword 12 := Z_to_bv 12 0x104.

Local Definition sie_and_field (a b : word64) (index : N) : bv 1 :=
  @and_vec 1 (bv_extract index 1 a) (bv_extract index 1 b).

Local Lemma sie_field_bit (a b : word64) (index : N) :
  bv_bit (sie_and_field a b index) 0 = (bv_bit a index && bv_bit b index)%bool.
Proof.
  unfold sie_and_field.
  assert (Hand : forall (left right : bv 1),
    bv_bit (@and_vec 1 left right) 0 = (bv_bit left 0 && bv_bit right 0)%bool).
  { intros left right. unfold bv_bit, and_vec, word_binop, MachineWord.and.
    change (Z.testbit (bv_unsigned (bv_and left right)) 0 =
      (Z.testbit (bv_unsigned left) 0 && Z.testbit (bv_unsigned right) 0)%bool).
    now rewrite bv_and_unsigned, Z.land_spec. }
  rewrite Hand, !bv_bit_extract_gen by lia.
  now rewrite N.add_0_r.
Qed.

Local Ltac solve_sie_lower_selected_bit :=
  cbn [N.eqb Pos.eqb];
  apply sie_field_bit.

Theorem sail_lower_mie_agrees (mie delegation : word64) :
  mie_write_old_supported mie ->
  Sail.lower_mie mie delegation = bv_and mie delegation.
Proof.
  intros Hsupported.
  apply bv64_eq_by_testbit. intros j Hj.
  rewrite bv_bit_and_64 by exact Hj.
  unfold Sail.lower_mie, Sail.Mk_Sinterrupts,
    Sail._update_Sinterrupts_SSI, Sail._update_Sinterrupts_MSI,
    Sail._update_Sinterrupts_STI, Sail._update_Sinterrupts_MTI,
    Sail._update_Sinterrupts_SEI, Sail._update_Sinterrupts_MEI,
    Sail._update_Sinterrupts_LCOFI, Sail._get_Minterrupts_SSI,
    Sail._get_Minterrupts_MSI, Sail._get_Minterrupts_STI,
    Sail._get_Minterrupts_MTI, Sail._get_Minterrupts_SEI,
    Sail._get_Minterrupts_MEI, Sail._get_Minterrupts_LCOFI,
    update_subrange_vec_dec, subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx.
  rewrite !MachineWord.cast_idx_refl.
  change (bv_bit
    (MachineWord.update_slice
      (MachineWord.update_slice
        (MachineWord.update_slice
          (MachineWord.update_slice
            (MachineWord.update_slice
              (MachineWord.update_slice
                (MachineWord.update_slice
                  (Z_to_bv 64 0)
                  13%N (sie_and_field mie delegation 13%N))
                11%N (sie_and_field mie delegation 11%N))
              9%N (sie_and_field mie delegation 9%N))
            7%N (sie_and_field mie delegation 7%N))
          5%N (sie_and_field mie delegation 5%N))
        3%N (sie_and_field mie delegation 3%N))
      1%N (sie_and_field mie delegation 1%N)) j =
    (bv_bit mie j && bv_bit delegation j)%bool).
  rewrite !update_slice_eq_bv_set_field by lia.
  rewrite !ScalarAccessMieGeneralMask.mie_update_bit by lia.
  destruct (N.eqb_spec j 1) as [->|H1]; [solve_sie_lower_selected_bit|].
  destruct (N.eqb_spec j 3) as [->|H3]; [solve_sie_lower_selected_bit|].
  destruct (N.eqb_spec j 5) as [->|H5]; [solve_sie_lower_selected_bit|].
  destruct (N.eqb_spec j 7) as [->|H7]; [solve_sie_lower_selected_bit|].
  destruct (N.eqb_spec j 9) as [->|H9]; [solve_sie_lower_selected_bit|].
  destruct (N.eqb_spec j 11) as [->|H11]; [solve_sie_lower_selected_bit|].
  assert (Hmie : bv_bit mie j = false).
  { apply Hsupported. rewrite ScalarAccessMieGeneralMask.mie_mask_bits.
    rewrite (proj2 (N.eqb_neq j 1) H1), (proj2 (N.eqb_neq j 3) H3),
      (proj2 (N.eqb_neq j 5) H5), (proj2 (N.eqb_neq j 7) H7),
      (proj2 (N.eqb_neq j 9) H9), (proj2 (N.eqb_neq j 11) H11).
    reflexivity. }
  rewrite Hmie.
  destruct (N.eqb_spec j 13) as [->|H13].
  - rewrite sie_field_bit, Hmie. reflexivity.
  - change (Z.testbit 0 (Z.of_N j) = false).
    apply Z.bits_0.
Qed.

Theorem sail_read_sie_machine fallback s :
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  mie_write_old_supported (ST.register_lookup trap_mie_reg s) ->
  exists tr, sail_run (with_registers fallback) (Sail.read_CSR scalar_sie_addr) s
    (bv_and (ST.register_lookup trap_mie_reg s) (ST.register_lookup trap_mideleg_reg s)) s tr.
Proof.
  intros Hpriv Hmie.
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.inVirtualPrivilege tt) (fun virtual =>
      if virtual then
        ST.Defs.bind (ST.Defs.read_reg trap_mie_reg) (fun mie =>
        ST.Defs.bind (ST.Defs.read_reg (ST.R_bitvector_64 ST.hideleg))
          (fun delegation => Sail.lower_mie_to_vsie mie delegation))
      else
        ST.Defs.bind (ST.Defs.read_reg trap_mie_reg) (fun mie =>
        ST.Defs.bind (ST.Defs.read_reg trap_mideleg_reg)
          (fun delegation => ST.returnM (Sail.lower_mie mie delegation))))) s
    (bv_and (ST.register_lookup trap_mie_reg s) (ST.register_lookup trap_mideleg_reg s)) s tr).
  unfold Sail.inVirtualPrivilege.
  destruct (sail_read_reg_runs fallback s sail_priv_reg) as (tp & Hp).
  destruct (sail_read_reg_runs fallback s trap_mie_reg) as (tm & Hm).
  destruct (sail_read_reg_runs fallback s trap_mideleg_reg) as (td & Hd).
  exists ((tp ++ []) ++ tm ++ td ++ [])%list.
  eapply sail_run_bind.
  - eapply sail_run_bind; [exact Hp | cbn beta; constructor].
  - cbn beta iota zeta.
    rewrite Hpriv, CsrEquiv_SupervisorRw.privLevel_is_virtual_machine.
    eapply sail_run_bind; [exact Hm | cbn beta iota zeta].
    eapply sail_run_bind; [exact Hd | cbn beta iota zeta].
    rewrite sail_lower_mie_agrees by exact Hmie.
    constructor.
Qed.
