From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Hart CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate Bitfield.
From RocqVMProofs.SailEquiv Require Import ExecEquiv_Jump.

Open Scope Z_scope.
Import ListNotations.

(* Machine trap entry, direct/vectored [mtvec], for the two concrete cases
   used by the machine model:

     - machine timer interrupt (cause 7, interrupt bit 63 set)
     - synchronous illegal-instruction exception (cause 2)

   This file deliberately starts below interrupt selection/materialisation:
   [IrqEquivSelect] owns selecting the MTI cause.  Here we relate the
   encoded cause and the Sail [tvec_addr] target to the handwritten
   [take_trap]/[apply_trap] entry.  Selected Sail register runs are proved
   for [prepare_trap_vector]; the full [trap_handler_inner] register write
   suite is not composed here. *)

Definition mcause_mti : mword 64 := Z_to_bv 64 0x8000000000000007.
Definition mcause_illegal : mword 64 := Z_to_bv 64 2.

Definition trap_cause_word (is_irq : bool) (code : Z) : word64 :=
  if is_irq then bv_or (Z_to_bv 64 (Z.shiftl 1 63)) (Z_to_bv 64 code)
  else Z_to_bv 64 code.

Lemma trap_cause_word_mti : trap_cause_word true 7 = mcause_mti.
Proof.
  apply bv_eq. unfold trap_cause_word, mcause_mti. vm_compute. reflexivity.
Qed.

Lemma trap_cause_word_illegal : trap_cause_word false 2 = mcause_illegal.
Proof.
  apply bv_eq. unfold trap_cause_word, mcause_illegal. vm_compute. reflexivity.
Qed.

(* Writing xepc is controlled by hart support, not the current misa.C
   setting. The separate [align_pc] operation does consult current Zca. *)
Lemma sail_legalize_xepc_agrees (pc : word64) :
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

(* ------------------------------------------------------------------ *)
(* mtvec base: Sail's concat of bits [63:2] with zero equals the       *)
(* handwritten mask [bv_and tvec (bv_not 3)].                          *)
(* ------------------------------------------------------------------ *)

Lemma land_lnot3 (a : Z) (Ha : 0 <= a < 2 ^ 64) :
  Z.land a (Z.land (Z.lnot 3) (Z.ones 64)) = 4 * (a / 4).
Proof.
  rewrite Z.land_assoc.
  assert (Hland : Z.land a (Z.lnot 3) = a - Z.land a 3).
  { symmetry. apply Z.sub_land_same_l. }
  rewrite Hland.
  assert (Hmod : Z.land a 3 = a mod 4).
  { replace 3 with (Z.ones 2) by (vm_compute; reflexivity).
    rewrite Z.land_ones by lia. change (2 ^ 2) with 4. reflexivity. }
  rewrite Hmod.
  rewrite Z.land_ones by lia.
  replace (a - a mod 4) with (4 * (a / 4)).
  2: { pose proof (Z.div_mod a 4 ltac:(lia)) as H. lia. }
  rewrite Z.mod_small.
  2: { split.
       - apply Z.mul_nonneg_nonneg; [lia | apply Z.div_pos; lia].
       - pose proof (Z.mul_div_le a 4 ltac:(lia)) as H. lia. }
  reflexivity.
Qed.

Lemma extract_high62_unsigned (m : mword 64) :
  bv_wrap 62 (bv_unsigned m ≫ Z.of_N 2) = bv_unsigned m / 4.
Proof.
  pose proof (bv_unsigned_in_range 64 m) as Ha.
  change (bv_modulus 64) with (2 ^ 64) in Ha.
  change (Z.of_N 2) with 2.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 2) with 4.
  apply Z.mod_small.
  split.
  - apply Z.div_pos with (a := bv_unsigned m) (b := 4).
    + exact (proj1 Ha).
    + lia.
  - apply Z.div_lt_upper_bound with (q := 2 ^ 62).
    + lia.
    + replace (4 * 2 ^ 62) with (2 ^ 64) by (vm_compute; reflexivity).
      exact (proj2 Ha).
Qed.

Lemma mtvec_base_eq (m : mword 64) :
  @concat_vec 62 2 (@_get_Mtvec_Base m) (Z_to_bv 2 0) =
  bv_and m (bv_not (Z_to_bv 64 3)).
Proof.
  unfold _get_Mtvec_Base. change (64 - 1) with 63.
  change (@concat_vec 62 2 (subrange_vec_dec m 63 2) (Z_to_bv 2 0))
    with (bv_concat (62 + 2)%N (bv_extract 2 62 m) (Z_to_bv 2 0)).
  apply bv_eq.
  rewrite (concat_unsigned_add 62%N 2%N).
  rewrite bv_extract_unsigned, bv_and_unsigned, bv_not_unsigned.
  change (bv_unsigned (Z_to_bv 2 0)) with 0.
  change (bv_unsigned (Z_to_bv 64 3)) with 3.
  change (2 ^ Z.of_N 2) with 4.
  rewrite extract_high62_unsigned.
  rewrite bv_wrap_land.
  change (Z.of_N (MachineWord.Z_idx 64)) with 64.
  rewrite land_lnot3 by
    (pose proof (bv_unsigned_in_range 64 m) as H;
     change (bv_modulus 64) with (2 ^ 64) in H; exact H).
  assert (Hmul : bv_unsigned m / 4 * 4 = 4 * (bv_unsigned m / 4))
    by apply Z.mul_comm.
  rewrite Hmul. rewrite Z.add_0_r. reflexivity.
Qed.

Lemma get_Mtvec_Mode_extract (tvec : mword 64) :
  _get_Mtvec_Mode tvec = bv_extract 0 2 tvec.
Proof.
  unfold _get_Mtvec_Mode, subrange_vec_dec.
  rewrite autocast_refl.
  unfold to_word_idx.
  rewrite MachineWord.cast_idx_refl.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Sail tvec_addr target, direct and vectored, for the two causes.     *)
(* ------------------------------------------------------------------ *)

Lemma tvec_addr_mti_direct (tvec : mword 64) :
  _get_Mtvec_Mode tvec = Z_to_bv 2 0 ->
  tvec_addr tvec mcause_mti = Some (bv_and tvec (bv_not (Z_to_bv 64 3))).
Proof.
  intro Hmode.
  unfold tvec_addr.
  rewrite Hmode.
  cbn [trapVectorMode_forwards].
  rewrite mtvec_base_eq.
  reflexivity.
Qed.

Lemma tvec_addr_mti_vectored (tvec : mword 64) :
  _get_Mtvec_Mode tvec = Z_to_bv 2 1 ->
  tvec_addr tvec mcause_mti =
    Some (bv_add_Z (bv_and tvec (bv_not (Z_to_bv 64 3))) 28).
Proof.
  intro Hmode.
  unfold tvec_addr.
  rewrite Hmode.
  cbn [trapVectorMode_forwards].
  rewrite mtvec_base_eq.
  reflexivity.
Qed.

Lemma tvec_addr_illegal_direct (tvec : mword 64) :
  _get_Mtvec_Mode tvec = Z_to_bv 2 0 ->
  tvec_addr tvec mcause_illegal = Some (bv_and tvec (bv_not (Z_to_bv 64 3))).
Proof.
  intro Hmode.
  unfold tvec_addr.
  rewrite Hmode.
  cbn [trapVectorMode_forwards].
  rewrite mtvec_base_eq.
  reflexivity.
Qed.

Lemma tvec_addr_illegal_vectored (tvec : mword 64) :
  _get_Mtvec_Mode tvec = Z_to_bv 2 1 ->
  tvec_addr tvec mcause_illegal = Some (bv_and tvec (bv_not (Z_to_bv 64 3))).
Proof.
  intro Hmode.
  unfold tvec_addr.
  rewrite Hmode.
  cbn [trapVectorMode_forwards].
  rewrite mtvec_base_eq.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Handwritten [trap_vector_pc] on the same mode inputs.               *)
(* ------------------------------------------------------------------ *)

Lemma trap_vector_pc_mti_vectored (tvec : mword 64) :
  bv_extract 0 2 tvec = Z_to_bv 2 1 ->
  trap_vector_pc tvec true 7 =
    bv_add_Z (bv_and tvec (bv_not (Z_to_bv 64 3))) 28.
Proof.
  intro Hmode.
  unfold trap_vector_pc.
  change (@bv_extract 64 0 2 tvec = Z_to_bv 2 1) in Hmode.
  rewrite Hmode.
  cbn.
  reflexivity.
Qed.

Lemma trap_vector_pc_mti_direct (tvec : mword 64) :
  bv_extract 0 2 tvec = Z_to_bv 2 0 ->
  trap_vector_pc tvec true 7 = bv_and tvec (bv_not (Z_to_bv 64 3)).
Proof.
  intro Hmode.
  unfold trap_vector_pc.
  change (@bv_extract 64 0 2 tvec = Z_to_bv 2 0) in Hmode.
  rewrite Hmode.
  cbn.
  reflexivity.
Qed.

Lemma trap_vector_pc_illegal (tvec : mword 64) :
  trap_vector_pc tvec false 2 = bv_and tvec (bv_not (Z_to_bv 64 3)).
Proof.
  unfold trap_vector_pc.
  cbn.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Direct target agreement between Sail [tvec_addr] and [trap_vector_pc]. *)
(* ------------------------------------------------------------------ *)

Theorem tvec_addr_mti_vectored_agrees (tvec : mword 64) :
  bv_extract 0 2 tvec = Z_to_bv 2 1 ->
  tvec_addr tvec mcause_mti = Some (trap_vector_pc tvec true 7).
Proof.
  intro Hmode.
  rewrite (trap_vector_pc_mti_vectored tvec Hmode).
  apply tvec_addr_mti_vectored.
  rewrite get_Mtvec_Mode_extract. exact Hmode.
Qed.

Theorem tvec_addr_mti_direct_agrees (tvec : mword 64) :
  bv_extract 0 2 tvec = Z_to_bv 2 0 ->
  tvec_addr tvec mcause_mti = Some (trap_vector_pc tvec true 7).
Proof.
  intro Hmode.
  rewrite (trap_vector_pc_mti_direct tvec Hmode).
  apply tvec_addr_mti_direct.
  rewrite get_Mtvec_Mode_extract. exact Hmode.
Qed.

Theorem tvec_addr_illegal_direct_agrees (tvec : mword 64) :
  bv_extract 0 2 tvec = Z_to_bv 2 0 ->
  tvec_addr tvec mcause_illegal = Some (trap_vector_pc tvec false 2).
Proof.
  intro Hmode.
  rewrite trap_vector_pc_illegal.
  apply tvec_addr_illegal_direct.
  rewrite get_Mtvec_Mode_extract. exact Hmode.
Qed.

Theorem tvec_addr_illegal_vectored_agrees (tvec : mword 64) :
  bv_extract 0 2 tvec = Z_to_bv 2 1 ->
  tvec_addr tvec mcause_illegal = Some (trap_vector_pc tvec false 2).
Proof.
  intro Hmode.
  rewrite trap_vector_pc_illegal.
  apply tvec_addr_illegal_vectored.
  rewrite get_Mtvec_Mode_extract. exact Hmode.
Qed.

(* ------------------------------------------------------------------ *)
(* Handwritten machine entry: mcause and PC.                           *)
(* ------------------------------------------------------------------ *)

Lemma take_trap_machine_mcause cs pc is_irq code tval :
  let '(_, _, cs') := take_trap cs PrivM pc is_irq code tval in
  csr_mcause cs' = trap_cause_word is_irq code.
Proof.
  unfold take_trap, trap_cause_word. cbn. reflexivity.
Qed.

Lemma apply_trap_machine_pc h is_irq code tval :
  hart_priv h = PrivM ->
  hart_pc (apply_trap h is_irq code tval) =
  trap_vector_pc (csr_mtvec (hart_csr h)) is_irq code.
Proof.
  intros H. unfold apply_trap, take_trap. rewrite H. cbn. reflexivity.
Qed.

Lemma apply_trap_machine_mcause h is_irq code tval :
  hart_priv h = PrivM ->
  csr_mcause (hart_csr (apply_trap h is_irq code tval)) =
  trap_cause_word is_irq code.
Proof.
  intros H. unfold apply_trap, take_trap, bump_counters, set_counters.
  rewrite H. cbn. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Concrete MTI / illegal-instruction entry agreements.                *)
(* ------------------------------------------------------------------ *)

Theorem apply_trap_mti_vectored_pc_agrees h tval :
  hart_priv h = PrivM ->
  bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1 ->
  tvec_addr (csr_mtvec (hart_csr h)) mcause_mti =
  Some (hart_pc (apply_trap h true 7 tval)).
Proof.
  intros Hpriv Hmode.
  rewrite apply_trap_machine_pc by exact Hpriv.
  rewrite tvec_addr_mti_vectored_agrees by exact Hmode.
  reflexivity.
Qed.

Theorem apply_trap_mti_direct_pc_agrees h tval :
  hart_priv h = PrivM ->
  bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 ->
  tvec_addr (csr_mtvec (hart_csr h)) mcause_mti =
  Some (hart_pc (apply_trap h true 7 tval)).
Proof.
  intros Hpriv Hmode.
  rewrite apply_trap_machine_pc by exact Hpriv.
  rewrite tvec_addr_mti_direct_agrees by exact Hmode.
  reflexivity.
Qed.

Theorem apply_trap_illegal_direct_pc_agrees h tval :
  hart_priv h = PrivM ->
  bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 ->
  tvec_addr (csr_mtvec (hart_csr h)) mcause_illegal =
  Some (hart_pc (apply_trap h false 2 tval)).
Proof.
  intros Hpriv Hmode.
  rewrite apply_trap_machine_pc by exact Hpriv.
  rewrite tvec_addr_illegal_direct_agrees by exact Hmode.
  reflexivity.
Qed.

Theorem apply_trap_illegal_vectored_pc_agrees h tval :
  hart_priv h = PrivM ->
  bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1 ->
  tvec_addr (csr_mtvec (hart_csr h)) mcause_illegal =
  Some (hart_pc (apply_trap h false 2 tval)).
Proof.
  intros Hpriv Hmode.
  rewrite apply_trap_machine_pc by exact Hpriv.
  rewrite tvec_addr_illegal_vectored_agrees by exact Hmode.
  reflexivity.
Qed.

Theorem apply_trap_mti_mcause h tval :
  hart_priv h = PrivM ->
  csr_mcause (hart_csr (apply_trap h true 7 tval)) = mcause_mti.
Proof.
  intro Hpriv.
  rewrite apply_trap_machine_mcause by exact Hpriv.
  rewrite trap_cause_word_mti. reflexivity.
Qed.

Theorem apply_trap_illegal_mcause h tval :
  hart_priv h = PrivM ->
  csr_mcause (hart_csr (apply_trap h false 2 tval)) = mcause_illegal.
Proof.
  intro Hpriv.
  rewrite apply_trap_machine_mcause by exact Hpriv.
  rewrite trap_cause_word_illegal. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Selected Sail register run: [prepare_trap_vector] reads mtvec and    *)
(* returns the agreed target.  Full [trap_handler_inner] is not claimed.*)
(* ------------------------------------------------------------------ *)

Definition sail_mtvec_reg : ST.register := ST.R_bitvector_64 ST.mtvec.

Lemma prepare_trap_vector_machine_runs fallback s cause target :
  tvec_addr (ST.register_lookup sail_mtvec_reg s) cause = Some target ->
  exists tr, sail_run (with_registers fallback)
    (Sail.prepare_trap_vector ST.Machine cause) s target s tr.
Proof.
  intro H.
  destruct (SailIrqUpdate.read_reg_runs fallback s sail_mtvec_reg) as [tr Hread].
  exists (@app (SI.iEvent (fun _ : Type => ST.exception)) tr nil).
  unfold Sail.prepare_trap_vector.
  eapply sail_run_bind; [exact Hread |].
  cbn beta iota zeta.
  rewrite H.
  constructor.
Qed.

Theorem prepare_trap_vector_mti_vectored_runs fallback s :
  bv_extract 0 2 (ST.register_lookup sail_mtvec_reg s) = Z_to_bv 2 1 ->
  exists tr, sail_run (with_registers fallback)
    (Sail.prepare_trap_vector ST.Machine mcause_mti) s
    (bv_add_Z (bv_and (ST.register_lookup sail_mtvec_reg s)
      (bv_not (Z_to_bv 64 3))) 28) s tr.
Proof.
  intro Hmode.
  pose proof (tvec_addr_mti_vectored_agrees
    (ST.register_lookup sail_mtvec_reg s) Hmode) as Ht.
  destruct (prepare_trap_vector_machine_runs fallback s mcause_mti
    (trap_vector_pc (ST.register_lookup sail_mtvec_reg s) true 7) Ht)
    as [tr Hrun].
  exists tr.
  rewrite (trap_vector_pc_mti_vectored
    (ST.register_lookup sail_mtvec_reg s) Hmode) in Hrun.
  exact Hrun.
Qed.

(* Semantic assumptions and known source-level gaps, for parent review:

   1. [legalize_epc] in src/ISA/CSR.v always clears target bit 0.  Sail's
      [legalize_xepc] clears bit 0 only when [Ext_Zca] is enabled; otherwise
      it clears bits [1:0].  Full mepc equality therefore needs the same
      Zca/misa.C assumption (or a source fix).

   2. In the machine branch, [take_trap] does not write Sail's mstatus[39]
      (MPV) or mstatus[38] (GVA); Sail's [trap_handler_inner] writes both.
      Full mstatus equality requires these bits to already be zero.

   3. [apply_trap] calls [bump_counters false]; Sail trap entry also runs
      trigger/extension bookkeeping ([track_trap], trigger matches,
      Zicfilp preservation) inside [trap_handler_inner].  Counter and full
      CSR-state equality are not claimed here.

   4. Interrupt selection/materialisation is intentionally not duplicated;
      this module consumes the concrete MTI cause [mcause_mti]. *)
