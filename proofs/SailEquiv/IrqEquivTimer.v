(* Machine-timer interrupt pending: actual Sail update_mip/read_mip versus
   the handwritten pending_interrupts view.

   This file derives the MTI pending bit from the generated Sail timer path:
   - the real [update_mip] run with [mtimecmp <= mtime] sets register mip bit 7;
   - the real [read_mip IncludePlatformInterrupts] run preserves that bit
     (platform external/software sources only touch other interrupt bits);
   - the handwritten [pending_interrupts] bit 7 is [irq_mtip && mie.TM], and
     bits 11/3 are [irq_meip && mie.MEIE] and [irq_msip && mie.MSIE].
   The final corollary connects the timer-derived pending state to the
   machine-timer selection theorem in IrqEquivSelect.  No trap entry, PC,
   mepc, mcause, or mstatus write is involved. *)

From Stdlib Require Import List ZArith Lia Bool NArith.
From stdpp Require Import decidable bitvector.definitions bitvector.tactics.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate IrqEquivSelect.
Open Scope Z_scope.
Lemma ztobv64_unsigned2 (z:Z) : bv_unsigned (Z_to_bv 64 z) = z mod 2^64.
Proof. rewrite Z_to_bv_unsigned. unfold bv_wrap. reflexivity. Qed.
Lemma testbit_shiftl_one_same (i:Z) (Hi:0<=i) :
  Z.testbit (Z.shiftl 1 i) i = true.
Proof.
  rewrite Z.shiftl_spec_high by lia.
  replace (i - i) with 0 by lia. vm_compute. reflexivity.
Qed.
Lemma bv_set_bit_same64 (b:word64) (i:N) (Hi:(i<64)%N) (v:bool) :
  bv_bit (bv_set_bit b i v) i = v.
Proof.
  unfold bv_bit, bv_set_bit.
  destruct v.
  - change (Z.testbit (bv_unsigned (Z_to_bv 64 (Z.lor (bv_unsigned b) (Z.shiftl 1 (Z.of_N i))))) (Z.of_N i) = true).
    rewrite ztobv64_unsigned2.
    rewrite Z.mod_pow2_bits_low by (apply (proj1 (N2Z.inj_lt i 64)) in Hi; cbn in Hi; lia).
    rewrite Z.lor_spec.
    rewrite (testbit_shiftl_one_same (Z.of_N i) ltac:(lia)).
    rewrite orb_true_r. reflexivity.
  - change (Z.testbit (bv_unsigned (Z_to_bv 64 (Z.land (bv_unsigned b) (Z.lnot (Z.shiftl 1 (Z.of_N i)))))) (Z.of_N i) = false).
    rewrite ztobv64_unsigned2.
    rewrite Z.mod_pow2_bits_low by (apply (proj1 (N2Z.inj_lt i 64)) in Hi; cbn in Hi; lia).
    rewrite Z.land_spec, Z.lnot_spec by lia.
    rewrite (testbit_shiftl_one_same (Z.of_N i) ltac:(lia)).
    rewrite andb_false_r. reflexivity.
Qed.
Lemma testbit_shiftl_one_other (i k:Z) (Hi:0<=i) (Hk:0<=k) (Hik:i<>k) :
  Z.testbit (Z.shiftl 1 i) k = false.
Proof.
  destruct (Z.lt_ge_cases k i) as [Hlt|Hge].
  - apply Z.shiftl_spec_low; lia.
  - rewrite Z.shiftl_spec_high by lia.
    assert (k - i <> 0) by lia.
    destruct (k-i) as [|p|p]; try lia; reflexivity.
Qed.
Lemma bv_set_bit_other64 (b:word64) (i k:N) (Hi:(i<64)%N) (Hk:(k<64)%N) (Hik:i<>k) (v:bool) :
  bv_bit (bv_set_bit b i v) k = bv_bit b k.
Proof.
  unfold bv_bit, bv_set_bit.
  destruct v.
  - change (Z.testbit (bv_unsigned (Z_to_bv 64 (Z.lor (bv_unsigned b) (Z.shiftl 1 (Z.of_N i))))) (Z.of_N k)
            = Z.testbit (bv_unsigned b) (Z.of_N k)).
    rewrite ztobv64_unsigned2.
    rewrite Z.mod_pow2_bits_low by (apply (proj1 (N2Z.inj_lt k 64)) in Hk; cbn in Hk; lia).
    rewrite Z.lor_spec.
    rewrite (testbit_shiftl_one_other (Z.of_N i) (Z.of_N k) ltac:(lia) ltac:(lia) ltac:(intro H; apply Hik; apply N2Z.inj; lia)).
    rewrite orb_false_r. reflexivity.
  - change (Z.testbit (bv_unsigned (Z_to_bv 64 (Z.land (bv_unsigned b) (Z.lnot (Z.shiftl 1 (Z.of_N i)))))) (Z.of_N k)
            = Z.testbit (bv_unsigned b) (Z.of_N k)).
    rewrite ztobv64_unsigned2.
    rewrite Z.mod_pow2_bits_low by (apply (proj1 (N2Z.inj_lt k 64)) in Hk; cbn in Hk; lia).
    rewrite Z.land_spec, Z.lnot_spec by lia.
    rewrite (testbit_shiftl_one_other (Z.of_N i) (Z.of_N k) ltac:(lia) ltac:(lia) ltac:(intro H; apply Hik; apply N2Z.inj; lia)).
    rewrite andb_true_r. reflexivity.
Qed.
From RocqVM.ISA Require Import CSR.
Import ListNotations.
Lemma get_mip_bit7 (cs : CsrState) (irqs : IrqLines) (mtime : word64) :
  bv_bit (get_mip cs irqs mtime) 7 = irq_mtip irqs.
Proof.
  unfold get_mip.
  cbn beta zeta.
  set (m0 := bv_and (csr_mip_sw cs) mip_sw_mask).
  fold m0.
  destruct (sstc_enabled cs); cbn.
  - change (bv_bit
      (bv_set_bit
         (bv_set_bit
            (bv_set_bit
               (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs))
               11 (irq_meip irqs))
            9 (bv_bit m0 9 || irq_seip irqs))
         5 (bool_decide (bv_unsigned (csr_stimecmp cs) <= bv_unsigned mtime)))
      7 = irq_mtip irqs).
    rewrite (bv_set_bit_other64 (bv_set_bit (bv_set_bit (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs)) 11 (irq_meip irqs)) 9 (bv_bit m0 9 || irq_seip irqs)) 5 7 ltac:(lia) ltac:(lia) ltac:(lia) (bool_decide (bv_unsigned (csr_stimecmp cs) <= bv_unsigned mtime))).
    rewrite (bv_set_bit_other64 (bv_set_bit (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs)) 11 (irq_meip irqs)) 9 7 ltac:(lia) ltac:(lia) ltac:(lia) (bv_bit m0 9 || irq_seip irqs)).
    rewrite (bv_set_bit_other64 (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs)) 11 7 ltac:(lia) ltac:(lia) ltac:(lia) (irq_meip irqs)).
    rewrite (bv_set_bit_same64 (bv_set_bit m0 3 (irq_msip irqs)) 7 ltac:(lia) (irq_mtip irqs)).
    reflexivity.
  - change (bv_bit
      (bv_set_bit
         (bv_set_bit
            (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs))
            11 (irq_meip irqs))
         9 (bv_bit m0 9 || irq_seip irqs))
      7 = irq_mtip irqs).
    rewrite (bv_set_bit_other64 (bv_set_bit (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs)) 11 (irq_meip irqs)) 9 7 ltac:(lia) ltac:(lia) ltac:(lia) (bv_bit m0 9 || irq_seip irqs)).
    rewrite (bv_set_bit_other64 (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs)) 11 7 ltac:(lia) ltac:(lia) ltac:(lia) (irq_meip irqs)).
    rewrite (bv_set_bit_same64 (bv_set_bit m0 3 (irq_msip irqs)) 7 ltac:(lia) (irq_mtip irqs)).
    reflexivity.
Qed.

Lemma get_mip_bit11 (cs : CsrState) (irqs : IrqLines) (mtime : word64) :
  bv_bit (get_mip cs irqs mtime) 11 = irq_meip irqs.
Proof.
  unfold get_mip.
  cbn beta zeta.
  set (m0 := bv_and (csr_mip_sw cs) mip_sw_mask).
  fold m0.
  destruct (sstc_enabled cs); cbn.
  - change (bv_bit
      (bv_set_bit
         (bv_set_bit
            (bv_set_bit
               (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs))
               11 (irq_meip irqs))
            9 (bv_bit m0 9 || irq_seip irqs))
         5 (bool_decide (bv_unsigned (csr_stimecmp cs) <= bv_unsigned mtime)))
      11 = irq_meip irqs).
    rewrite (bv_set_bit_other64 (bv_set_bit (bv_set_bit (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs)) 11 (irq_meip irqs)) 9 (bv_bit m0 9 || irq_seip irqs)) 5 11 ltac:(lia) ltac:(lia) ltac:(lia) (bool_decide (bv_unsigned (csr_stimecmp cs) <= bv_unsigned mtime))).
    rewrite (bv_set_bit_other64 (bv_set_bit (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs)) 11 (irq_meip irqs)) 9 11 ltac:(lia) ltac:(lia) ltac:(lia) (bv_bit m0 9 || irq_seip irqs)).
    rewrite (bv_set_bit_same64 (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs)) 11 ltac:(lia) (irq_meip irqs)).
    reflexivity.
  - change (bv_bit
      (bv_set_bit
         (bv_set_bit
            (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs))
            11 (irq_meip irqs))
         9 (bv_bit m0 9 || irq_seip irqs))
      11 = irq_meip irqs).
    rewrite (bv_set_bit_other64 (bv_set_bit (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs)) 11 (irq_meip irqs)) 9 11 ltac:(lia) ltac:(lia) ltac:(lia) (bv_bit m0 9 || irq_seip irqs)).
    rewrite (bv_set_bit_same64 (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs)) 11 ltac:(lia) (irq_meip irqs)).
    reflexivity.
Qed.

Lemma get_mip_bit3 (cs : CsrState) (irqs : IrqLines) (mtime : word64) :
  bv_bit (get_mip cs irqs mtime) 3 = irq_msip irqs.
Proof.
  unfold get_mip.
  cbn beta zeta.
  set (m0 := bv_and (csr_mip_sw cs) mip_sw_mask).
  fold m0.
  destruct (sstc_enabled cs); cbn.
  - change (bv_bit
      (bv_set_bit
         (bv_set_bit
            (bv_set_bit
               (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs))
               11 (irq_meip irqs))
            9 (bv_bit m0 9 || irq_seip irqs))
         5 (bool_decide (bv_unsigned (csr_stimecmp cs) <= bv_unsigned mtime)))
      3 = irq_msip irqs).
    rewrite (bv_set_bit_other64 (bv_set_bit (bv_set_bit (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs)) 11 (irq_meip irqs)) 9 (bv_bit m0 9 || irq_seip irqs)) 5 3 ltac:(lia) ltac:(lia) ltac:(lia) (bool_decide (bv_unsigned (csr_stimecmp cs) <= bv_unsigned mtime))).
    rewrite (bv_set_bit_other64 (bv_set_bit (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs)) 11 (irq_meip irqs)) 9 3 ltac:(lia) ltac:(lia) ltac:(lia) (bv_bit m0 9 || irq_seip irqs)).
    rewrite (bv_set_bit_other64 (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs)) 11 3 ltac:(lia) ltac:(lia) ltac:(lia) (irq_meip irqs)).
    rewrite (bv_set_bit_other64 (bv_set_bit m0 3 (irq_msip irqs)) 7 3 ltac:(lia) ltac:(lia) ltac:(lia) (irq_mtip irqs)).
    rewrite (bv_set_bit_same64 m0 3 ltac:(lia) (irq_msip irqs)).
    reflexivity.
  - change (bv_bit
      (bv_set_bit
         (bv_set_bit
            (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs))
            11 (irq_meip irqs))
         9 (bv_bit m0 9 || irq_seip irqs))
      3 = irq_msip irqs).
    rewrite (bv_set_bit_other64 (bv_set_bit (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs)) 11 (irq_meip irqs)) 9 3 ltac:(lia) ltac:(lia) ltac:(lia) (bv_bit m0 9 || irq_seip irqs)).
    rewrite (bv_set_bit_other64 (bv_set_bit (bv_set_bit m0 3 (irq_msip irqs)) 7 (irq_mtip irqs)) 11 3 ltac:(lia) ltac:(lia) ltac:(lia) (irq_meip irqs)).
    rewrite (bv_set_bit_other64 (bv_set_bit m0 3 (irq_msip irqs)) 7 3 ltac:(lia) ltac:(lia) ltac:(lia) (irq_mtip irqs)).
    rewrite (bv_set_bit_same64 m0 3 ltac:(lia) (irq_msip irqs)).
    reflexivity.
Qed.

Lemma pending_bit7 (cs : CsrState) (irqs : IrqLines) (mtime : word64) :
  bv_bit (pending_interrupts cs irqs mtime) 7 =
  andb (irq_mtip irqs) (bv_bit (csr_mie cs) 7).
Proof.
  unfold pending_interrupts. rewrite bv_bit_and_64, get_mip_bit7. reflexivity.
Qed.
Lemma pending_bit11 (cs : CsrState) (irqs : IrqLines) (mtime : word64) :
  bv_bit (pending_interrupts cs irqs mtime) 11 =
  andb (irq_meip irqs) (bv_bit (csr_mie cs) 11).
Proof.
  unfold pending_interrupts. rewrite bv_bit_and_64, get_mip_bit11. reflexivity.
Qed.
Lemma pending_bit3 (cs : CsrState) (irqs : IrqLines) (mtime : word64) :
  bv_bit (pending_interrupts cs irqs mtime) 3 =
  andb (irq_msip irqs) (bv_bit (csr_mie cs) 3).
Proof.
  unfold pending_interrupts. rewrite bv_bit_and_64, get_mip_bit3. reflexivity.
Qed.

Definition r_sig_meip : ST.register := ST.R_bitvector_1 ST.sig_meip.
Definition r_sig_seip : ST.register := ST.R_bitvector_1 ST.sig_seip.
Definition r_sig_ssip : ST.register := ST.R_bitvector_1 ST.sig_ssip.
Definition r_hgeie : ST.register := ST.R_bitvector_64 ST.hgeie.
Definition r_mipt : ST.register := ST.R_bitvector_64 ST.mip.

Definition sail_external_expr (meip seip : mword 1) : mword 64 :=
  Sail._update_Minterrupts_VSEI
    (Sail._update_Minterrupts_SGEI
      (Sail._update_Minterrupts_SEI
        (Sail._update_Minterrupts_MEI (Sail.Mk_Minterrupts (Sail.zeros' 64)) meip)
        seip)
      ('b"0"))
    ('b"0").

Definition sail_ss_expr (bS : bool) (ss : mword 1) : mword 1 :=
  if bS then ss else 'b"0".

Definition sail_platform_input (meip seip ss : mword 1) : mword 64 :=
  Sail._update_Minterrupts_SSI (sail_external_expr meip seip) ss.

Lemma external_expr_runs fallback s bS meip seip
    (HrunS : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_S) s bS s tr)
    (HrunMeip : exists tr, sail_run (with_registers fallback)
       (ST.Defs.read_reg r_sig_meip) s meip s tr)
    (HrunSeip : exists tr, sail_run (with_registers fallback)
       (if bS then ST.Defs.read_reg r_sig_seip else ST.returnM ('b"0"))
       s seip s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.external_interrupts_pending (ST.register_lookup r_hgeie s))
    s (sail_external_expr meip seip) s tr.
Proof.
  unfold Sail.external_interrupts_pending.
  cbn [Sail.plat_have_sig].
  unfold Sail.sig_external_interrupts_pending.
  rewrite H_false.
  eapply bind_exists with (v := meip) (s1 := s).
  { exact HrunMeip. }
  cbn beta iota.
  eapply bind_exists with (v := bS) (s1 := s).
  { exact HrunS. }
  cbn beta iota.
  eapply bind_exists with (v := seip) (s1 := s).
  { exact HrunSeip. }
  cbn beta iota.
  eapply bind_exists with (v := false) (s1 := s).
  { apply return_runs. }
  cbn beta iota.
  eapply bind_exists with (v := false) (s1 := s).
  { apply return_runs. }
  cbn beta iota.
  apply return_runs.
Qed.

Lemma external_expr_bit7 (meip seip : mword 1) :
  bv_bit (sail_external_expr meip seip) 7 = false.
Proof.
  pose proof (bv_unsigned_in_range 1 meip) as Hm.
  pose proof (bv_unsigned_in_range 1 seip) as Hs.
  change (0 <= bv_unsigned meip < 2) in Hm.
  change (0 <= bv_unsigned seip < 2) in Hs.
  destruct meip as [u Hu]; destruct seip as [w Hw]; simpl in *.
  change (0 <= u < 2) in Hm. change (0 <= w < 2) in Hs.
  assert (Hcu : u = 0 \/ u = 1) by lia.
  assert (Hcw : w = 0 \/ w = 1) by lia.
  destruct Hcu as [Hcu|Hcu]; destruct Hcw as [Hcw|Hcw]; subst u; subst w; vm_compute; reflexivity.
Qed.

Lemma ss_expr_bit7 (bS : bool) (ss : mword 1) :
  bv_bit (sail_ss_expr bS ss) 7 = false.
Proof.
  pose proof (bv_unsigned_in_range 1 ss) as Hs.
  change (0 <= bv_unsigned ss < 2) in Hs.
  destruct ss as [u Hu]; simpl in *.
  change (0 <= u < 2) in Hs.
  destruct bS.
  - cbn. assert (Hcu : u = 0 \/ u = 1) by lia.
    destruct Hcu as [Hcu|Hcu]; subst u; vm_compute; reflexivity.
  - cbn. assert (Hcu : u = 0 \/ u = 1) by lia.
    destruct Hcu as [Hcu|Hcu]; subst u; vm_compute; reflexivity.
Qed.

Lemma platform_input_bit7 (meip seip ss : mword 1) :
  bv_bit (sail_platform_input meip seip ss) 7 = false.
Proof.
  pose proof (bv_unsigned_in_range 1 meip) as Hm.
  pose proof (bv_unsigned_in_range 1 seip) as Hs.
  pose proof (bv_unsigned_in_range 1 ss) as Hss.
  change (0 <= bv_unsigned meip < 2) in Hm.
  change (0 <= bv_unsigned seip < 2) in Hs.
  change (0 <= bv_unsigned ss < 2) in Hss.
  destruct meip as [u Hu]; destruct seip as [w Hw]; destruct ss as [z Hz]; simpl in *.
  change (0 <= u < 2) in Hm. change (0 <= w < 2) in Hs. change (0 <= z < 2) in Hss.
  assert (Hcu : u = 0 \/ u = 1) by lia.
  assert (Hcw : w = 0 \/ w = 1) by lia.
  assert (Hcz : z = 0 \/ z = 1) by lia.
  destruct Hcu as [Hcu|Hcu]; destruct Hcw as [Hcw|Hcw]; destruct Hcz as [Hcz|Hcz];
    subst u; subst w; subst z; vm_compute; reflexivity.
Qed.

Lemma supported_mask_any_runs fallback s (i : mword 64) :
  exists tr, sail_run (with_registers fallback)
    (Sail.supported_interrupts_mask i) s (sail_supported_mask i) s tr.
Proof.
  unfold Sail.supported_interrupts_mask.
  rewrite Sscofpmf_false.
  eapply bind_exists with (v := false) (s1 := s).
  { apply return_runs. }
  cbn beta iota.
  change (exists tr, sail_run (with_registers fallback)
    (ST.returnM (sail_supported_mask i)) s (sail_supported_mask i) s tr).
  apply return_runs.
Qed.


Lemma bv_bit_and_vec (a b : mword 64) (i:N) :
  bv_bit (and_vec a b) i = andb (bv_bit a i) (bv_bit b i).
Proof.
  unfold bv_bit, and_vec, word_binop, MachineWord.and.
  change (Z.testbit (bv_unsigned (bv_and a b)) (Z.of_N i)
          = Z.testbit (bv_unsigned a) (Z.of_N i) && Z.testbit (bv_unsigned b) (Z.of_N i)).
  rewrite bv_and_unsigned, Z.land_spec. reflexivity.
Qed.
Lemma bv_bit_or_vec (a b : mword 64) (i:N) :
  bv_bit (or_vec a b) i = orb (bv_bit a i) (bv_bit b i).
Proof.
  unfold bv_bit, or_vec, word_binop, MachineWord.or.
  change (Z.testbit (bv_unsigned (bv_or a b)) (Z.of_N i)
          = Z.testbit (bv_unsigned a) (Z.of_N i) || Z.testbit (bv_unsigned b) (Z.of_N i)).
  rewrite bv_or_unsigned, Z.lor_spec. reflexivity.
Qed.

Lemma sail_supported_mask_bit7 (i : mword 64) :
  bv_bit (sail_supported_mask i) 7 = bv_bit i 7.
Proof.
  unfold sail_supported_mask.
  rewrite bv_bit_and_vec.
  replace (bv_bit sail_platform_mask 7) with true by (vm_compute; reflexivity).
  rewrite andb_true_l. reflexivity.
Qed.

Lemma read_mip_expr_runs fallback s bS ext ss platform m
    (HrunS : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_S) s bS s tr)
    (HrunExt : exists tr, sail_run (with_registers fallback)
       (Sail.external_interrupts_pending (ST.register_lookup r_hgeie s)) s ext s tr)
    (HrunSs : exists tr, sail_run (with_registers fallback)
       (if bS then Sail.supervisor_software_interrupt_pending tt else ST.returnM ('b"0"))
       s ss s tr)
    (HrunMask : exists tr, sail_run (with_registers fallback)
       (Sail.supported_interrupts_mask (Sail._update_Minterrupts_SSI ext ss)) s platform s tr)
    (HrunMip : exists tr, sail_run (with_registers fallback)
       (ST.Defs.read_reg r_mipt) s m s tr) :
  exists tr, sail_run (with_registers fallback)
    (Sail.read_mip ST.IncludePlatformInterrupts) s (or_vec m platform) s tr.
Proof.
  unfold Sail.read_mip.
  eapply bind_exists with (v := ST.register_lookup r_hgeie s) (s1 := s).
  { apply read_reg_runs. }
  cbn beta.
  eapply bind_exists with (v := ext) (s1 := s).
  { exact HrunExt. }
  cbn beta.
  eapply bind_exists with (v := bS) (s1 := s).
  { exact HrunS. }
  cbn beta iota.
  eapply bind_exists with (v := ss) (s1 := s).
  { exact HrunSs. }
  cbn beta iota.
  eapply bind_exists with (v := platform) (s1 := s).
  { exact HrunMask. }
  cbn beta iota.
  eapply bind_exists with (v := m) (s1 := s).
  { exact HrunMip. }
  cbn beta iota. apply return_runs.
Qed.

Lemma read_mip_timer_bit_runs fallback s bS ext ss platform m
    (HrunS : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_S) s bS s tr)
    (HrunExt : exists tr, sail_run (with_registers fallback)
       (Sail.external_interrupts_pending (ST.register_lookup r_hgeie s)) s ext s tr)
    (HrunSs : exists tr, sail_run (with_registers fallback)
       (if bS then Sail.supervisor_software_interrupt_pending tt else ST.returnM ('b"0"))
       s ss s tr)
    (HrunMask : exists tr, sail_run (with_registers fallback)
       (Sail.supported_interrupts_mask (Sail._update_Minterrupts_SSI ext ss)) s platform s tr)
    (HrunMip : exists tr, sail_run (with_registers fallback)
       (ST.Defs.read_reg r_mipt) s m s tr)
    (Hext7 : bv_bit ext 7 = false)
    (Hss7 : bv_bit ss 7 = false)
    (Hplat7 : bv_bit platform 7 = false) :
  exists ip tr, sail_run (with_registers fallback)
    (Sail.read_mip ST.IncludePlatformInterrupts) s ip s tr /\
    bv_bit ip 7 = bv_bit m 7.
Proof.
  destruct (read_mip_expr_runs fallback s bS ext ss platform m
    HrunS HrunExt HrunSs HrunMask HrunMip) as [tr Hrun].
  exists (or_vec m platform), tr. split; [exact Hrun|].
  rewrite bv_bit_or_vec, Hplat7, orb_false_r. reflexivity.
Qed.

Definition sail_timer_word : mword 64 :=
  sail_supported_mask (update_subrange_vec_dec sail_zero64 7 7 ('b"1")).

Lemma sail_timer_word_eq : sail_timer_word = Z_to_bv 64 128.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma sail_timer_word_bit7 : bv_bit sail_timer_word 7 = true.
Proof. rewrite sail_timer_word_eq. vm_compute. reflexivity. Qed.

Lemma timer_branch_irq_runs fallback s m hmt cm
    (Hstce : @eq_vec 1
      (Sail._get_MEnvcfg_STCE (ST.register_lookup r_menvcfg s)) ('b"1") = false) :
  exists tr, sail_run (with_registers fallback) (sail_timer_branch m hmt cm) s
    (update_subrange_vec_dec m 7 7 (Sail.bool_to_bit (Sail.zopz0zIzJ_u hmt cm))) s tr.
Proof.
  unfold sail_timer_branch.
  eapply bind_exists with (v := false) (s1 := s).
  { apply stce_disabled_runs. exact Hstce. }
  cbn beta iota. apply return_runs.
Qed.

Lemma csr_name_map_mip :
  Sail.csr_name_map_backwards "mip" = ST.returnM (Z_to_bv 12 0x344).
Proof. vm_compute. reflexivity. Qed.

Lemma update_mip_callback_runs fallback s ip
    (Hreadmip : exists tr, sail_run (with_registers fallback)
       (Sail.read_mip ST.IncludePlatformInterrupts) s ip s tr) :
  exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.csr_name_map_backwards "mip")
       (fun _ => ST.Defs.bind (Sail.read_mip ST.IncludePlatformInterrupts)
          (fun _ => ST.returnM tt))) s tt s tr.
Proof.
  rewrite csr_name_map_mip.
  eapply bind_exists with (v := Z_to_bv 12 0x344) (s1 := s).
  { apply return_runs. }
  cbn beta iota.
  eapply bind_exists with (v := ip) (s1 := s).
  { exact Hreadmip. }
  cbn beta iota. apply return_runs.
Qed.

Lemma update_mip_timer_runs fallback s ip
    (Hmip : ST.register_lookup r_mip s = sail_zero64)
    (Hmsip : access_vec_dec (ST.register_lookup r_msip s) 0 = ('b"0"))
    (Hsig : ST.register_lookup r_sig_msip s = ('b"0"))
    (Htimer : Sail.zopz0zIzJ_u (ST.register_lookup r_mtimecmp s)
      (ST.register_lookup r_mtime s) = true)
    (Hstce : Sail._get_MEnvcfg_STCE (ST.register_lookup r_menvcfg s) = ('b"0"))
    (Hreadmip : exists tr, sail_run (with_registers fallback)
       (Sail.read_mip ST.IncludePlatformInterrupts)
       (ST.register_set r_mip sail_timer_word s) ip
       (ST.register_set r_mip sail_timer_word s) tr) :
  exists tr, sail_run (with_registers fallback) (Sail.update_mip tt) s tt
    (ST.register_set r_mip sail_timer_word s) tr.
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
    (v := update_subrange_vec_dec sail_zero64 7 7
            (Sail.bool_to_bit (Sail.zopz0zIzJ_u
              (ST.register_lookup r_mtimecmp s) (ST.register_lookup r_mtime s)))) (s1 := s).
  { eapply timer_branch_irq_runs with (m := sail_zero64)
      (hmt := ST.register_lookup r_mtimecmp s)
      (cm := ST.register_lookup r_mtime s).
    rewrite Hstce. apply stce_eq_false. }
  cbn beta iota.
  rewrite Htimer.
  replace (Sail.bool_to_bit true) with ('b"1") by (apply bv_eq; vm_compute; reflexivity).
  change (exists tr, sail_run (with_registers fallback)
    (ST.Defs.bind (Sail.currentlyEnabled ST.Ext_H)
      (fun _ => ST.Defs.bind (Sail.supported_interrupts_mask
        (update_subrange_vec_dec sail_zero64 7 7 ('b"1")))
        (fun w => ST.Defs.bind (ST.Defs.write_reg r_mip w)
          (fun _ => ST.Defs.bind (ST.Defs.read_reg r_mip)
            (fun w16 => if neq_vec sail_zero64 w16 then
              ST.Defs.bind (Sail.csr_name_map_backwards "mip")
                (fun _ => ST.Defs.bind
                  (Sail.read_mip ST.IncludePlatformInterrupts)
                  (fun _ => ST.returnM tt))
             else ST.returnM tt)))))
    s tt (ST.register_set r_mip sail_timer_word s) tr).
  rewrite H_false.
  eapply bind_exists with (v := false) (s1 := s).
  { apply return_runs. }
  cbn beta iota.
  eapply bind_exists with (v := sail_timer_word) (s1 := s).
  { change (exists tr, sail_run (with_registers fallback)
      (Sail.supported_interrupts_mask
        (update_subrange_vec_dec sail_zero64 7 7 ('b"1")))
      s sail_timer_word s tr).
    apply supported_mask_any_runs. }
  cbn beta iota.
  eapply bind_exists with (v := tt) (s1 := ST.register_set r_mip sail_timer_word s).
  { apply write_reg_runs. }
  cbn beta iota.
  eapply bind_exists with
    (v := ST.register_lookup r_mip (ST.register_set r_mip sail_timer_word s))
    (s1 := ST.register_set r_mip sail_timer_word s).
  { apply read_reg_runs. }
  cbn beta iota.
  rewrite register_lookup_set_same.
  replace (neq_vec sail_zero64 sail_timer_word) with true
    by (rewrite sail_timer_word_eq; vm_compute; reflexivity).
  cbn beta iota.
  eapply bind_exists with (v := ip) (s1 := ST.register_set r_mip sail_timer_word s).
  { exact Hreadmip. }
  cbn beta iota.
  apply return_runs.
Qed.

Definition sail_platform_input_b (bS : bool) (meip seip ss : mword 1) : mword 64 :=
  Sail._update_Minterrupts_SSI (sail_external_expr meip seip) (sail_ss_expr bS ss).

Lemma ss_expr_runs fallback s bS ss0
    (HrunS : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_S) s bS s tr)
    (HrunSsip : exists tr, sail_run (with_registers fallback)
       (ST.Defs.read_reg r_sig_ssip) s ss0 s tr) :
  exists tr, sail_run (with_registers fallback)
    (if bS then Sail.supervisor_software_interrupt_pending tt else ST.returnM ('b"0"))
    s (sail_ss_expr bS ss0) s tr.
Proof.
  destruct bS.
  - unfold Sail.supervisor_software_interrupt_pending.
    cbn [Sail.plat_have_sig].
    unfold Sail.sig_supervisor_software_interrupt_pending.
    exact HrunSsip.
  - cbn. apply return_runs.
Qed.

Lemma platform_input_b_bit7 (bS : bool) (meip seip ss : mword 1) :
  bv_bit (sail_platform_input_b bS meip seip ss) 7 = false.
Proof.
  unfold sail_platform_input_b, sail_ss_expr, sail_external_expr.
  pose proof (bv_unsigned_in_range 1 meip) as Hm.
  pose proof (bv_unsigned_in_range 1 seip) as Hs.
  pose proof (bv_unsigned_in_range 1 ss) as Hss.
  change (0 <= bv_unsigned meip < 2) in Hm.
  change (0 <= bv_unsigned seip < 2) in Hs.
  change (0 <= bv_unsigned ss < 2) in Hss.
  destruct meip as [u Hu]; destruct seip as [w Hw]; destruct ss as [z Hz]; simpl in *;
    change (0 <= u < 2) in Hm; change (0 <= w < 2) in Hs; change (0 <= z < 2) in Hss.
  assert (Hcu : u = 0 \/ u = 1) by lia.
  assert (Hcw : w = 0 \/ w = 1) by lia.
  assert (Hcz : z = 0 \/ z = 1) by lia.
  destruct Hcu as [Hcu|Hcu]; destruct Hcw as [Hcw|Hcw]; destruct Hcz as [Hcz|Hcz];
    destruct bS; subst u; subst w; subst z; vm_compute; reflexivity.
Qed.

Lemma read_mip_timer_at_after_runs fallback s' bS meip seip ss0
    (Hmip' : ST.register_lookup r_mipt s' = sail_timer_word)
    (HrunS : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_S) s' bS s' tr)
    (HrunMeip : exists tr, sail_run (with_registers fallback)
       (ST.Defs.read_reg r_sig_meip) s' meip s' tr)
    (HrunSeip : exists tr, sail_run (with_registers fallback)
       (if bS then ST.Defs.read_reg r_sig_seip else ST.returnM ('b"0")) s' seip s' tr)
    (HrunSsip : exists tr, sail_run (with_registers fallback)
       (ST.Defs.read_reg r_sig_ssip) s' ss0 s' tr) :
  exists ip tr, sail_run (with_registers fallback)
    (Sail.read_mip ST.IncludePlatformInterrupts) s' ip s' tr /\
    bv_bit ip 7 = true.
Proof.
  destruct (external_expr_runs fallback s' bS meip seip
    HrunS HrunMeip HrunSeip) as [trE Hext].
  destruct (ss_expr_runs fallback s' bS ss0 HrunS HrunSsip) as [trSS Hss].
  set (plat := sail_supported_mask (sail_platform_input_b bS meip seip ss0)).
  assert (Hmask : exists tr, sail_run (with_registers fallback)
      (Sail.supported_interrupts_mask
        (Sail._update_Minterrupts_SSI (sail_external_expr meip seip)
          (sail_ss_expr bS ss0))) s' plat s' tr).
  { change (exists tr, sail_run (with_registers fallback)
      (Sail.supported_interrupts_mask (sail_platform_input_b bS meip seip ss0))
      s' plat s' tr).
    apply supported_mask_any_runs. }
  destruct Hmask as [trM HmaskRun].
  assert (Hmrun : exists tr, sail_run (with_registers fallback)
      (ST.Defs.read_reg r_mipt) s' (ST.register_lookup r_mipt s') s' tr)
    by apply read_reg_runs.
  destruct (read_mip_timer_bit_runs fallback s' bS
    (sail_external_expr meip seip) (sail_ss_expr bS ss0) plat
    (ST.register_lookup r_mipt s')
    HrunS (ex_intro _ trE Hext) (ex_intro _ trSS Hss)
    (ex_intro _ trM HmaskRun) Hmrun
    (external_expr_bit7 meip seip) (ss_expr_bit7 bS ss0)
    ltac:(unfold plat;
        rewrite (sail_supported_mask_bit7 (sail_platform_input_b bS meip seip ss0));
        apply platform_input_b_bit7))
    as [ip [tr [Hrun Hbit]]].
  exists ip, tr. split; [exact Hrun|].
  rewrite Hbit, Hmip', sail_timer_word_bit7. reflexivity.
Qed.

Theorem update_mip_timer_read_mip_runs fallback s bS meip seip ss0
    (Hmip : ST.register_lookup r_mip s = sail_zero64)
    (Hmsip : access_vec_dec (ST.register_lookup r_msip s) 0 = ('b"0"))
    (Hsig : ST.register_lookup r_sig_msip s = ('b"0"))
    (Htimer : Sail.zopz0zIzJ_u (ST.register_lookup r_mtimecmp s)
      (ST.register_lookup r_mtime s) = true)
    (Hstce : Sail._get_MEnvcfg_STCE (ST.register_lookup r_menvcfg s) = ('b"0"))
    (HrunS : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_S)
       (ST.register_set r_mip sail_timer_word s) bS
       (ST.register_set r_mip sail_timer_word s) tr)
    (HrunMeip : exists tr, sail_run (with_registers fallback)
       (ST.Defs.read_reg r_sig_meip)
       (ST.register_set r_mip sail_timer_word s) meip
       (ST.register_set r_mip sail_timer_word s) tr)
    (HrunSeip : exists tr, sail_run (with_registers fallback)
       (if bS then ST.Defs.read_reg r_sig_seip else ST.returnM ('b"0"))
       (ST.register_set r_mip sail_timer_word s) seip
       (ST.register_set r_mip sail_timer_word s) tr)
    (HrunSsip : exists tr, sail_run (with_registers fallback)
       (ST.Defs.read_reg r_sig_ssip)
       (ST.register_set r_mip sail_timer_word s) ss0
       (ST.register_set r_mip sail_timer_word s) tr) :
  exists ip tr1 tr2,
    sail_run (with_registers fallback) (Sail.update_mip tt) s tt
      (ST.register_set r_mip sail_timer_word s) tr1 /\
    sail_run (with_registers fallback) (Sail.read_mip ST.IncludePlatformInterrupts)
      (ST.register_set r_mip sail_timer_word s) ip
      (ST.register_set r_mip sail_timer_word s) tr2 /\
    bv_bit ip 7 = true.
Proof.
  destruct (read_mip_timer_at_after_runs fallback
    (ST.register_set r_mip sail_timer_word s) bS meip seip ss0
    (ltac:(rewrite register_lookup_set_same; reflexivity))
    HrunS HrunMeip HrunSeip HrunSsip) as [ip [tr2 [Hread Hbit]]].
  destruct (update_mip_timer_runs fallback s ip Hmip Hmsip Hsig Htimer Hstce)
    as [tr1 Hupd].
  { exists tr2. exact Hread. }
  exists ip, tr1, tr2. split; [exact Hupd|]. split; [exact Hread|exact Hbit].
Qed.

Theorem timer_pending_selects_mti cs irqs mtime
    (HMIE : bv_bit (csr_mstatus cs) mstatus_MIE_bit = true)
    (Hmtip : irq_mtip irqs = true)
    (Hmie7 : bv_bit (csr_mie cs) 7 = true)
    (Hmeip : irq_meip irqs = false)
    (Hmsip : irq_msip irqs = false)
    (Hd11 : bv_bit (csr_mideleg cs) 11 = false)
    (Hd3 : bv_bit (csr_mideleg cs) 3 = false)
    (Hd7 : bv_bit (csr_mideleg cs) 7 = false) :
  select_pending_interrupt cs PrivM irqs mtime = Some IrqMTimer.
Proof.
  apply select_pending_interrupt_mti.
  - exact HMIE.
  - rewrite pending_bit11, Hmeip. reflexivity.
  - rewrite pending_bit3, Hmsip. reflexivity.
  - rewrite pending_bit7, Hmtip, Hmie7. reflexivity.
  - exact Hd11.
  - exact Hd3.
  - exact Hd7.
Qed.

Theorem update_mip_timer_matches_vm_selection
    cs irqs mtime fallback s bS meip seip ss0
    (Hmip : ST.register_lookup r_mip s = sail_zero64)
    (Hmsip_sail : access_vec_dec (ST.register_lookup r_msip s) 0 = ('b"0"))
    (Hsig : ST.register_lookup r_sig_msip s = ('b"0"))
    (Htimer : Sail.zopz0zIzJ_u (ST.register_lookup r_mtimecmp s)
      (ST.register_lookup r_mtime s) = true)
    (Hstce : Sail._get_MEnvcfg_STCE (ST.register_lookup r_menvcfg s) = ('b"0"))
    (HrunS : exists tr, sail_run (with_registers fallback)
       (Sail.currentlyEnabled ST.Ext_S)
       (ST.register_set r_mip sail_timer_word s) bS
       (ST.register_set r_mip sail_timer_word s) tr)
    (HrunMeip : exists tr, sail_run (with_registers fallback)
       (ST.Defs.read_reg r_sig_meip)
       (ST.register_set r_mip sail_timer_word s) meip
       (ST.register_set r_mip sail_timer_word s) tr)
    (HrunSeip : exists tr, sail_run (with_registers fallback)
       (if bS then ST.Defs.read_reg r_sig_seip else ST.returnM ('b"0"))
       (ST.register_set r_mip sail_timer_word s) seip
       (ST.register_set r_mip sail_timer_word s) tr)
    (HrunSsip : exists tr, sail_run (with_registers fallback)
       (ST.Defs.read_reg r_sig_ssip)
       (ST.register_set r_mip sail_timer_word s) ss0
       (ST.register_set r_mip sail_timer_word s) tr)
    (HMIE : bv_bit (csr_mstatus cs) mstatus_MIE_bit = true)
    (Hmtip_rel : irq_mtip irqs =
      Sail.zopz0zIzJ_u (ST.register_lookup r_mtimecmp s)
        (ST.register_lookup r_mtime s))
    (Hmie7 : bv_bit (csr_mie cs) 7 = true)
    (Hmeip : irq_meip irqs = false)
    (Hmsip : irq_msip irqs = false)
    (Hd11 : bv_bit (csr_mideleg cs) 11 = false)
    (Hd3 : bv_bit (csr_mideleg cs) 3 = false)
    (Hd7 : bv_bit (csr_mideleg cs) 7 = false) :
  (exists ip tr1 tr2,
     sail_run (with_registers fallback) (Sail.update_mip tt) s tt
       (ST.register_set r_mip sail_timer_word s) tr1 /\
     sail_run (with_registers fallback) (Sail.read_mip ST.IncludePlatformInterrupts)
       (ST.register_set r_mip sail_timer_word s) ip
       (ST.register_set r_mip sail_timer_word s) tr2 /\
     bv_bit ip 7 = true) /\
  bv_bit (pending_interrupts cs irqs mtime) 7 = true /\
  select_pending_interrupt cs PrivM irqs mtime = Some IrqMTimer.
Proof.
  split.
  - apply update_mip_timer_read_mip_runs with
      (bS := bS) (meip := meip) (seip := seip) (ss0 := ss0);
      assumption.
  - split.
    + rewrite pending_bit7, Hmtip_rel, Htimer, Hmie7. reflexivity.
    + apply timer_pending_selects_mti with (mtime := mtime).
      * exact HMIE.
      * rewrite Hmtip_rel, Htimer. reflexivity.
      * exact Hmie7.
      * exact Hmeip.
      * exact Hmsip.
      * exact Hd11.
      * exact Hd3.
      * exact Hd7.
Qed.
