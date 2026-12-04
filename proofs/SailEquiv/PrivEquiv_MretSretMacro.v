(** * Full Bare quiescent macro equivalence for [MRET] and [SRET]

    This file composes the instruction-body equivalences of
    [PrivEquiv_MretSret.v] with the generic active/try_step/tick macro
    pipeline.  The main results are:

    - [mret_bare_quiescent_macro] and [sret_bare_quiescent_macro]:
      full fetch-to-tick macro theorems for the canonical 32-bit encodings
      [0x30200073] and [0x10200073];
    - [R_hart_bump_account_dispatch]: the postlude/counter/tick frame that
      turns the pre-retirement [R_hart] established by the body equivalence
      into the full post-retirement relation at the Sail macro endpoint.

    Every RocqVM step is the actual [Step_MRET]/[Step_SRET] rule, not an
    alternative model. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode IntArith.
From RocqVM.ISA Require Import PMP Sv39.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailRunDeterminism SailPostlude SailIrqUpdate SailMacro
  TryStepSuccess BareFetch FetchWordAgreement ClockBridge PCBridge XRegBridge
  HartStateEquiv MachineRegisterEquiv PrivEquiv_MretSret UpperBranchComposition
  StepEquiv_RHartPres CsrEquiv_PlainRw ActiveOpImm RamReadAdapter Bitfield
  SeqMacro StoreBuffer.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Import ListNotations.
Open Scope Z_scope.

Ltac solve_reg_neq :=
  let E := fresh "E" in
  intro E;
  first [ discriminate E
        | (apply (f_equal ST.num_of_register_bitvector_64) in E;
           cbn [ST.num_of_register_bitvector_64] in E;
           discriminate E) ].

(* ------------------------------------------------------------------ *)
(* Canonical encodings and decoder agreement                           *)
(* ------------------------------------------------------------------ *)

Lemma vm_decode_mret :
  decode32 (Z_to_bv 32 0x30200073) = Some I_MRet.
Proof. vm_compute. reflexivity. Qed.

Lemma vm_decode_sret :
  decode32 (Z_to_bv 32 0x10200073) = Some I_SRet.
Proof. vm_compute. reflexivity. Qed.

Lemma low2_mret :
  bv_extract 0 2 (Z_to_bv 32 0x30200073) = Z_to_bv 2 3.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma low2_sret :
  bv_extract 0 2 (Z_to_bv 32 0x10200073) = Z_to_bv 2 3.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma sail_decode_mret :
  Sail.ext_decode (Z_to_bv 32 0x30200073) = ST.returnM (ST.MRET tt).
Proof. vm_compute. reflexivity. Qed.

Lemma sail_decode_sret :
  Sail.ext_decode (Z_to_bv 32 0x10200073) = ST.returnM (ST.SRET tt).
Proof. vm_compute. reflexivity. Qed.

Lemma xret_aligned4_bit0 (pc : word64) :
  Z.rem (bv_unsigned pc) 4 = 0 ->
  bv_bit pc 0 = false.
Proof.
  intro Hrem.
  assert (Hmod : bv_unsigned pc mod 4 = 0).
  { rewrite Z.rem_mod_nonneg in Hrem by (pose proof (bv_unsigned_in_range 64 pc); lia).
    exact Hrem. }
  unfold bv_bit. cbn [Z.of_N].
  rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 2 0) by lia.
  change (2 ^ 2) with 4. rewrite Hmod. reflexivity.
Qed.

Lemma xret_not_compressed_low2 ram pc :
  is_compressed (ram_half ram pc) = false ->
  bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3.
Proof.
  intro Hnc. unfold is_compressed in Hnc.
  rewrite Bool.negb_false_iff, bool_decide_eq_true in Hnc.
  unfold ram_word32. rewrite (extract_concat_low 16 16) by lia.
  apply bv_eq. exact Hnc.
Qed.

Local Lemma xret_bare_fetch_profile_setup s pc r :
  sail_bare_fetch_profile s pc r ->
  sail_bare_fetch_profile (sample_retirement_state (quiescent_irq_state s)) pc r.
Proof.
  intros [Hpriv Hclint Hsig Hhtif Hmatch Hexec Hpmp].
  constructor;
    unfold quiescent_irq_state;
    rewrite ?sample_retirement_lookup_other, ?SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity;
    assumption.
Qed.

Local Lemma strict_run_under_registers base size A (m : ST.M A) st v st' tr :
  sail_run (registers_and_ram_reads base size) m st v st' tr ->
  sail_run (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
    m st v st' tr.
Proof.
  apply (sail_run_embed _ _ (fun x => x)).
  intros U oc [s ram] a p H. destruct oc; exact H.
Qed.

(* ------------------------------------------------------------------ *)
(* Small R_hart frame lemmas for the quiescent/sample/nextPC setup.    *)
(* ------------------------------------------------------------------ *)

Local Lemma quiescent_irq_xread s r :
  sail_xread (quiescent_irq_state s) r = sail_xread s r.
Proof.
  unfold sail_xread. destruct (sail_xreg r) as [x|] eqn:Hx; [|reflexivity].
  apply sail_xreg_ordinal_range in Hx.
  unfold quiescent_irq_state.
  rewrite SailIrqUpdate.update_mip_state_lookup_other; [reflexivity |].
  cbn [SailIrqUpdate.r_mip ST.register_beq]. apply Z.eqb_neq.
  lazymatch goal with
  | |- ?ord <> ?dst =>
    let n := eval vm_compute in dst in change (ord <> n); lia
  end.
Qed.

Lemma R_hart_put_sail_nextpc h s v :
  R_hart h s -> R_hart h (put_sail_nextpc s v).
Proof.
  intro Hh. destruct Hh as [Hpc Hx Hpriv Hmc Hsc Hme Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  constructor.
  - unfold R_pc in *. rewrite sail_pc_put_nextpc. exact Hpc.
  - intro r. rewrite nextpc_write_preserves_xread. apply Hx.
  - unfold R_privilege in *. unfold put_sail_nextpc.
    rewrite register_lookup_set_other by reflexivity. exact Hpriv.
  - destruct Hmc as [Hmisa Hms Hmie Hmideleg Hmedeleg Hmtvec Hmepc Hmcause Hmtval].
    constructor;
      unfold put_sail_nextpc;
      rewrite register_lookup_set_other by
        (cbn [ST.register_beq ST.num_of_register_bitvector_64]; reflexivity);
      assumption.
  - destruct Hsc as [Hstvec Hsscratch Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg Hstimecmp].
    constructor;
      unfold put_sail_nextpc;
      try (rewrite register_lookup_set_other by reflexivity);
      try (rewrite register_lookup_set_other by
        (cbn [ST.register_beq ST.num_of_register_bitvector_64]; reflexivity));
      assumption.
  - destruct Hme as [Hmscratch Hmcounteren Hmcountinhibit Hmenvcfg].
    constructor;
      unfold put_sail_nextpc;
      try (rewrite register_lookup_set_other by reflexivity);
      try (rewrite register_lookup_set_other by
        (cbn [ST.register_beq ST.num_of_register_bitvector_64]; reflexivity));
      assumption.
  - destruct Hcnt as [Hcy Hir]. constructor.
    + unfold put_sail_nextpc. rewrite register_lookup_set_other by
        (cbn [ST.register_beq ST.num_of_register_bitvector_64]; reflexivity). exact Hcy.
    + unfold put_sail_nextpc. rewrite register_lookup_set_other by
        (cbn [ST.register_beq ST.num_of_register_bitvector_64]; reflexivity). exact Hir.
  - unfold R_counter_inhibit in *. unfold put_sail_nextpc.
    rewrite register_lookup_set_other by reflexivity. exact Hci.
  - intro r. unfold R_fregs in *. unfold sail_fread in *.
    unfold put_sail_nextpc.
    rewrite register_lookup_set_other.
    2: { apply register_bitvector_64_beq_false.
         pose proof (sail_freg_num_range r).
         change (ST.num_of_register_bitvector_64 ST.nextPC) with 19. lia. }
    apply Hfr.
  - unfold R_fcsr in *. unfold put_sail_nextpc.
    rewrite register_lookup_set_other by reflexivity. exact Hfcsr.
  - destruct Hpmp as [Hcfg Haddr].
    unfold sail_pmpcfg_at in Hcfg. unfold sail_pmpaddr_at in Haddr.
    constructor; intro i.
    + unfold sail_pmpcfg_at, put_sail_nextpc.
      rewrite register_lookup_set_other by reflexivity. exact (Hcfg i).
    + unfold sail_pmpaddr_at, put_sail_nextpc.
      rewrite register_lookup_set_other by reflexivity. exact (Haddr i).
  - unfold R_wait in *. unfold sail_hart_state, put_sail_nextpc.
    destruct Hwait as [Hwt Hwf]. split.
    + rewrite register_lookup_set_other by reflexivity. exact Hwt.
    + rewrite register_lookup_set_other by reflexivity. exact Hwf.
  - destruct Hb as [Hsb Htrig Hev Help]. constructor.
    + exact Hsb.
    + unfold put_sail_nextpc.
      rewrite register_lookup_set_other by reflexivity. exact Htrig.
    + unfold put_sail_nextpc.
      rewrite register_lookup_set_other by reflexivity. exact Hev.
    + unfold put_sail_nextpc.
      rewrite register_lookup_set_other by reflexivity. exact Help.
Qed.

Lemma R_hart_quiescent_irq h s :
  R_hart h s -> R_hart h (quiescent_irq_state s).
Proof.
  intro Hh. destruct Hh as [Hpc Hx Hpriv Hmc Hsc Hme Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  constructor.
  - unfold R_pc in *. unfold quiescent_irq_state, sail_pc.
    rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. exact Hpc.
  - intro r. rewrite quiescent_irq_xread. apply Hx.
  - unfold R_privilege in *. unfold quiescent_irq_state.
    rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. exact Hpriv.
  - destruct Hmc as [Hmisa Hms Hmie Hmideleg Hmedeleg Hmtvec Hmepc Hmcause Hmtval].
    constructor;
      unfold quiescent_irq_state;
      rewrite SailIrqUpdate.update_mip_state_lookup_other by
        (cbn [SailIrqUpdate.r_mip ST.register_beq ST.num_of_register_bitvector_64]; reflexivity);
      assumption.
  - destruct Hsc as [Hstvec Hsscratch Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg Hstimecmp].
    constructor;
      unfold quiescent_irq_state;
      try (rewrite SailIrqUpdate.update_mip_state_lookup_other by
        (cbn [SailIrqUpdate.r_mip ST.register_beq ST.num_of_register_bitvector_64]; reflexivity));
      assumption.
  - destruct Hme as [Hmscratch Hmcounteren Hmcountinhibit Hmenvcfg].
    constructor;
      unfold quiescent_irq_state;
      try (rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity);
      try (rewrite SailIrqUpdate.update_mip_state_lookup_other by
        (cbn [SailIrqUpdate.r_mip ST.register_beq ST.num_of_register_bitvector_64]; reflexivity));
      assumption.
  - destruct Hcnt as [Hcy Hir]. constructor.
    + unfold quiescent_irq_state. rewrite SailIrqUpdate.update_mip_state_lookup_other by
        (cbn [SailIrqUpdate.r_mip ST.register_beq ST.num_of_register_bitvector_64]; reflexivity). exact Hcy.
    + unfold quiescent_irq_state. rewrite SailIrqUpdate.update_mip_state_lookup_other by
        (cbn [SailIrqUpdate.r_mip ST.register_beq ST.num_of_register_bitvector_64]; reflexivity). exact Hir.
  - unfold R_counter_inhibit in *. unfold quiescent_irq_state.
    rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. exact Hci.
  - intro r. unfold R_fregs in *. unfold sail_fread in *. unfold quiescent_irq_state.
    rewrite SailIrqUpdate.update_mip_state_lookup_other.
    2: { apply register_bitvector_64_beq_false.
         pose proof (sail_freg_num_range r).
         change (ST.num_of_register_bitvector_64 ST.mip) with 87. lia. }
    apply Hfr.
  - unfold R_fcsr in *. unfold quiescent_irq_state.
    rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. exact Hfcsr.
  - destruct Hpmp as [Hcfg Haddr].
    unfold sail_pmpcfg_at in Hcfg. unfold sail_pmpaddr_at in Haddr.
    constructor; intro i.
    + unfold sail_pmpcfg_at, quiescent_irq_state.
      rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. exact (Hcfg i).
    + unfold sail_pmpaddr_at, quiescent_irq_state.
      rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. exact (Haddr i).
  - unfold R_wait in *. unfold sail_hart_state, quiescent_irq_state.
    destruct Hwait as [Hwt Hwf]. split.
    + rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. exact Hwt.
    + rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. exact Hwf.
  - destruct Hb as [Hsb Htrig Hev Help]. constructor.
    + exact Hsb.
    + unfold quiescent_irq_state. rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. exact Htrig.
    + unfold quiescent_irq_state. rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. exact Hev.
    + unfold quiescent_irq_state. rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. exact Help.
Qed.

Lemma R_hart_sample_retirement h s :
  R_hart h s -> R_hart h (sample_retirement_state s).
Proof.
  intro Hh. destruct Hh as [Hpc Hx Hpriv Hmc Hsc Hme Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  constructor.
  - unfold R_pc in *. unfold sail_pc.
    rewrite sample_retirement_lookup_other by reflexivity. exact Hpc.
  - intro r. rewrite sample_retirement_preserves_xread. apply Hx.
  - unfold R_privilege in *.
    rewrite sample_retirement_lookup_other by reflexivity. exact Hpriv.
  - destruct Hmc as [Hmisa Hms Hmie Hmideleg Hmedeleg Hmtvec Hmepc Hmcause Hmtval].
    constructor;
      try (rewrite sample_retirement_lookup_other by reflexivity);
      assumption.
  - destruct Hsc as [Hstvec Hsscratch Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg Hstimecmp].
    constructor;
      try (rewrite sample_retirement_lookup_other by reflexivity);
      assumption.
  - destruct Hme as [Hmscratch Hmcounteren Hmcountinhibit Hmenvcfg].
    constructor;
      try (rewrite sample_retirement_lookup_other by reflexivity);
      assumption.
  - destruct Hcnt as [Hcy Hir]. constructor.
    + rewrite sample_retirement_lookup_other by reflexivity. exact Hcy.
    + rewrite sample_retirement_lookup_other by reflexivity. exact Hir.
  - unfold R_counter_inhibit in *.
    rewrite sample_retirement_lookup_other by reflexivity. exact Hci.
  - intro r. unfold R_fregs in *. unfold sail_fread in *.
    rewrite sample_retirement_lookup_other by reflexivity. apply Hfr.
  - unfold R_fcsr in *.
    rewrite sample_retirement_lookup_other by reflexivity. exact Hfcsr.
  - destruct Hpmp as [Hcfg Haddr].
    unfold sail_pmpcfg_at in Hcfg. unfold sail_pmpaddr_at in Haddr.
    constructor; intro i.
    + unfold sail_pmpcfg_at.
      rewrite sample_retirement_lookup_other by reflexivity. exact (Hcfg i).
    + unfold sail_pmpaddr_at.
      rewrite sample_retirement_lookup_other by reflexivity. exact (Haddr i).
  - unfold R_wait in *. unfold sail_hart_state.
    destruct Hwait as [Hwt Hwf]. split.
    + rewrite sample_retirement_lookup_other by reflexivity. exact Hwt.
    + rewrite sample_retirement_lookup_other by reflexivity. exact Hwf.
  - destruct Hb as [Hsb Htrig Hev Help]. constructor.
    + exact Hsb.
    + rewrite sample_retirement_lookup_other by reflexivity. exact Htrig.
    + rewrite sample_retirement_lookup_other by reflexivity. exact Hev.
    + rewrite sample_retirement_lookup_other by reflexivity. exact Help.
Qed.

Definition xret_setup_state (s : ST.regstate) (v : word64) : ST.regstate :=
  put_sail_nextpc (sample_retirement_state (quiescent_irq_state s)) v.

Lemma R_hart_xret_setup h s v :
  R_hart h s -> R_hart h (xret_setup_state s v).
Proof.
  intro Hh. unfold xret_setup_state.
  apply R_hart_put_sail_nextpc.
  apply R_hart_sample_retirement.
  now apply R_hart_quiescent_irq.
Qed.

Lemma xret_setup_lookup_other r s v :
  ST.register_beq r sail_nextpc_reg = false ->
  ST.register_beq r sail_minstret_increment_reg = false ->
  ST.register_beq r SailIrqUpdate.r_mip = false ->
  ST.register_lookup r (xret_setup_state s v) = ST.register_lookup r s.
Proof.
  intros Hn Hl Hm. unfold xret_setup_state, put_sail_nextpc.
  rewrite register_lookup_set_other by exact Hn.
  rewrite sample_retirement_lookup_other by exact Hl.
  now rewrite SailIrqUpdate.update_mip_state_lookup_other by exact Hm.
Qed.

(* ------------------------------------------------------------------ *)
(* The postlude/counter/tick R_hart assembly.                          *)
(* ------------------------------------------------------------------ *)

Lemma account_dispatch_state_event_index retired s :
  ST.register_lookup SailPostlude.sail_written_event_index_reg
    (account_dispatch_state retired s) = None.
Proof.
  unfold account_dispatch_state.
  rewrite tick_clock_lookup_other by reflexivity.
  apply sail_postlude_dispatch_state_event_index.
Qed.

Ltac solve_ad_lookup :=
  first
  [ match goal with
    | |- ST.register_lookup ?r (account_dispatch_state ?ret ?st) = ?rhs =>
        let H := fresh "Had" in
        assert (H : ST.register_lookup r (account_dispatch_state ret st) =
                    ST.register_lookup r st)
          by (apply (@account_dispatch_state_lookup_other r ret st);
              repeat first [reflexivity | (vm_compute; reflexivity)]);
        rewrite H; try reflexivity
    end
  | match goal with
    | |- ?lhs = ST.register_lookup ?r (account_dispatch_state ?ret ?st) =>
        let H := fresh "Had" in
        assert (H : ST.register_lookup r (account_dispatch_state ret st) =
                    ST.register_lookup r st)
          by (apply (@account_dispatch_state_lookup_other r ret st);
              repeat first [reflexivity | (vm_compute; reflexivity)]);
        rewrite H; try reflexivity
    end ].

Lemma R_hart_bump_account_dispatch h s h' retired inc_cy inc_ir
    (Hh : R_hart h s)
    (Hhcsr : hart_csr h' = bump_counters_with inc_cy inc_ir (hart_csr h))
    (Hhpriv : hart_priv h' = hart_priv h)
    (Hhpc : hart_pc h' = hart_pc h)
    (Hhx : hart_xregs h' = hart_xregs h)
    (Hhf : hart_fregs h' = hart_fregs h)
    (Hhwait : hart_wait h' = hart_wait h)
    (Hhsbuf : hart_sbuf h' = hart_sbuf h)
    (Hpc : R_pc h' (account_dispatch_state retired s))
    (Hx : R_xregs h' (account_dispatch_state retired s))
    (Hc : R_counters (hart_csr h') (account_dispatch_state retired s)) :
  R_hart h' (account_dispatch_state retired s).
Proof.
  destruct Hh as [Hpc0 Hx0 Hpriv Hmc Hsc Hme Hcnt Hci Hfr Hfcsr Hpmp Hwait Hb].
  constructor.
  - exact Hpc.
  - exact Hx.
  - unfold R_privilege in *. rewrite Hhpriv, <- Hpriv.
    solve_ad_lookup.
  - destruct Hmc as [Hmisa Hms Hmie Hmideleg Hmedeleg Hmtvec Hmepc Hmcause Hmtval].
    constructor.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hmisa. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hms. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hmie. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hmideleg. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hmedeleg. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hmtvec. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hmepc. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hmcause. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hmtval. solve_ad_lookup.
  - destruct Hsc as [Hstvec Hsscratch Hsepc Hscause Hstval Hsatp Hscounteren Hsenvcfg Hstimecmp].
    constructor.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hstvec. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hsscratch. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hsepc. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hscause. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hstval. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hsatp. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hscounteren. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hsenvcfg. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hstimecmp. solve_ad_lookup.
  - destruct Hme as [Hmscratch Hmcounteren Hmcountinhibit Hmenvcfg].
    constructor.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hmscratch. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hmcounteren. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hmcountinhibit. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn. rewrite <- Hmenvcfg. solve_ad_lookup.
  - exact Hc.
  - unfold R_counter_inhibit in *. rewrite Hhcsr.
    unfold bump_counters_with, set_counters; cbn.
    first [rewrite Hci | rewrite <- Hci].
    solve_ad_lookup.
  - intro r. unfold R_fregs in *. unfold sail_fread in *.
    rewrite Hhf, (Hfr r). symmetry.
    apply (@account_dispatch_state_lookup_other
      (ST.R_bitvector_64 (sail_freg r)) retired s).
    + apply register_bitvector_64_beq_false. pose proof (sail_freg_num_range r).
      change (ST.num_of_register_bitvector_64 ST.mtime) with 91. lia.
    + apply register_bitvector_64_beq_false. pose proof (sail_freg_num_range r).
      change (ST.num_of_register_bitvector_64 ST.mcycle) with 57. lia.
    + reflexivity.
    + apply register_bitvector_64_beq_false. pose proof (sail_freg_num_range r).
      change (ST.num_of_register_bitvector_64 ST.minstret) with 58. lia.
  - unfold R_fcsr in *. rewrite Hhcsr.
    unfold bump_counters_with, set_counters; cbn.
    rewrite <- Hfcsr. solve_ad_lookup.
  - destruct Hpmp as [Hcfg Haddr].
    constructor; intro i.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn.
      transitivity (sail_pmpcfg_at s i).
      * exact (Hcfg i).
      * unfold sail_pmpcfg_at. f_equal. solve_ad_lookup.
    + rewrite Hhcsr. unfold bump_counters_with, set_counters; cbn.
      transitivity (sail_pmpaddr_at s i).
      * exact (Haddr i).
      * unfold sail_pmpaddr_at. f_equal. solve_ad_lookup.
  - unfold R_wait in *. unfold sail_hart_state.
    assert (Hst : ST.register_lookup SailPostlude.sail_hart_state_reg
        (account_dispatch_state retired s) =
      ST.register_lookup SailPostlude.sail_hart_state_reg s).
    { apply (@account_dispatch_state_lookup_other
        SailPostlude.sail_hart_state_reg retired s);
        repeat first [reflexivity | (vm_compute; reflexivity)]. }
    rewrite Hhwait, Hst. exact Hwait.
  - destruct Hb as [Hsb Htrig Hev Help]. constructor.
    + rewrite Hhsbuf. exact Hsb.
    + rewrite <- Htrig. solve_ad_lookup.
    + apply account_dispatch_state_event_index.
    + rewrite <- Help. solve_ad_lookup.
Qed.

(* ------------------------------------------------------------------ *)
(* Concrete RocqVM retirement states for the two xret instructions.    *)
(* ------------------------------------------------------------------ *)

Definition mret_post_state (h : HartState) (tlb : TlbState) (ic : ICacheState) : HartState :=
  let '(priv', pc', cs') := exec_mret (hart_csr h) in
  mkHartState priv' pc' (hart_xregs h) (hart_fregs h) (bump_counters true cs')
    (hart_reservation h) false (hart_sbuf h) tlb ic.

Definition sret_post_state (h : HartState) (tlb : TlbState) (ic : ICacheState) : HartState :=
  let '(priv', pc', cs') := exec_sret (hart_csr h) in
  mkHartState priv' pc' (hart_xregs h) (hart_fregs h) (bump_counters true cs')
    (hart_reservation h) false (hart_sbuf h) tlb ic.

Lemma hart_mret_step `{FloatOps} cfg irqs mtime h txns len raw tlb ic :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some I_MRet) tlb ic) ->
  hart_priv h = PrivM ->
  hart_step cfg irqs mtime h (HBus txns) (mret_post_state h tlb ic).
Proof.
  intros Hw Hi Hf Hp. unfold mret_post_state.
  eapply Step_MRET; eauto.
Qed.

Lemma hart_sret_step `{FloatOps} cfg irqs mtime h txns len raw tlb ic :
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns (FetchOk len raw (Some I_SRet) tlb ic) ->
  (hart_priv h = PrivM \/
   (hart_priv h = PrivS /\
    bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit = false)) ->
  hart_step cfg irqs mtime h (HBus txns) (sret_post_state h tlb ic).
Proof.
  intros Hw Hi Hf Hp. unfold sret_post_state.
  eapply Step_SRET; eauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Generic xret macro finisher                                         *)
(* ------------------------------------------------------------------ *)

Lemma xret_finish_macro s s_irq
    base size ram step_no exit_wait (info : ST.instr_info)
    s_body h_body h' inc_cy inc_ir t_update ta :
  sail_run (with_registers_and_bus
      (with_plain_ram_reads base size reject_effects))
    (Sail.update_mip tt) (s, ram) tt (s_irq, ram) t_update ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  R_hart h_body (put_sail_pc s_body (sail_nextpc s_body)) ->
  hart_wait h_body = false ->
  hart_priv h' = hart_priv h_body ->
  hart_pc h' = hart_pc h_body ->
  hart_xregs h' = hart_xregs h_body ->
  hart_fregs h' = hart_fregs h_body ->
  hart_wait h' = hart_wait h_body ->
  hart_sbuf h' = hart_sbuf h_body ->
  sail_run (with_registers_and_bus
      (with_plain_ram_reads base size reject_effects))
    (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, ram)
    (ST.Step_Execute (ST.Retire_Success tt, info))
    (s_body, ram) ta ->
  sail_nextpc s_body = hart_pc h' ->
  clock_gate s_body (ST.register_lookup sail_priv_reg s_body) = inc_cy ->
  (true && ST.register_lookup sail_minstret_increment_reg s_body)%bool = inc_ir ->
  hart_csr h' = bump_counters_with inc_cy inc_ir (hart_csr h_body) ->
  exists s' tr,
    sail_macro_step (with_registers_and_bus
      (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    R_hart h' s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s_body) 1.
Proof.
  intros Hupdate Hactive_irq HbodyR Hwait_body Hhpriv Hhpc Hhx Hhf Hhwait Hhsbuf
    Hbody Hnext Hcy Hir Hcsr.
  set (committed := put_sail_pc s_body (sail_nextpc s_body)) in *.
  assert (Hactive_committed :
    ST.register_lookup SailPostlude.sail_hart_state_reg committed = ST.HART_ACTIVE tt).
  { destruct (R_hart_wait h_body committed HbodyR) as [_ Hact].
    apply (proj1 Hact). exact Hwait_body. }
  assert (Hactive_body :
    ST.register_lookup SailPostlude.sail_hart_state_reg s_body = ST.HART_ACTIVE tt).
  { unfold sail_hart_state in *. unfold committed in *.
    rewrite <- Hactive_committed. unfold put_sail_pc.
    symmetry. apply register_lookup_set_other. reflexivity. }
  assert (Hno_body :
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_body = None).
  { destruct (R_hart_boundary_rel h_body committed HbodyR) as [_ Htrig _ _].
    unfold committed in *. unfold put_sail_pc in *.
    rewrite <- Htrig. symmetry. apply register_lookup_set_other. reflexivity. }
  assert (Hx_body : R_xregs h' s_body).
  { intro r. unfold R_xregs in *. unfold read_xreg in *.
    rewrite Hhx. pose proof (R_hart_xregs h_body committed HbodyR r) as Hr.
    unfold read_xreg in Hr.
    rewrite Hr. unfold committed. rewrite pc_write_preserves_xread. reflexivity. }
  assert (Hc_body : R_counters (hart_csr h_body) s_body).
  { pose proof (R_hart_counters h_body committed HbodyR) as Hc.
    unfold R_counters in *.
    destruct Hc as [Hcy0 Hir0]. split.
    - transitivity (ST.register_lookup sail_mcycle_reg committed);
        [exact Hcy0 |].
      unfold committed, put_sail_pc.
      apply (@register_lookup_set_other sail_pc_reg sail_mcycle_reg
        (sail_nextpc s_body) s_body). vm_compute. reflexivity.
    - transitivity (ST.register_lookup sail_minstret_reg committed);
        [exact Hir0 |].
      unfold committed, put_sail_pc.
      apply (@register_lookup_set_other sail_pc_reg sail_minstret_reg
        (sail_nextpc s_body) s_body). vm_compute. reflexivity. }
  destruct (sail_macro_success_from_active
    (with_plain_ram_reads base size reject_effects) step_no exit_wait
    s ram s_irq ram s_body ram info t_update ta
    Hupdate Hactive_irq Hbody Hactive_body Hno_body) as [tr Hmacro].
  set (s_pc := put_sail_pc s_body (sail_nextpc s_body)).
  set (sfinal := tick_clock_state (successful_try_step_state s_body)).
  assert (Hc_pc : R_counters (hart_csr h_body) s_pc).
  { unfold R_counters in *. destruct Hc_body as [Hcy0 Hir0]. split.
    - transitivity (ST.register_lookup sail_mcycle_reg s_body); [exact Hcy0 |].
      unfold s_pc, put_sail_pc. symmetry.
      apply (@register_lookup_set_other sail_pc_reg sail_mcycle_reg
        (sail_nextpc s_body) s_body). vm_compute. reflexivity.
    - transitivity (ST.register_lookup sail_minstret_reg s_body); [exact Hir0 |].
      unfold s_pc, put_sail_pc. symmetry.
      apply (@register_lookup_set_other sail_pc_reg sail_minstret_reg
        (sail_nextpc s_body) s_body). vm_compute. reflexivity. }
  assert (Hcy_pc : clock_gate s_pc (ST.register_lookup sail_priv_reg s_pc) = inc_cy).
  { assert (Hcg : clock_gate s_pc (ST.register_lookup sail_priv_reg s_pc) =
        clock_gate s_body (ST.register_lookup sail_priv_reg s_body)).
    { unfold clock_gate, s_pc, put_sail_pc.
      rewrite (@register_lookup_set_other sail_pc_reg sail_mcountinhibit_reg
        (sail_nextpc s_body) s_body) by reflexivity.
      rewrite (@register_lookup_set_other sail_pc_reg
        (ST.R_bitvector_64 ST.mcyclecfg) (sail_nextpc s_body) s_body)
        by (vm_compute; reflexivity).
      rewrite (@register_lookup_set_other sail_pc_reg sail_priv_reg
        (sail_nextpc s_body) s_body) by reflexivity.
      reflexivity. }
    rewrite Hcg. exact Hcy. }
  assert (Hir_pc :
    (true && ST.register_lookup sail_minstret_increment_reg s_pc)%bool = inc_ir).
  { unfold s_pc, put_sail_pc.
    rewrite (@register_lookup_set_other sail_pc_reg sail_minstret_increment_reg
      (sail_nextpc s_body) s_body) by reflexivity.
    exact Hir. }
  assert (Hno_pc :
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_pc = None).
  { unfold s_pc, put_sail_pc.
    rewrite (@register_lookup_set_other sail_pc_reg
      SailPostlude.sail_written_trigger_index_reg
      (sail_nextpc s_body) s_body) by reflexivity.
    exact Hno_body. }
  destruct (SailPostlude.sail_counter_dispatch_suffix_agrees reject_effects true
    inc_cy inc_ir (hart_csr h_body) s_pc Hc_pc Hcy_pc Hir_pc Hno_pc)
    as (tcnt & _ & Hcounter).
  change (SailPostlude.account_dispatch_state true s_pc) with sfinal in Hcounter.
  assert (Hsfinal_eq : sfinal = account_dispatch_state true s_pc).
  { unfold sfinal, successful_try_step_state, s_pc, account_dispatch_state.
    reflexivity. }
  assert (Hpc : R_pc h' sfinal).
  { unfold R_pc. rewrite Hsfinal_eq.
    rewrite SailPostlude.account_dispatch_preserves_pc.
    unfold s_pc. rewrite sail_pc_put_pc.
    symmetry. exact Hnext. }
  assert (Hx : R_xregs h' sfinal).
  { intro r. unfold R_xregs in *. unfold read_xreg in *.
    rewrite Hhx.
    rewrite Hsfinal_eq. rewrite SailPostlude.account_dispatch_preserves_xread.
    unfold s_pc. rewrite pc_write_preserves_xread.
    pose proof (R_hart_xregs h_body committed HbodyR r) as Hr.
    unfold R_xregs, read_xreg in Hr.
    rewrite Hr. unfold committed. rewrite pc_write_preserves_xread. reflexivity. }
  assert (Hc : R_counters (hart_csr h') sfinal).
  { rewrite Hcsr. exact Hcounter. }
  exists sfinal, tr.
  split; [exact Hmacro |].
  split; [exact Hpc |].
  split; [exact Hx |].
  split; [exact Hc |].
  split.
  - eapply R_hart_bump_account_dispatch; eassumption.
  - unfold sfinal. apply successful_try_step_clock_mtime.
Qed.

(* ------------------------------------------------------------------ *)
(* MRET bare quiescent macro                                          *)
(* ------------------------------------------------------------------ *)

Theorem mret_bare_quiescent_macro `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (r : ST.PMA_Region) :
  R_hart h s ->
  hart_priv h = PrivM ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  (forall p, Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s) p = ('b"0")) ->
  (forall p, Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s) p = ('b"0")) ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := Z_to_bv 32 0x30200073 in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  bv_extract 11 2 (csr_mstatus (hart_csr h)) <> Z_to_bv 2 2 ->
  bv_bit (csr_mstatus (hart_csr h)) 39 = false ->
  bv_bit (csr_misa (hart_csr h)) 20 = true ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  epc_aligned (csr_misa (hart_csr h)) (csr_mepc (hart_csr h)) ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := mret_post_state h (hart_tlb h) ic in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus
      (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    R_hart h' s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hh Hpriv Hirq Hempty Hwait Hint Hcyf Hirf
    pc hi word Hword Hrem Hbare Hp0 Hp1 Hr4 Hr2 Hrhi
    Hmpp Hmpv Hu Hsd Hal Hprof.
  destruct Hirq as [Hmip Hmie Hmsip Hsig Htm Hstce].
  set (s_irq := quiescent_irq_state s).
  set (s0 := sample_retirement_state s_irq).
  set (p := ST.register_lookup sail_priv_reg s0).
  set (s_pre := xret_setup_state s (@add_vec_int 64 (sail_pc s0) 4)).
  assert (Hh_pre : R_hart h s_pre) by (apply R_hart_xret_setup; exact Hh).
  assert (Hh_irq : R_hart h s_irq) by (apply R_hart_quiescent_irq; exact Hh).
  assert (Hpc0 : sail_pc s0 = pc).
  { unfold s0, s_irq, sail_pc, pc.
    rewrite sample_retirement_lookup_other by reflexivity.
    rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
    symmetry. exact (R_hart_pc h s Hh). }
  assert (Hact_s : ST.register_lookup SailPostlude.sail_hart_state_reg s =
      ST.HART_ACTIVE tt).
  { destruct (R_hart_wait h s Hh) as [_ Hact]. apply (proj1 Hact). exact Hwait. }
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq =
      ST.HART_ACTIVE tt).
  { unfold s_irq, quiescent_irq_state, sail_hart_state in *.
    rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. exact Hact_s. }
  destruct (SailIrqUpdate.update_mip_no_irq reject_effects s Hmip Hmsip Hsig Htm Hstce)
    as [tu Hu_run].
  assert (Hupdate : sail_run (with_registers_and_bus
      (with_plain_ram_reads base size reject_effects))
      (Sail.update_mip tt) (s, ram) tt (s_irq, ram) tu).
  { apply strict_run_under_registers.
    exact (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hu_run). }
  assert (Hmie0 : ST.register_lookup SailIrqUpdate.r_mie s0 =
      SailIrqUpdate.sail_zero64).
  { unfold s0, s_irq, quiescent_irq_state.
    now rewrite sample_retirement_lookup_other,
      SailIrqUpdate.update_mip_state_lookup_other by reflexivity. }
  destruct (SailIrqUpdate.dispatchInterrupt_quiescent_machine_runs
    base size s0 ram p Hmie0) as [ti Hi].
  destruct (SailIrqUpdate.prevent_reentrance_breakpoint_runs_ram
    base size s0 ram p) as [te He].
  assert (Hlow : bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3).
  { unfold pc in *. rewrite Hword. apply low2_mret. }
  assert (Hnc : is_compressed (ram_half ram pc) = false).
  { apply ram_word32_not_compressed. exact Hlow. }
  assert (Halign : bv_bit pc 0 = false).
  { apply (xret_aligned4_bit0 pc Hrem). }
  destruct (fetch32_bare_ram cfg h ram base size Halign Hnc Hbare Hp0 Hp1 Hr2 Hrhi)
    as (ic & Hf & Hb).
  assert (Hdecode_vm : decode32 (ram_word32 ram pc) = Some I_MRet).
  { unfold pc, word in Hword. unfold pc. rewrite Hword. apply vm_decode_mret. }
  change (fetch_instr cfg h (fetch32_txns ram pc)
    (FetchOk 4 (ram_word32 ram pc) (decode32 (ram_word32 ram pc))
      (hart_tlb h) ic)) in Hf.
  rewrite Hdecode_vm in Hf.
  assert (Hdecode_sail : Sail.ext_decode (ram_word32 ram pc) =
      ST.returnM (ST.MRET tt)).
  { unfold pc, word in Hword. unfold pc. rewrite Hword. apply sail_decode_mret. }
  pose proof (xret_bare_fetch_profile_setup s pc r Hprof)
    as [Hprivp Hclint Hsigp Hhtif Hmatch Hexecp Hpmp].
  assert (Hfetch_sail : exists tf, sail_run (registers_and_ram_reads base size)
      (Sail.fetch tt) (s0, ram) (ST.F_Base (ram_word32 ram pc)) (s0, ram) tf).
  { pose proof (sail_fetch_base_bare_machine base size s0 ram r) as Hfb.
    rewrite Hpc0 in Hfb.
    apply Hfb; try assumption. }
  destruct Hfetch_sail as [tf Hfetch_sail].
  destruct (exec_mret (hart_csr h)) as [[priv' pc'] cs'] eqn:Hexec.
  set (h_body := let '(priv0, pc0, cs0) := exec_mret (hart_csr h) in
    mkHartState priv0 pc0 (hart_xregs h) (hart_fregs h) cs0
      (hart_reservation h) (hart_wait h) (hart_sbuf h) (hart_tlb h) (hart_icache h)).
  set (h' := mret_post_state h (hart_tlb h) ic).
  assert (Hpriv_pre : ST.register_lookup sail_priv_reg s_pre = ST.Machine).
  { pose proof (R_hart_privilege h s_pre Hh_pre) as Hp.
    unfold R_privilege in Hp. rewrite Hpriv in Hp. exact Hp. }
  pose proof (R_hart_machine_csrs h s_pre Hh_pre) as Hmc_pre.
  assert (Hmpp_pre : bv_extract 11 2
      (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s_pre) <> Z_to_bv 2 2).
  { rewrite (R_mc_mstatus _ _ Hmc_pre). exact Hmpp. }
  assert (Hmpv_pre : bv_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s_pre) 39 = false).
  { rewrite (R_mc_mstatus _ _ Hmc_pre). exact Hmpv. }
  assert (Hu_pre : bv_bit (ST.register_lookup sail_misa_reg s_pre) 20 = true).
  { rewrite (R_mc_misa _ _ Hmc_pre). exact Hu. }
  assert (Hal_pre : epc_aligned (ST.register_lookup sail_misa_reg s_pre)
      (ST.register_lookup (ST.R_bitvector_64 ST.mepc) s_pre)).
  { rewrite (R_mc_misa _ _ Hmc_pre), (R_mc_mepc _ _ Hmc_pre). exact Hal. }
  assert (Hsd_pre : mstatus_sync_sd
      (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s_pre) =
      ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s_pre).
  { rewrite (R_mc_mstatus _ _ Hmc_pre). exact Hsd. }
  destruct (mret_equiv_R_hart h s_pre Hh_pre Hpriv Hmpp Hmpv
    Hu Hsd Hal) as [trE [sE [HrunE [HnpcE HRe]]]].
  destruct (sail_execute_MRET_runs s_pre Hpriv_pre Hmpp_pre Hmpv_pre
    Hu_pre Hal_pre) as [trE2 [sE2 [HrunE2 [Hms2 [Hpriv2 [Hnpc2 Hframe2]]]]]].
  assert (HsE : sE = sE2).
  { destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ HrunE HrunE2)
      as [_ [Hs _]].
    exact Hs. }
  assert (Hmci : csr_mcountinhibit cs' = csr_mcountinhibit (hart_csr h)).
  { pose proof (f_equal (fun t : PrivilegeMode * word64 * CsrState =>
      csr_mcountinhibit (snd t)) Hexec) as Hmci_proj.
    unfold exec_mret in Hmci_proj. cbn zeta in Hmci_proj.
    cbn [snd] in Hmci_proj.
    symmetry. exact Hmci_proj. }
  assert (Hpc' : pc' = csr_mepc (hart_csr h)).
  { pose proof (f_equal (fun t : PrivilegeMode * word64 * CsrState =>
      snd (fst t)) Hexec) as Hpc_proj.
    unfold exec_mret in Hpc_proj. cbn zeta in Hpc_proj.
    cbn [snd fst] in Hpc_proj.
    symmetry. exact Hpc_proj. }
  assert (HmcE : ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) sE =
      ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s).
  { rewrite HsE. rewrite (Hframe2 (ST.R_bitvector_64 ST.mcyclecfg)).
    - apply xret_setup_lookup_other;
        repeat first [reflexivity | (vm_compute; reflexivity)].
    - solve_reg_neq.
    - solve_reg_neq.
    - solve_reg_neq. }
  assert (HmrcE : ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) sE =
      ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s).
  { rewrite HsE. rewrite (Hframe2 (ST.R_bitvector_64 ST.minstretcfg)).
    - apply xret_setup_lookup_other;
        repeat first [reflexivity | (vm_compute; reflexivity)].
    - solve_reg_neq.
    - solve_reg_neq.
    - solve_reg_neq. }
  assert (HbodyR : R_hart h_body (put_sail_pc sE (sail_nextpc sE))).
  { unfold h_body. exact HRe. }
  assert (HinhE : R_counter_inhibit (hart_csr h_body) sE).
  { pose proof (R_hart_counter_inhibit h_body (put_sail_pc sE (sail_nextpc sE)) HbodyR)
      as Hci. unfold R_counter_inhibit in *.
    transitivity (ST.register_lookup sail_mcountinhibit_reg
      (put_sail_pc sE (sail_nextpc sE))); [exact Hci |].
    unfold put_sail_pc.
    apply (@register_lookup_set_other sail_pc_reg sail_mcountinhibit_reg
      (sail_nextpc sE) sE). reflexivity. }
  assert (HinhE' : R_counter_inhibit cs' sE).
  { unfold R_counter_inhibit in *. unfold h_body in HinhE.
    rewrite Hexec in HinhE. exact HinhE. }
  assert (Hcy_body : clock_gate sE (ST.register_lookup sail_priv_reg sE) =
      negb (bv_bit (csr_mcountinhibit cs') 0)).
  { apply clock_gate_agrees; [exact HinhE' |].
    rewrite HmcE. apply Hcyf. }
  assert (HlatchE : ST.register_lookup sail_minstret_increment_reg sE =
      retire_gate s_irq (ST.register_lookup sail_priv_reg s_irq)).
  { rewrite HsE. rewrite (Hframe2 sail_minstret_increment_reg).
    - unfold s_pre, xret_setup_state, put_sail_nextpc, s0.
      rewrite (@register_lookup_set_other sail_nextpc_reg
        sail_minstret_increment_reg _ _) by reflexivity.
      apply sample_retirement_latch.
    - solve_reg_neq.
    - solve_reg_neq.
    - solve_reg_neq. }
  assert (Hinh_irq : R_counter_inhibit (hart_csr h) s_irq).
  { apply (R_hart_counter_inhibit h s_irq). exact Hh_irq. }
  assert (Hfilter_ir_irq : Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
      (ST.register_lookup sail_priv_reg s_irq) = ('b"0")).
  { unfold s_irq, quiescent_irq_state.
    rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
    apply Hirf. }
  assert (Hir_body : (true && ST.register_lookup sail_minstret_increment_reg sE)%bool =
      negb (bv_bit (csr_mcountinhibit cs') 2)).
  { rewrite HlatchE.
    rewrite (retire_gate_agrees (hart_csr h) s_irq
      (ST.register_lookup sail_priv_reg s_irq) Hinh_irq Hfilter_ir_irq).
    cbn [andb]. rewrite Hmci. reflexivity. }
  assert (Hpriv_body : hart_priv h' = hart_priv h_body).
  { unfold h', h_body, mret_post_state. rewrite Hexec. reflexivity. }
  assert (Hpc_body : hart_pc h' = hart_pc h_body).
  { unfold h', h_body, mret_post_state. rewrite Hexec. reflexivity. }
  assert (Hx_body_h : hart_xregs h' = hart_xregs h_body).
  { unfold h', h_body, mret_post_state. rewrite Hexec. reflexivity. }
  assert (Hf_body_h : hart_fregs h' = hart_fregs h_body).
  { unfold h', h_body, mret_post_state. rewrite Hexec. reflexivity. }
  assert (Hw_body_h : hart_wait h' = hart_wait h_body).
  { unfold h', h_body, mret_post_state. rewrite Hexec. cbn.
    symmetry. exact Hwait. }
  assert (Hsb_body_h : hart_sbuf h' = hart_sbuf h_body).
  { unfold h', h_body, mret_post_state. rewrite Hexec. reflexivity. }
  assert (Hwait_body : hart_wait h_body = false).
  { unfold h_body. cbn. exact Hwait. }
  assert (Hnext_body : sail_nextpc sE = hart_pc h').
  { rewrite HnpcE. unfold h', mret_post_state. rewrite Hexec.
    symmetry. exact Hpc'. }
  assert (Hcsr_body : hart_csr h' =
      bump_counters_with (negb (bv_bit (csr_mcountinhibit cs') 0))
        (true && negb (bv_bit (csr_mcountinhibit cs') 2)) (hart_csr h_body)).
  { unfold h', h_body, mret_post_state. rewrite Hexec.
    unfold bump_counters. reflexivity. }
  assert (Help0 : ST.register_lookup (ST.R_bitvector_1 ST.elp) s0 = ('b"0")).
  { destruct (R_hart_boundary_rel h s Hh) as [_ _ _ Help_s].
    unfold s0, s_irq, quiescent_irq_state.
    rewrite sample_retirement_lookup_other,
      SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
    exact Help_s. }
  pose proof (register_run_embeds_into_ram_reads base size ram
    _ _ _ _ _ _ HrunE) as HrunE_ram.
  pose proof (sail_run_hart_active_ins base size s0 ram step_no
    (ram_word32 ram pc) (ST.MRET tt) sE false ti te tf trE
    Hi He Hfetch_sail Hdecode_sail Help0 HrunE_ram) as [ta Hbody_run].
  assert (Hbody : sail_run (with_registers_and_bus
      (with_plain_ram_reads base size reject_effects))
      (Sail.run_hart_active step_no) (sample_retirement_state s_irq, ram)
      (ST.Step_Execute (ST.Retire_Success tt,
        upper_instruction_info_ins (sample_retirement_state s_irq)
          (ram_word32 ram pc) (ST.MRET tt) false))
      (sE, ram) ta).
  { apply strict_run_under_registers.
    unfold s0 in Hbody_run. exact Hbody_run. }
  assert (HmtimeE : ST.register_lookup sail_mtime_reg sE =
      ST.register_lookup sail_mtime_reg s).
  { rewrite HsE. rewrite (Hframe2 sail_mtime_reg).
    - apply xret_setup_lookup_other;
        repeat first [reflexivity | (vm_compute; reflexivity)].
    - solve_reg_neq.
    - solve_reg_neq.
    - solve_reg_neq. }
  destruct (xret_finish_macro s s_irq base size ram step_no exit_wait
    (upper_instruction_info_ins (sample_retirement_state s_irq)
      (ram_word32 ram pc) (ST.MRET tt) false)
    sE h_body h'
    (negb (bv_bit (csr_mcountinhibit cs') 0))
    (true && negb (bv_bit (csr_mcountinhibit cs') 2)) tu ta
    Hupdate Hactive_irq HbodyR Hwait_body Hpriv_body Hpc_body Hx_body_h
    Hf_body_h Hw_body_h Hsb_body_h Hbody Hnext_body Hcy_body Hir_body Hcsr_body)
    as (sfin & trfin & Hmacro & Hpcfin & Hxfin & Hcfin & Hrfinal & Hmtimefin).
  assert (Hbuf : hart_sbuf h' = []).
  { unfold h', mret_post_state. rewrite Hexec. cbn. exact Hempty. }
  assert (Hseq : hart_seq_macro_step cfg irqs mtime (ram_bus_step base size)
      h ram (fetch32_txns ram pc) h' ram).
  { pose proof (hart_mret_step cfg irqs mtime h (fetch32_txns ram pc) 4
      (ram_word32 ram pc) (hart_tlb h) ic Hwait Hint Hf Hpriv) as Hstep.
    assert (Hseq0 : hart_seq_macro_step cfg irqs mtime (ram_bus_step base size)
        h ram
        (hart_event_txns (HBus (fetch32_txns ram pc)) ++
         map drain_txn (hart_sbuf h'))
        (set_sbuf h' []) ram).
    { eapply SeqMacro with (b1 := ram).
      - exact Hempty.
      - eapply BoundaryBus. exact Hstep.
      - exact Hb.
      - rewrite Hbuf. constructor. }
    rewrite Hbuf in Hseq0. cbn [hart_event_txns map] in Hseq0.
    rewrite app_nil_r in Hseq0.
    destruct h'; cbn in Hbuf; subst. cbn in Hseq0.
    exact Hseq0. }
  rewrite HmtimeE in Hmtimefin.
  exists ic, sfin, trfin. cbv zeta.
  split.
  - exact Hseq.
  - split.
    + exact Hmacro.
    + split.
      * exact (proj1 (registers_and_ram_reads_sound _ _ _ _ _ _ _ _
          (strict_run_under_registers _ _ _ _ _ _ _ _ Hmacro))).
      * split.
        -- exact Hpcfin.
        -- split.
           ++ exact Hxfin.
           ++ split.
              ** exact Hcfin.
              ** split.
                 { exact Hrfinal. }
                 { exact Hmtimefin. }
Qed.

(* ------------------------------------------------------------------ *)
(* SRET bare quiescent macro                                          *)
(* ------------------------------------------------------------------ *)

Theorem sret_bare_quiescent_macro `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (r : ST.PMA_Region) :
  R_hart h s ->
  (hart_priv h = PrivM \/
   (hart_priv h = PrivS /\
    bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit = false)) ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  (forall p, Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s) p = ('b"0")) ->
  (forall p, Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s) p = ('b"0")) ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := Z_to_bv 32 0x10200073 in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  bv_bit (csr_misa (hart_csr h)) 18 = true ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  epc_aligned (csr_misa (hart_csr h)) (csr_sepc (hart_csr h)) ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := sret_post_state h (hart_tlb h) ic in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step (with_registers_and_bus
      (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    R_hart h' s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hh Hpriv Hirq Hempty Hwait Hint Hcyf Hirf
    pc hi word Hword Hrem Hbare Hp0 Hp1 Hr4 Hr2 Hrhi
    Hs Hsd Hal Hprof.
  destruct Hirq as [Hmip Hmie Hmsip Hsig Htm Hstce].
  set (s_irq := quiescent_irq_state s).
  set (s0 := sample_retirement_state s_irq).
  set (p := ST.register_lookup sail_priv_reg s0).
  set (s_pre := xret_setup_state s (@add_vec_int 64 (sail_pc s0) 4)).
  assert (Hh_pre : R_hart h s_pre) by (apply R_hart_xret_setup; exact Hh).
  assert (Hh_irq : R_hart h s_irq) by (apply R_hart_quiescent_irq; exact Hh).
  assert (Hpc0 : sail_pc s0 = pc).
  { unfold s0, s_irq, sail_pc, pc.
    rewrite sample_retirement_lookup_other by reflexivity.
    rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
    symmetry. exact (R_hart_pc h s Hh). }
  assert (Hact_s : ST.register_lookup SailPostlude.sail_hart_state_reg s =
      ST.HART_ACTIVE tt).
  { destruct (R_hart_wait h s Hh) as [_ Hact]. apply (proj1 Hact). exact Hwait. }
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq =
      ST.HART_ACTIVE tt).
  { unfold s_irq, quiescent_irq_state, sail_hart_state in *.
    rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. exact Hact_s. }
  destruct (SailIrqUpdate.update_mip_no_irq reject_effects s Hmip Hmsip Hsig Htm Hstce)
    as [tu Hu_run].
  assert (Hupdate : sail_run (with_registers_and_bus
      (with_plain_ram_reads base size reject_effects))
      (Sail.update_mip tt) (s, ram) tt (s_irq, ram) tu).
  { apply strict_run_under_registers.
    exact (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hu_run). }
  assert (Hmie0 : ST.register_lookup SailIrqUpdate.r_mie s0 =
      SailIrqUpdate.sail_zero64).
  { unfold s0, s_irq, quiescent_irq_state.
    now rewrite sample_retirement_lookup_other,
      SailIrqUpdate.update_mip_state_lookup_other by reflexivity. }
  destruct (SailIrqUpdate.dispatchInterrupt_quiescent_machine_runs
    base size s0 ram p Hmie0) as [ti Hi].
  destruct (SailIrqUpdate.prevent_reentrance_breakpoint_runs_ram
    base size s0 ram p) as [te He].
  assert (Hlow : bv_extract 0 2 (ram_word32 ram pc) = Z_to_bv 2 3).
  { unfold pc in *. rewrite Hword. apply low2_sret. }
  assert (Hnc : is_compressed (ram_half ram pc) = false).
  { apply ram_word32_not_compressed. exact Hlow. }
  assert (Halign : bv_bit pc 0 = false).
  { apply (xret_aligned4_bit0 pc Hrem). }
  destruct (fetch32_bare_ram cfg h ram base size Halign Hnc Hbare Hp0 Hp1 Hr2 Hrhi)
    as (ic & Hf & Hb).
  assert (Hdecode_vm : decode32 (ram_word32 ram pc) = Some I_SRet).
  { unfold pc, word in Hword. unfold pc. rewrite Hword. apply vm_decode_sret. }
  change (fetch_instr cfg h (fetch32_txns ram pc)
    (FetchOk 4 (ram_word32 ram pc) (decode32 (ram_word32 ram pc))
      (hart_tlb h) ic)) in Hf.
  rewrite Hdecode_vm in Hf.
  assert (Hdecode_sail : Sail.ext_decode (ram_word32 ram pc) =
      ST.returnM (ST.SRET tt)).
  { unfold pc, word in Hword. unfold pc. rewrite Hword. apply sail_decode_sret. }
  pose proof (xret_bare_fetch_profile_setup s pc r Hprof)
    as [Hprivp Hclint Hsigp Hhtif Hmatch Hexecp Hpmp].
  assert (Hfetch_sail : exists tf, sail_run (registers_and_ram_reads base size)
      (Sail.fetch tt) (s0, ram) (ST.F_Base (ram_word32 ram pc)) (s0, ram) tf).
  { pose proof (sail_fetch_base_bare_machine base size s0 ram r) as Hfb.
    rewrite Hpc0 in Hfb.
    apply Hfb; try assumption. }
  destruct Hfetch_sail as [tf Hfetch_sail].
  destruct (exec_sret (hart_csr h)) as [[priv' pc'] cs'] eqn:Hexec.
  set (h_body := let '(priv0, pc0, cs0) := exec_sret (hart_csr h) in
    mkHartState priv0 pc0 (hart_xregs h) (hart_fregs h) cs0
      (hart_reservation h) (hart_wait h) (hart_sbuf h) (hart_tlb h) (hart_icache h)).
  set (h' := sret_post_state h (hart_tlb h) ic).
  pose proof (R_hart_privilege h s_pre Hh_pre) as Hp_pre.
  pose proof (R_hart_machine_csrs h s_pre Hh_pre) as Hmc_pre.
  pose proof (R_hart_supervisor_csrs h s_pre Hh_pre) as Hsc_pre.
  assert (Hpriv_pre : ST.register_lookup sail_priv_reg s_pre = ST.Machine \/
      (ST.register_lookup sail_priv_reg s_pre = ST.Supervisor /\
       bv_bit (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s_pre)
         mstatus_TSR_bit = false)).
  { unfold R_privilege in Hp_pre.
    destruct Hpriv as [Hm | [Hsup Htsr]].
    - left. transitivity (sail_privilege_of (hart_priv h)).
      + exact Hp_pre.
      + rewrite Hm. reflexivity.
    - right. split.
      + transitivity (sail_privilege_of (hart_priv h)).
        * exact Hp_pre.
        * rewrite Hsup. reflexivity.
      + rewrite (R_mc_mstatus _ _ Hmc_pre). exact Htsr. }
  assert (Hs_pre : bv_bit (ST.register_lookup sail_misa_reg s_pre) 18 = true).
  { rewrite (R_mc_misa _ _ Hmc_pre). exact Hs. }
  assert (Hal_pre : epc_aligned (ST.register_lookup sail_misa_reg s_pre)
      (ST.register_lookup (ST.R_bitvector_64 ST.sepc) s_pre)).
  { rewrite (R_mc_misa _ _ Hmc_pre), (R_sc_sepc _ _ Hsc_pre). exact Hal. }
  assert (Hsd_pre : mstatus_sync_sd
      (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s_pre) =
      ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s_pre).
  { rewrite (R_mc_mstatus _ _ Hmc_pre). exact Hsd. }
  destruct (sret_equiv_R_hart h s_pre Hh_pre Hpriv Hs Hsd Hal)
    as [trE [sE [HrunE [HnpcE HRe]]]].
  destruct (sail_execute_SRET_runs s_pre Hpriv_pre Hs_pre Hal_pre)
    as [trE2 [sE2 [HrunE2 [Hms2 [Hpriv2 [Hnpc2 Hframe2]]]]]].
  assert (HsE : sE = sE2).
  { destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ HrunE HrunE2)
      as [_ [HsEeq _]].
    exact HsEeq. }
  assert (Hmci : csr_mcountinhibit cs' = csr_mcountinhibit (hart_csr h)).
  { pose proof (f_equal (fun t : PrivilegeMode * word64 * CsrState =>
      csr_mcountinhibit (snd t)) Hexec) as Hmci_proj.
    unfold exec_sret in Hmci_proj. cbn zeta in Hmci_proj.
    cbn [snd] in Hmci_proj.
    symmetry. exact Hmci_proj. }
  assert (Hpc' : pc' = csr_sepc (hart_csr h)).
  { pose proof (f_equal (fun t : PrivilegeMode * word64 * CsrState =>
      snd (fst t)) Hexec) as Hpc_proj.
    unfold exec_sret in Hpc_proj. cbn zeta in Hpc_proj.
    cbn [snd fst] in Hpc_proj.
    symmetry. exact Hpc_proj. }
  assert (HmcE : ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) sE =
      ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s).
  { rewrite HsE. rewrite (Hframe2 (ST.R_bitvector_64 ST.mcyclecfg)).
    - apply xret_setup_lookup_other;
        repeat first [reflexivity | (vm_compute; reflexivity)].
    - solve_reg_neq.
    - solve_reg_neq.
    - solve_reg_neq.
    - solve_reg_neq. }
  assert (HmrcE : ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) sE =
      ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s).
  { rewrite HsE. rewrite (Hframe2 (ST.R_bitvector_64 ST.minstretcfg)).
    - apply xret_setup_lookup_other;
        repeat first [reflexivity | (vm_compute; reflexivity)].
    - solve_reg_neq.
    - solve_reg_neq.
    - solve_reg_neq.
    - solve_reg_neq. }
  assert (HbodyR : R_hart h_body (put_sail_pc sE (sail_nextpc sE))).
  { unfold h_body. exact HRe. }
  assert (HinhE : R_counter_inhibit (hart_csr h_body) sE).
  { pose proof (R_hart_counter_inhibit h_body (put_sail_pc sE (sail_nextpc sE)) HbodyR)
      as Hci. unfold R_counter_inhibit in *.
    transitivity (ST.register_lookup sail_mcountinhibit_reg
      (put_sail_pc sE (sail_nextpc sE))); [exact Hci |].
    unfold put_sail_pc.
    apply (@register_lookup_set_other sail_pc_reg sail_mcountinhibit_reg
      (sail_nextpc sE) sE). reflexivity. }
  assert (HinhE' : R_counter_inhibit cs' sE).
  { unfold R_counter_inhibit in *. unfold h_body in HinhE.
    rewrite Hexec in HinhE. exact HinhE. }
  assert (Hcy_body : clock_gate sE (ST.register_lookup sail_priv_reg sE) =
      negb (bv_bit (csr_mcountinhibit cs') 0)).
  { apply clock_gate_agrees; [exact HinhE' |].
    rewrite HmcE. apply Hcyf. }
  assert (HlatchE : ST.register_lookup sail_minstret_increment_reg sE =
      retire_gate s_irq (ST.register_lookup sail_priv_reg s_irq)).
  { rewrite HsE. rewrite (Hframe2 sail_minstret_increment_reg).
    - unfold s_pre, xret_setup_state, put_sail_nextpc, s0.
      rewrite (@register_lookup_set_other sail_nextpc_reg
        sail_minstret_increment_reg _ _) by reflexivity.
      apply sample_retirement_latch.
    - solve_reg_neq.
    - solve_reg_neq.
    - solve_reg_neq.
    - solve_reg_neq. }
  assert (Hinh_irq : R_counter_inhibit (hart_csr h) s_irq).
  { apply (R_hart_counter_inhibit h s_irq). exact Hh_irq. }
  assert (Hfilter_ir_irq : Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
      (ST.register_lookup sail_priv_reg s_irq) = ('b"0")).
  { unfold s_irq, quiescent_irq_state.
    rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
    apply Hirf. }
  assert (Hir_body : (true && ST.register_lookup sail_minstret_increment_reg sE)%bool =
      negb (bv_bit (csr_mcountinhibit cs') 2)).
  { rewrite HlatchE.
    rewrite (retire_gate_agrees (hart_csr h) s_irq
      (ST.register_lookup sail_priv_reg s_irq) Hinh_irq Hfilter_ir_irq).
    cbn [andb]. rewrite Hmci. reflexivity. }
  assert (Hpriv_body : hart_priv h' = hart_priv h_body).
  { unfold h', h_body, sret_post_state. rewrite Hexec. reflexivity. }
  assert (Hpc_body : hart_pc h' = hart_pc h_body).
  { unfold h', h_body, sret_post_state. rewrite Hexec. reflexivity. }
  assert (Hx_body_h : hart_xregs h' = hart_xregs h_body).
  { unfold h', h_body, sret_post_state. rewrite Hexec. reflexivity. }
  assert (Hf_body_h : hart_fregs h' = hart_fregs h_body).
  { unfold h', h_body, sret_post_state. rewrite Hexec. reflexivity. }
  assert (Hw_body_h : hart_wait h' = hart_wait h_body).
  { unfold h', h_body, sret_post_state. rewrite Hexec. cbn.
    symmetry. exact Hwait. }
  assert (Hsb_body_h : hart_sbuf h' = hart_sbuf h_body).
  { unfold h', h_body, sret_post_state. rewrite Hexec. reflexivity. }
  assert (Hwait_body : hart_wait h_body = false).
  { unfold h_body. cbn. exact Hwait. }
  assert (Hnext_body : sail_nextpc sE = hart_pc h').
  { rewrite HnpcE. unfold h', sret_post_state. rewrite Hexec.
    symmetry. exact Hpc'. }
  assert (Hcsr_body : hart_csr h' =
      bump_counters_with (negb (bv_bit (csr_mcountinhibit cs') 0))
        (true && negb (bv_bit (csr_mcountinhibit cs') 2)) (hart_csr h_body)).
  { unfold h', h_body, sret_post_state. rewrite Hexec.
    unfold bump_counters. reflexivity. }
  assert (Help0 : ST.register_lookup (ST.R_bitvector_1 ST.elp) s0 = ('b"0")).
  { destruct (R_hart_boundary_rel h s Hh) as [_ _ _ Help_s].
    unfold s0, s_irq, quiescent_irq_state.
    rewrite sample_retirement_lookup_other,
      SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
    exact Help_s. }
  pose proof (register_run_embeds_into_ram_reads base size ram
    _ _ _ _ _ _ HrunE) as HrunE_ram.
  pose proof (sail_run_hart_active_ins base size s0 ram step_no
    (ram_word32 ram pc) (ST.SRET tt) sE false ti te tf trE
    Hi He Hfetch_sail Hdecode_sail Help0 HrunE_ram) as [ta Hbody_run].
  assert (Hbody : sail_run (with_registers_and_bus
      (with_plain_ram_reads base size reject_effects))
      (Sail.run_hart_active step_no) (sample_retirement_state s_irq, ram)
      (ST.Step_Execute (ST.Retire_Success tt,
        upper_instruction_info_ins (sample_retirement_state s_irq)
          (ram_word32 ram pc) (ST.SRET tt) false))
      (sE, ram) ta).
  { apply strict_run_under_registers.
    unfold s0 in Hbody_run. exact Hbody_run. }
  assert (HmtimeE : ST.register_lookup sail_mtime_reg sE =
      ST.register_lookup sail_mtime_reg s).
  { rewrite HsE. rewrite (Hframe2 sail_mtime_reg).
    - apply xret_setup_lookup_other;
        repeat first [reflexivity | (vm_compute; reflexivity)].
    - solve_reg_neq.
    - solve_reg_neq.
    - solve_reg_neq.
    - solve_reg_neq. }
  destruct (xret_finish_macro s s_irq base size ram step_no exit_wait
    (upper_instruction_info_ins (sample_retirement_state s_irq)
      (ram_word32 ram pc) (ST.SRET tt) false)
    sE h_body h'
    (negb (bv_bit (csr_mcountinhibit cs') 0))
    (true && negb (bv_bit (csr_mcountinhibit cs') 2)) tu ta
    Hupdate Hactive_irq HbodyR Hwait_body Hpriv_body Hpc_body Hx_body_h
    Hf_body_h Hw_body_h Hsb_body_h Hbody Hnext_body Hcy_body Hir_body Hcsr_body)
    as (sfin & trfin & Hmacro & Hpcfin & Hxfin & Hcfin & Hrfinal & Hmtimefin).
  assert (Hbuf : hart_sbuf h' = []).
  { unfold h', sret_post_state. rewrite Hexec. cbn. exact Hempty. }
  assert (Hseq : hart_seq_macro_step cfg irqs mtime (ram_bus_step base size)
      h ram (fetch32_txns ram pc) h' ram).
  { pose proof (hart_sret_step cfg irqs mtime h (fetch32_txns ram pc) 4
      (ram_word32 ram pc) (hart_tlb h) ic Hwait Hint Hf Hpriv) as Hstep.
    assert (Hseq0 : hart_seq_macro_step cfg irqs mtime (ram_bus_step base size)
        h ram
        (hart_event_txns (HBus (fetch32_txns ram pc)) ++
         map drain_txn (hart_sbuf h'))
        (set_sbuf h' []) ram).
    { eapply SeqMacro with (b1 := ram).
      - exact Hempty.
      - eapply BoundaryBus. exact Hstep.
      - exact Hb.
      - rewrite Hbuf. constructor. }
    rewrite Hbuf in Hseq0. cbn [hart_event_txns map] in Hseq0.
    rewrite app_nil_r in Hseq0.
    destruct h'; cbn in Hbuf; subst. cbn in Hseq0.
    exact Hseq0. }
  rewrite HmtimeE in Hmtimefin.
  exists ic, sfin, trfin. cbv zeta.
  split.
  - exact Hseq.
  - split.
    + exact Hmacro.
    + split.
      * exact (proj1 (registers_and_ram_reads_sound _ _ _ _ _ _ _ _
          (strict_run_under_registers _ _ _ _ _ _ _ _ Hmacro))).
      * split.
        -- exact Hpcfin.
        -- split.
           ++ exact Hxfin.
           ++ split.
              ** exact Hcfin.
              ** split.
                 { exact Hrfinal. }
                 { exact Hmtimefin. }
Qed.
