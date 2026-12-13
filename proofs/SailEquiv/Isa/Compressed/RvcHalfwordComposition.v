From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart Decode FloatOps IntArith.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailWordOps Bitfield RamChunks BareFetch FetchWordAgreement SailFetchControl
  SailFetchPhysical SailBareTranslate SailCheckedRamRead PCBridge ClockBridge
  RamReadAdapter JumpAlignment DecodedBaseALU RvcDecode RvcFetch RvcComposition
  RvcFullComposition RvcFetchPhysical2 RvcAddiComposition RvcAddiFullComposition
  XRegBridge SailPostlude SailMacro TryStepSuccess SeqMacro StoreBuffer
  SailIrqUpdate ActiveOpImm HalfwordJumpComposition.

Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Frames for the quiescent interrupt setup.                           *)
(* ------------------------------------------------------------------ *)

Local Lemma quiescent_irq_xread_w2 s r :
  sail_xread (quiescent_irq_state s) r = sail_xread s r.
Proof.
  unfold sail_xread. destruct (sail_xreg r) as [x|] eqn:Hx; [|reflexivity].
  apply sail_xreg_ordinal_range in Hx.
  unfold quiescent_irq_state. rewrite SailIrqUpdate.update_mip_state_lookup_other; [reflexivity |].
  cbn [SailIrqUpdate.r_mip ST.register_beq]. apply Z.eqb_neq.
  lazymatch goal with
  | |- ?ord <> ?dst =>
    let n := eval vm_compute in dst in change (ord <> n); lia
  end.
Qed.

Local Lemma quiescent_irq_preserves_opimm_state_w2 h s :
  R_opimm_initial h s -> R_opimm_initial h (quiescent_irq_state s).
Proof.
  intros [Hp Hx Hc Hinh Hcy Hir Ha Ht Hl].
  constructor.
  - unfold R_pc, sail_pc, quiescent_irq_state in *. now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - intro r. rewrite quiescent_irq_xread_w2. apply Hx.
  - unfold R_counters, quiescent_irq_state in *. now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold R_counter_inhibit, quiescent_irq_state in *. now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
Qed.

Local Lemma sail_misa_c_enabled_quiescent_irq_state_w2 s :
  sail_misa_c_enabled s -> sail_misa_c_enabled (quiescent_irq_state s).
Proof.
  intro H.
  unfold sail_misa_c_enabled, sail_misa_reg, quiescent_irq_state in *.
  now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
Qed.

Local Lemma sail_priv_quiescent_irq_state_w2 s :
  ST.register_lookup sail_priv_reg (quiescent_irq_state s) =
  ST.register_lookup sail_priv_reg s.
Proof.
  unfold quiescent_irq_state.
  now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
Qed.

(* From a PC that is 2 modulo 4, the halfword fetch needs only bit 0 clear. *)
Local Lemma mod4_two_bit0_w2 (pc : word64) :
  Z.rem (bv_unsigned pc) 4 = 2 -> bv_bit pc 0 = false.
Proof.
  intro Hrem.
  assert (Hmod : bv_unsigned pc mod 4 = 2).
  { rewrite Z.rem_mod_nonneg in Hrem by (pose proof (bv_unsigned_in_range 64 pc); lia).
    exact Hrem. }
  unfold bv_bit. cbn [Z.of_N].
  rewrite <- (Z.mod_pow2_bits_low (bv_unsigned pc) 2 0) by lia.
  change (2 ^ 2) with 4. rewrite Hmod. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* C.NOP paired macro using the real W2 Sail fetch, rather than a       *)
(* framed physical fetch.  This is the width-2 analogue of             *)
(* [c_nop_macro_from_bare_fetch].                                       *)
(* ------------------------------------------------------------------ *)

Corollary c_nop_macro_from_bare_fetch_w2 `{FloatOps} cfg irqs mtime h s s_irq s0
    base size ram step_no exit_wait txns tlb ic reentrant
    t_update t_irq t_reenter r :
  s0 = sample_retirement_state s_irq ->
  R_pc h s_irq ->
  R_xregs h s_irq ->
  R_counters (hart_csr h) s_irq ->
  R_counter_inhibit (hart_csr h) s_irq ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg s_irq = None ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s_irq = ('b"0") ->
  sail_misa_c_enabled s_irq ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr cfg h txns
    (FetchOk 2 (BitOps.zext32 c_nop_half) (Some c_nop_vm_instr) tlb ic) ->
  bus_txns_step (ram_bus_step base size) txns ram ram ->
  sail_run (registers_and_ram_reads base size) (Sail.update_mip tt)
    (s, ram) tt (s_irq, ram) t_update ->
  let p := ST.register_lookup sail_priv_reg s0 in
  sail_run (registers_and_ram_reads base size) (Sail.dispatchInterrupt p)
    (s0, ram) None (s0, ram) t_irq ->
  sail_run (registers_and_ram_reads base size) (Sail.prevent_reentrance ST.TA_Breakpoint p)
    (s0, ram) reentrant (s0, ram) t_reenter ->
  @subrange_vec_dec 32 (ram_word32 ram (sail_pc s0)) 15 0 = c_nop_half ->
  ST.register_lookup sail_priv_reg s0 = ST.Machine ->
  range_contains base size (sail_pc s0) W2 = true ->
  Z.rem (bv_unsigned (sail_pc s0)) 4 = 2 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned (sail_pc s0) + 2 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned (sail_pc s0) + 2 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s0 = None ->
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s0)
    (ST.Physaddr (sail_pc s0)) 2 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s0) i) =
    Z_to_bv 2 0) ->
  let h' := retire_c_nop h tlb ic in
  exists s' tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram txns h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s_irq) 1.
Proof.
  intros Hs0 Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help Hcm Hempty Hw Hint Hf Hb
    Hupdate p Hdispatch Hreenter Hword Hpriv Hrange Hrem Hclint Hsig Hhtif
    Hmatch Hexec Hpmp h'.
  subst s0.
  assert (Hword_half : ram_half ram (sail_pc (sample_retirement_state s_irq)) = c_nop_half).
  { rewrite ram_word32_low16 in Hword. exact Hword. }
  assert (Hcm0 : sail_misa_c_enabled (sample_retirement_state s_irq)).
  { apply sail_misa_c_enabled_sample. exact Hcm. }
  destruct (sail_fetch_c_nop_halfword_bare_machine base size
    (sample_retirement_state s_irq) ram r
    Hpriv Hrange Hrem Hclint Hsig Hhtif Hmatch Hexec Hpmp Hword_half Hcm0)
    as [tf Hfetch].
  apply (c_nop_macro_from_matching_fetch cfg irqs mtime h s s_irq
    base size ram step_no exit_wait txns tlb ic reentrant t_update t_irq t_reenter tf
    Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help Hcm Hempty Hw Hint Hf Hb Hupdate
    Hdispatch Hreenter Hfetch).
Qed.

(* ------------------------------------------------------------------ *)
(* Full symbolic C.NOP macro on the 2-mod-4 halfword path.  The W2     *)
(* Sail fetch is constructed from the real Bare/PMP/PMA/profile/RAM    *)
(* assumptions; no physical fetch or decoder run is assumed.           *)
(* ------------------------------------------------------------------ *)

Theorem c_nop_bare_quiescent_macro_full_halfword `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  sail_misa_c_enabled s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let pc := hart_pc h in
  ram_half ram pc = c_nop_half ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  let s0 := sample_retirement_state (quiescent_irq_state s) in
  range_contains base size (sail_pc s0) W2 = true ->
  Z.rem (bv_unsigned (sail_pc s0)) 4 = 2 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned (sail_pc s0) + 2 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned (sail_pc s0) + 2 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s0 = None ->
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s0)
    (ST.Physaddr pc) 2 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s0) i) =
    Z_to_bv 2 0) ->
  exists ic s' tr,
    let h' := retire_c_nop h (hart_tlb h) ic in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      [ram_read_txn ram RFetch (hart_pc h, W2)] h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hwait Hint Hcm Hpriv
    pc Hhalf Hbare Hperm s0 Hrange0 Hrem0 Hclint0 Hsig0 Hhtif0 Hmatch0 Hexec0 Hpmp0.
  subst pc.
  set (sI := quiescent_irq_state s) in *.
  assert (Hinit_irq : R_opimm_initial h sI)
    by (now apply quiescent_irq_preserves_opimm_state_w2).
  destruct Hinit_irq as [Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help].
  destruct Hirq as [Hmip Hmie Hmsip Hsig Htm Hstce].
  destruct (SailIrqUpdate.update_mip_no_irq reject_effects s Hmip Hmsip Hsig Htm Hstce)
    as [tu Hu].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hu) as Hupdate.
  set (p := ST.register_lookup sail_priv_reg s0) in *.
  assert (Hmie0 : ST.register_lookup SailIrqUpdate.r_mie s0 = SailIrqUpdate.sail_zero64).
  { unfold s0, sI, quiescent_irq_state.
    now rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity. }
  destruct (SailIrqUpdate.dispatchInterrupt_quiescent_machine_runs base size s0 ram p Hmie0)
    as [ti Hdispatch].
  destruct (SailIrqUpdate.prevent_reentrance_breakpoint_runs_ram base size s0 ram p)
    as [te Hreenter].
  assert (Hpc0 : sail_pc s0 = hart_pc h).
  { unfold s0, sI, sail_pc, R_pc, quiescent_irq_state in *.
    rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity.
    unfold sail_pc in Hpc.
    rewrite SailIrqUpdate.update_mip_state_lookup_other in Hpc by reflexivity.
    symmetry. exact Hpc. }
  assert (Hrem_pc : Z.rem (bv_unsigned (hart_pc h)) 4 = 2).
  { rewrite <- Hpc0. exact Hrem0. }
  assert (Halign : bv_bit (hart_pc h) 0 = false)
    by (apply mod4_two_bit0_w2, Hrem_pc).
  assert (Hrange2 : range_contains base size (hart_pc h) W2 = true).
  { rewrite <- Hpc0. exact Hrange0. }
  destruct (fetch_c_nop_bare_ram cfg h ram base size Halign Hhalf Hbare Hperm Hrange2)
    as [ic [Hf Hb]].
  assert (Hword : @subrange_vec_dec 32 (ram_word32 ram (sail_pc s0)) 15 0 = c_nop_half).
  { rewrite Hpc0, ram_word32_low16. exact Hhalf. }
  assert (Hcm_irq : sail_misa_c_enabled sI).
  { unfold sI. apply sail_misa_c_enabled_quiescent_irq_state_w2. exact Hcm. }
  assert (Hpriv0 : ST.register_lookup sail_priv_reg s0 = ST.Machine).
  { unfold s0, sI, sail_priv_reg.
    rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity.
    exact Hpriv. }
  assert (Hmatch0' : Sail.matching_pma_region
      (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s0)
      (ST.Physaddr (sail_pc s0)) 2 = Some r).
  { rewrite Hpc0. exact Hmatch0. }
  assert (Hmt : ST.register_lookup sail_mtime_reg sI =
      ST.register_lookup sail_mtime_reg s).
  { unfold sI, quiescent_irq_state.
    now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. }
  rewrite <- Hmt.
  exists ic.
  refine (@c_nop_macro_from_bare_fetch_w2 H cfg irqs mtime h s sI s0
    base size ram step_no exit_wait
    [ram_read_txn ram RFetch (hart_pc h, W2)] (hart_tlb h) ic false
    tu ti te r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - reflexivity.
  - exact Hpc.
  - exact Hx.
  - exact Hc.
  - exact Hinh.
  - exact Hcy.
  - exact Hir.
  - exact Hactive.
  - exact Hnone.
  - exact Help.
  - exact Hcm_irq.
  - exact Hempty.
  - exact Hwait.
  - exact Hint.
  - exact Hf.
  - exact Hb.
  - exact Hupdate.
  - exact Hdispatch.
  - exact Hreenter.
  - exact Hword.
  - exact Hpriv0.
  - exact Hrange0.
  - exact Hrem0.
  - exact Hclint0.
  - exact Hsig0.
  - exact Hhtif0.
  - exact Hmatch0'.
  - exact Hexec0.
  - exact Hpmp0.
Qed.

(* ------------------------------------------------------------------ *)
(* Analogous fully discharged C.ADDI macro on the same halfword path.  *)
(* The only extra inputs are the decoded RVC fields and nonzero rd.     *)
(* ------------------------------------------------------------------ *)

Theorem rvc_alu_bare_quiescent_macro_full_halfword `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (half : word16) ins (body : RvcIntegerBody) (rd : reg_id) r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  sail_misa_c_enabled s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let pc := hart_pc h in
  ram_half ram pc = half ->
  is_compressed half = true ->
  decode16 half = Some (vm_rvc_body body rd) ->
  (forall sd, sail_misa_c_enabled sd ->
    exists tr, sail_run (with_registers reject_effects)
      (Sail.ext_decode_compressed half) sd ins sd tr) ->
  Sail.execute ins = ST.returnM (ST.ExecuteAs (sail_rvc_body body rd)) ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  let s0 := sample_retirement_state (quiescent_irq_state s) in
  range_contains base size (sail_pc s0) W2 = true ->
  Z.rem (bv_unsigned (sail_pc s0)) 4 = 2 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned (sail_pc s0) + 2 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned (sail_pc s0) + 2 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s0 = None ->
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s0)
    (ST.Physaddr pc) 2 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s0) i) =
    Z_to_bv 2 0) ->
  exists ic s' tr,
    let h' := retire_rvc_body h body rd (hart_tlb h) ic in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      [ram_read_txn ram RFetch (hart_pc h, W2)] h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hwait Hint Hcm Hpriv
    pc Hhalf Hcomp Hvm Hdecode Hlower Hbare Hperm s0 Hrange0 Hrem0 Hclint0 Hsig0 Hhtif0
    Hmatch0 Hexec0 Hpmp0.
  subst pc.
  set (sI := quiescent_irq_state s) in *.
  assert (Hinit_irq : R_opimm_initial h sI)
    by (now apply quiescent_irq_preserves_opimm_state_w2).
  destruct Hinit_irq as [Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help].
  destruct Hirq as [Hmip Hmie Hmsip Hsig Htm Hstce].
  destruct (SailIrqUpdate.update_mip_no_irq reject_effects s Hmip Hmsip Hsig Htm Hstce)
    as [tu Hu].
  pose proof (register_run_embeds_into_ram_reads base size ram _ _ _ _ _ _ Hu) as Hupdate.
  set (p := ST.register_lookup sail_priv_reg s0) in *.
  assert (Hmie0 : ST.register_lookup SailIrqUpdate.r_mie s0 = SailIrqUpdate.sail_zero64).
  { unfold s0, sI, quiescent_irq_state.
    now rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity. }
  destruct (SailIrqUpdate.dispatchInterrupt_quiescent_machine_runs base size s0 ram p Hmie0)
    as [ti Hdispatch].
  destruct (SailIrqUpdate.prevent_reentrance_breakpoint_runs_ram base size s0 ram p)
    as [te Hreenter].
  assert (Hpc0 : sail_pc s0 = hart_pc h).
  { unfold s0, sI, sail_pc, R_pc, quiescent_irq_state in *.
    rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity.
    unfold sail_pc in Hpc.
    rewrite SailIrqUpdate.update_mip_state_lookup_other in Hpc by reflexivity.
    symmetry. exact Hpc. }
  assert (Hrem_pc : Z.rem (bv_unsigned (hart_pc h)) 4 = 2).
  { rewrite <- Hpc0. exact Hrem0. }
  assert (Halign : bv_bit (hart_pc h) 0 = false)
    by (apply mod4_two_bit0_w2, Hrem_pc).
  assert (Hrange2 : range_contains base size (hart_pc h) W2 = true).
  { rewrite <- Hpc0. exact Hrange0. }
  destruct (fetch_rvc_bare_ram cfg h ram base size half (vm_rvc_body body rd)
    Halign Hhalf Hcomp Hvm Hbare Hperm Hrange2) as [ic [Hf Hb]].
  assert (Hword : @subrange_vec_dec 32 (ram_word32 ram (sail_pc s0)) 15 0 = half).
  { rewrite Hpc0, ram_word32_low16. exact Hhalf. }
  assert (Hword_half : ram_half ram (sail_pc s0) = half).
  { rewrite ram_word32_low16 in Hword. exact Hword. }
  assert (Hlow : bv_extract 0 2
      (@subrange_vec_dec 32 (ram_word32 ram (sail_pc s0)) 15 0) <> Z_to_bv 2 3).
  { rewrite Hword.
    unfold is_compressed in Hcomp.
    apply Bool.negb_true_iff in Hcomp.
    apply bool_decide_eq_false_1 in Hcomp.
    intro Heq. apply Hcomp.
    apply (f_equal bv_unsigned) in Heq.
    vm_compute in Heq. exact Heq. }
  assert (Hlow_half : bv_extract 0 2 half <> Z_to_bv 2 3).
  { rewrite <- Hword. exact Hlow. }
  assert (Hcm_irq : sail_misa_c_enabled sI).
  { unfold sI. apply sail_misa_c_enabled_quiescent_irq_state_w2. exact Hcm. }
  assert (Hcm0 : sail_misa_c_enabled s0).
  { unfold s0. apply sail_misa_c_enabled_sample. exact Hcm_irq. }
  assert (Hpriv0 : ST.register_lookup sail_priv_reg s0 = ST.Machine).
  { unfold s0, sI, sail_priv_reg, quiescent_irq_state.
    rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity.
    exact Hpriv. }
  assert (Hmatch0' : Sail.matching_pma_region
      (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s0)
      (ST.Physaddr (sail_pc s0)) 2 = Some r).
  { rewrite Hpc0. exact Hmatch0. }
  assert (Hmt : ST.register_lookup sail_mtime_reg sI =
      ST.register_lookup sail_mtime_reg s).
  { unfold sI, quiescent_irq_state.
    now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. }
  rewrite <- Hmt.
  destruct (sail_fetch_halfword_bare_machine_physical base size s0 ram r half
    Hpriv0 Hrange0 Hrem0 Hclint0 Hsig0 Hhtif0 Hmatch0' Hexec0 Hpmp0
    Hword_half Hcm0 Hlow_half) as [tf Hfetch0].
  exists ic.
  refine (@rvc_alu_macro_from_matching_fetch H cfg irqs mtime h s sI
    base size ram step_no exit_wait half ins body rd
    [ram_read_txn ram RFetch (hart_pc h, W2)] (hart_tlb h) ic false
    tu ti te tf
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - exact Hdecode.
  - exact Hlower.
  - exact Hpc.
  - exact Hx.
  - exact Hc.
  - exact Hinh.
  - exact Hcy.
  - exact Hir.
  - exact Hactive.
  - exact Hnone.
  - exact Help.
  - exact Hcm_irq.
  - exact Hempty.
  - exact Hwait.
  - exact Hint.
  - exact Hf.
  - exact Hb.
  - exact Hupdate.
  - exact Hdispatch.
  - exact Hreenter.
  - exact Hfetch0.
Qed.

Theorem c_addi_bare_quiescent_macro_full_halfword `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (half : word16) (imm : bv 6) (rd : reg_id) r :
  R_opimm_initial h s ->
  sail_irqs_quiescent s ->
  hart_sbuf h = nil ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  sail_misa_c_enabled s ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  let pc := hart_pc h in
  ram_half ram pc = half ->
  rvc_ci_fields half imm rd ->
  ST.Regidx rd <> ST.Regidx rvc_x0 ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  let s0 := sample_retirement_state (quiescent_irq_state s) in
  range_contains base size (sail_pc s0) W2 = true ->
  Z.rem (bv_unsigned (sail_pc s0)) 4 = 2 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned (sail_pc s0) + 2 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned (sail_pc s0) + 2 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s0 = None ->
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s0)
    (ST.Physaddr pc) 2 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  (forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s0) i) =
    Z_to_bv 2 0) ->
  exists ic s' tr,
    let h' := retire_c_addi h (hart_tlb h) ic imm rd in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      [ram_read_txn ram RFetch (hart_pc h, W2)] h' ram /\
    sail_macro_step (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hinit Hirq Hempty Hw Hint Hc Hpriv pc Hhalf Hfields Hrd.
  pose (body := BaseImm ST.ADDI (@Sail.sign_extend' 6 12 imm) rd).
  assert (Hvm : decode16 half = Some (vm_base_alu body rd)).
  { unfold body. cbn [vm_base_alu]. rewrite <- sext64_sign_extend12.
    now apply vm_decode_c_ci. }
  pose proof (@rvc_alu_bare_quiescent_macro_full_halfword H cfg irqs mtime h s
    base size ram step_no exit_wait half (ST.C_ADDI (imm, ST.Regidx rd)) (RvcBaseALU body) rd r
    Hinit Hirq Hempty Hw Hint Hc Hpriv Hhalf (rvc_fields_compressed half imm rd Hfields)
    Hvm (fun sd Hcd => sail_decode_c_addi_runs reject_effects sd half imm rd Hcd Hfields Hrd)
    (sail_execute_c_addi imm rd)) as Hmacro.
  cbn zeta in *.
  unfold body, retire_rvc_body in Hmacro.
  cbn [rvc_body_value base_alu_value] in Hmacro.
  rewrite <- sext64_sign_extend12 in Hmacro.
  exact Hmacro.
Qed.
