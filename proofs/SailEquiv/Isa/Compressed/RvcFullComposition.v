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
  XRegBridge SailPostlude SailMacro TryStepSuccess SeqMacro StoreBuffer SailIrqUpdate
  ActiveOpImm HalfwordJumpComposition.

Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Frames for the quiescent interrupt setup.                           *)
(* ------------------------------------------------------------------ *)

Local Lemma quiescent_irq_xread s r :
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

Local Lemma quiescent_irq_preserves_opimm_state h s :
  R_opimm_initial h s -> R_opimm_initial h (quiescent_irq_state s).
Proof.
  intros [Hp Hx Hc Hinh Hcy Hir Ha Ht Hl].
  constructor.
  - unfold R_pc, sail_pc, quiescent_irq_state in *. now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - intro r. rewrite quiescent_irq_xread. apply Hx.
  - unfold R_counters, quiescent_irq_state in *. now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold R_counter_inhibit, quiescent_irq_state in *. now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state; now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
Qed.

Local Lemma sail_misa_c_enabled_quiescent_irq_state s :
  sail_misa_c_enabled s -> sail_misa_c_enabled (quiescent_irq_state s).
Proof.
  intro H.
  unfold sail_misa_c_enabled, sail_misa_reg, quiescent_irq_state in *.
  now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
Qed.

Local Lemma sail_priv_quiescent_irq_state s :
  ST.register_lookup sail_priv_reg (quiescent_irq_state s) =
  ST.register_lookup sail_priv_reg s.
Proof.
  unfold quiescent_irq_state.
  now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Symbolic C.NOP fetch: one legal W2 fetch and the RAM bus step.      *)
(* ------------------------------------------------------------------ *)

Lemma ram_word32_low16 ram pc :
  @subrange_vec_dec 32 (ram_word32 ram pc) 15 0 = ram_half ram pc.
Proof.
  rewrite sail_fetch_low16.
  unfold ram_word32.
  rewrite (extract_concat_low 16 16 0 16) by lia.
  apply extract_all.
Qed.

Lemma decode16_c_nop : decode16 c_nop_half = Some c_nop_vm_instr.
Proof. vm_compute. reflexivity. Qed.

Lemma c_nop_half_compressed : is_compressed c_nop_half = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma fetch_half_bare cfg cs tlb ic priv pa ram :
  translation_active cs (effective_priv cs priv AccFetch) = false ->
  fetch_permission cfg cs priv pa ->
  fetch_half cfg cs tlb ic priv pa [ram_read_txn ram RFetch (pa, W2)]
    (HalfOk (ram_half ram pa) tlb (icache_insert_half ic pa (ram_half ram pa))).
Proof.
  intros Hbare [Hpmp Hpma]. eapply FetchHalf_BusOk with (txns := []).
  - now apply Trans_Bare.
  - exact Hpmp.
  - exact Hpma.
Qed.

Lemma fetch_c_nop_bare_ram cfg h ram base size :
  let pc := hart_pc h in
  let cs := hart_csr h in
  let priv := hart_priv h in
  bv_bit pc 0 = false ->
  ram_half ram pc = c_nop_half ->
  translation_active cs (effective_priv cs priv AccFetch) = false ->
  fetch_permission cfg cs priv pc ->
  range_contains base size pc W2 = true ->
  exists ic,
    fetch_instr cfg h [ram_read_txn ram RFetch (pc, W2)]
      (FetchOk 2 (BitOps.zext32 c_nop_half) (Some c_nop_vm_instr) (hart_tlb h) ic) /\
    bus_txns_step (ram_bus_step base size)
      [ram_read_txn ram RFetch (pc, W2)] ram ram.
Proof.
  intros pc cs priv Halign Hhalf Hbare Hperm Hrange.
  eexists. split.
  - rewrite <- decode16_c_nop.
    rewrite <- Hhalf.
    eapply Fetch_Compressed; [exact Halign | |].
    + eapply fetch_half_bare; [exact Hbare | exact Hperm].
    + rewrite Hhalf. apply c_nop_half_compressed.
  - cbn [ram_read_txn]. econstructor; [now apply Ram_Load | constructor].
Qed.

(* ------------------------------------------------------------------ *)
(* Full symbolic C.NOP macro.  All Sail update/interrupt/reentry/fetch  *)
(* runs are discharged from the quiescent profile and symbolic RAM.     *)
(* ------------------------------------------------------------------ *)

Theorem c_nop_bare_quiescent_macro_full `{FloatOps} cfg irqs mtime h s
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
  bv_bit pc 0 = false ->
  translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  range_contains base size pc W2 = true ->
  let s0 := sample_retirement_state (quiescent_irq_state s) in
  range_contains base size (sail_pc s0) W4 = true ->
  Z.rem (bv_unsigned (sail_pc s0)) 4 = 0 ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned (sail_pc s0) + 4 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned (sail_pc s0) + 4 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s0 = None ->
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s0)
    (ST.Physaddr (sail_pc s0)) 4 = Some r ->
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
    pc Hhalf Halign Hbare Hperm Hrange2 s0 Hrange0 Hrem0 Hclint0 Hsig0 Hhtif0 Hmatch0 Hexec0 Hpmp0.
  set (sI := quiescent_irq_state s) in *.
  assert (Hinit_irq : R_opimm_initial h sI)
    by (now apply quiescent_irq_preserves_opimm_state).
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
  destruct (fetch_c_nop_bare_ram cfg h ram base size Halign Hhalf Hbare Hperm Hrange2)
    as [ic [Hf Hb]].
  assert (Hpc0 : sail_pc s0 = hart_pc h).
  { unfold s0, sI, sail_pc, R_pc, quiescent_irq_state in *.
    rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity.
    unfold sail_pc in Hpc.
    rewrite SailIrqUpdate.update_mip_state_lookup_other in Hpc by reflexivity.
    symmetry. exact Hpc. }
  assert (Hword : @subrange_vec_dec 32 (ram_word32 ram (sail_pc s0)) 15 0 = c_nop_half).
  { rewrite Hpc0, ram_word32_low16. exact Hhalf. }
  assert (Hlow : bv_extract 0 2 (@subrange_vec_dec 32 (ram_word32 ram (sail_pc s0)) 15 0)
      <> Z_to_bv 2 3).
  { rewrite Hword. vm_compute. discriminate 1. }
  assert (Hcm_irq : sail_misa_c_enabled sI).
  { unfold sI. apply sail_misa_c_enabled_quiescent_irq_state. exact Hcm. }
  assert (Hpriv0 : ST.register_lookup sail_priv_reg s0 = ST.Machine).
  { unfold s0, sI, sail_priv_reg.
    rewrite sample_retirement_lookup_other, SailIrqUpdate.update_mip_state_lookup_other
      by reflexivity.
    exact Hpriv. }
  assert (Hmt : ST.register_lookup sail_mtime_reg sI =
      ST.register_lookup sail_mtime_reg s).
  { unfold sI, quiescent_irq_state.
    now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity. }
  rewrite <- Hmt.
  exists ic.
  refine (@c_nop_macro_from_bare_fetch H cfg irqs mtime h s sI s0
    base size ram step_no exit_wait
    [ram_read_txn ram RFetch (hart_pc h, W2)] (hart_tlb h) ic false
    tu ti te r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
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
  - exact Hlow.
  - exact Hpriv0.
  - exact Hrange0.
  - exact Hrem0.
  - exact Hclint0.
  - exact Hsig0.
  - exact Hhtif0.
  - exact Hmatch0.
  - exact Hexec0.
  - exact Hpmp0.
Qed.
