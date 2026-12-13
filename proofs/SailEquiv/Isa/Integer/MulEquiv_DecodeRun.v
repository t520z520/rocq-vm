From Stdlib Require Import List ZArith Lia.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Hart CSR FloatOps Decode PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SeqMacro PCBridge XRegBridge ClockBridge
  DecodedBaseALU DecodeEquiv_OpImm BareFetch FetchWitness RamReadAdapter
  ActiveOpImm ActiveOpImmWitness SailRunDeterminism
  MulEquiv_Op MulEquiv_Macro MulEquiv_Decode MulEquiv_Active.

Import ListNotations.
Open Scope Z_scope.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

(* ------------------------------------------------------------------ *)
(* A concrete legal MUL word.                                          *)
(* ------------------------------------------------------------------ *)

Definition mul_decode_fixture_op : ST.mul_op :=
  {| ST.mul_op_result_part := ST.Low;
     ST.mul_op_signed_rs1 := ST.Signed;
     ST.mul_op_signed_rs2 := ST.Signed |}.

Definition mul_decode_fixture_word : word32 :=
  encode_mul mul_decode_fixture_op (Z_to_bv 5 1) (Z_to_bv 5 2) (Z_to_bv 5 3).

Definition mul_decode_fixture_expected : ST.instruction :=
  ST.MUL (ST.Regidx (Z_to_bv 5 2), ST.Regidx (Z_to_bv 5 1),
          ST.Regidx (Z_to_bv 5 3), mul_decode_fixture_op).

Definition mul_decode_fixture_misa : word64 := Z_to_bv 64 0x800000000014112f.

(* ------------------------------------------------------------------ *)
(* Decode run over an abstract state, with only the misa.M read         *)
(* supplied by a handler abstraction.                                   *)
(* ------------------------------------------------------------------ *)

Definition decode_misa_handler : effect_handler_on unit :=
  fun A oc _ =>
    match oc with
    | SI.RegRead (ST.R_bitvector_64 ST.misa) _ =>
        Some (mul_decode_fixture_misa, tt)
    | _ => None
    end.

Definition mul_decode_fixture_trace : list (SI.iEvent (fun _ => ST.exception)) :=
  [SI.IEvent (SI.RegRead (ST.R_bitvector_64 ST.misa) None) mul_decode_fixture_misa].

Example decode_misa_run :
  run_sail 1024 decode_misa_handler (Sail.ext_decode mul_decode_fixture_word) tt
  = inl (mul_decode_fixture_expected, tt, mul_decode_fixture_trace).
Proof. vm_compute. reflexivity. Qed.

Lemma decode_misa_run_sail :
  sail_run decode_misa_handler (Sail.ext_decode mul_decode_fixture_word)
    tt mul_decode_fixture_expected tt mul_decode_fixture_trace.
Proof. apply (run_sail_sound _ _ _ _ _ _ _ decode_misa_run). Qed.

Lemma mul_decode_fixture_run_any_state base size ram (s : ST.regstate)
    (Hmisa : ST.register_lookup (ST.R_bitvector_64 ST.misa) s = mul_decode_fixture_misa) :
  sail_run (registers_and_ram_reads base size) (Sail.ext_decode mul_decode_fixture_word)
    (s, ram) mul_decode_fixture_expected (s, ram) mul_decode_fixture_trace.
Proof.
  eapply (sail_run_embed decode_misa_handler (registers_and_ram_reads base size)
    (fun _ => (s, ram))).
  - intros U oc st v st' Hagree.
    destruct oc; cbn [decode_misa_handler] in Hagree; try discriminate.
    destruct reg; cbn [decode_misa_handler] in Hagree; try discriminate.
    destruct r; cbn [decode_misa_handler] in Hagree; try discriminate.
    inversion Hagree; subst.
    cbn [registers_and_ram_reads with_plain_ram_reads with_registers_and_bus
         reject_effects].
    rewrite Hmisa. reflexivity.
  - exact decode_misa_run_sail.
Qed.


Local Lemma mul_quiescent_irq_xread s r :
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

Local Lemma mul_quiescent_irq_preserves_initial h s :
  R_opimm_initial h s -> R_opimm_initial h (quiescent_irq_state s).
Proof.
  intros [Hp Hx Hc Hinh Hcy Hir Ha Ht Hl].
  constructor.
  - unfold R_pc, sail_pc, quiescent_irq_state in *.
    now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - intro r. rewrite mul_quiescent_irq_xread. apply Hx.
  - unfold R_counters, quiescent_irq_state in *.
    now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold R_counter_inhibit, quiescent_irq_state in *.
    now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state;
      now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state;
      now rewrite !SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state;
      now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state;
      now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
  - unfold quiescent_irq_state;
      now rewrite SailIrqUpdate.update_mip_state_lookup_other by reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Concrete bare macro for the same MUL word.                          *)
(* ------------------------------------------------------------------ *)

Definition mul_fixture_hart := addi_fixture_hart.
Definition mul_fixture_sail := addi_fixture_sail.

Definition mul_fixture_ram : RamState :=
  load_bytes_at entry (map (Z_to_bv 8) [0xb3; 0x81; 0x20; 0x02]) empty_ram.

Lemma mul_fixture_word_matches :
  ram_word32 mul_fixture_ram entry = mul_decode_fixture_word.
Proof. vm_compute. reflexivity. Qed.

Lemma mul_fixture_initial : R_opimm_initial mul_fixture_hart mul_fixture_sail.
Proof. exact addi_fixture_matches. Qed.

Lemma mul_fixture_quiescent : sail_irqs_quiescent mul_fixture_sail.
Proof. exact addi_fixture_quiescent. Qed.

Definition mul_sampled_sail : ST.regstate :=
  sample_retirement_state (quiescent_irq_state mul_fixture_sail).

Definition observe_mul_fetch
    (r : ST.FetchResult) (_ : ST.regstate * RamState) tr :=
  match r with
  | ST.F_Base bits =>
      Some (bv_unsigned bits, forallb sail_event_not_register_write tr, fetch_reads tr)
  | _ => None
  end.

Example mul_fetch_observation :
  observe_run observe_mul_fetch
    (run_sail 1024 (registers_and_ram_reads 0x80000000 0x1000)
      (Sail.fetch tt) (mul_sampled_sail, mul_fixture_ram)) =
    Some (bv_unsigned mul_decode_fixture_word, true, [(0x80000000, 4%N)]).
Proof. vm_compute. reflexivity. Qed.

Lemma mul_fixture_fetch :
  exists tr,
    sail_run (registers_and_ram_reads 0x80000000 0x1000)
      (Sail.fetch tt) (mul_sampled_sail, mul_fixture_ram)
      (ST.F_Base mul_decode_fixture_word) (mul_sampled_sail, mul_fixture_ram) tr /\
    fetch_reads tr = [(0x80000000, 4%N)].
Proof.
  pose proof mul_fetch_observation as Ho.
  apply observe_run_success in Ho as (res & sr' & tr & Heval & Hobs).
  destruct res as [|bits| |]; try discriminate Hobs.
  injection Hobs as Hbits Hreads_only Hreads.
  assert (Hb : bits = mul_decode_fixture_word).
  { apply bv_eq. exact Hbits. }
  subst bits.
  pose proof (run_sail_sound _ _ _ _ _ _ _ Heval) as Hrun.
  pose proof (register_ram_read_trace_preserves_state 0x80000000 0x1000
    _ _ _ _ _ _ Hrun Hreads_only) as Hsame.
  subst sr'. exists tr. now split.
Qed.

Definition mul_fixture_decoded : DecodedMul :=
  DMul MdMUL mul_decode_fixture_op (Z_to_bv 5 1) (Z_to_bv 5 2).

Definition mul_fixture_rd : reg_id := Z_to_bv 5 3.

Lemma mul_fixture_decoded_ok : mul_decoded_ok mul_fixture_decoded.
Proof. cbn [mul_decoded_ok vm_mulop mul_decode_fixture_op]. reflexivity. Qed.

Lemma mul_fixture_vm_decode :
  decode32 mul_decode_fixture_word =
    Some (I_MulDiv MdMUL mul_fixture_rd (Z_to_bv 5 1) (Z_to_bv 5 2)).
Proof.
  apply (vm_decode_mul mul_decode_fixture_op MdMUL
    (Z_to_bv 5 1) (Z_to_bv 5 2) mul_fixture_rd).
  cbn [vm_mulop mul_decode_fixture_op]. reflexivity.
Qed.

Lemma mul_fixture_misa_sampled :
  ST.register_lookup (ST.R_bitvector_64 ST.misa) mul_sampled_sail =
    mul_decode_fixture_misa.
Proof. vm_compute. reflexivity. Qed.

Theorem mul_fixture_actual_macro_agrees `{FloatOps} :
  exists ic s' tr,
    let h' := retire_mul mul_fixture_hart mul_fixture_decoded mul_fixture_rd
      (hart_tlb mul_fixture_hart) ic 4 in
    hart_seq_macro_step vm_cfg empty_irq_lines (Z_to_bv 64 0)
      (ram_bus_step 0x80000000 0x1000) mul_fixture_hart mul_fixture_ram
      (fetch32_txns mul_fixture_ram entry) h' mul_fixture_ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads 0x80000000 0x1000 reject_effects))
      0 false (fun _ => true) mul_fixture_sail mul_fixture_ram false s' mul_fixture_ram tr /\
    bus_txns_step (ram_bus_step 0x80000000 0x1000)
      (ram_reads 0x80000000 0x1000 tr) mul_fixture_ram mul_fixture_ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg mul_fixture_sail) 1.
Proof.
  set (s_irq := quiescent_irq_state mul_fixture_sail).
  assert (Hinit : R_opimm_initial mul_fixture_hart mul_fixture_sail).
  { exact mul_fixture_initial. }
  destruct (mul_quiescent_irq_preserves_initial _ _ Hinit) as
    [Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help].
  destruct mul_fixture_quiescent as [Hmip Hmie Hmsip Hsig Htm Hstce].
  destruct (SailIrqUpdate.update_mip_no_irq reject_effects mul_fixture_sail
    Hmip Hmsip Hsig Htm Hstce) as [tu Hu].
  pose proof (register_run_embeds_into_ram_reads 0x80000000 0x1000
    mul_fixture_ram _ _ _ _ _ _ Hu) as Hu'.
  set (s0 := sample_retirement_state s_irq).
  set (p := ST.register_lookup sail_priv_reg s0).
  assert (Hmie0 : ST.register_lookup SailIrqUpdate.r_mie s0 =
    SailIrqUpdate.sail_zero64).
  { unfold s0, s_irq, mul_fixture_sail, quiescent_irq_state.
    now rewrite sample_retirement_lookup_other,
      SailIrqUpdate.update_mip_state_lookup_other by reflexivity. }
  destruct (SailIrqUpdate.dispatchInterrupt_quiescent_machine_runs
    0x80000000 0x1000 s0 mul_fixture_ram p Hmie0) as [ti Hi].
  destruct (SailIrqUpdate.prevent_reentrance_breakpoint_runs_ram
    0x80000000 0x1000 s0 mul_fixture_ram p) as [te He].
  destruct mul_fixture_fetch as [tf [Hf _]].
  assert (Hperm0 : fetch_permission vm_cfg (hart_csr mul_fixture_hart)
    (hart_priv mul_fixture_hart) entry).
  { split; [reflexivity|discriminate]. }
  assert (Hperm1 : fetch_permission vm_cfg (hart_csr mul_fixture_hart)
    (hart_priv mul_fixture_hart) (bv_add_Z entry 2)).
  { split; [reflexivity|discriminate]. }
  assert (Halign : bv_bit (hart_pc mul_fixture_hart) 0 = false).
  { vm_compute. reflexivity. }
  assert (Hnon : is_compressed (ram_half mul_fixture_ram (hart_pc mul_fixture_hart)) = false).
  { vm_compute. reflexivity. }
  assert (Hbare : translation_active (hart_csr mul_fixture_hart)
    (effective_priv (hart_csr mul_fixture_hart) (hart_priv mul_fixture_hart) AccFetch) = false).
  { vm_compute. reflexivity. }
  assert (Hr0 : range_contains 0x80000000 0x1000 (hart_pc mul_fixture_hart) W2 = true).
  { vm_compute. reflexivity. }
  assert (Hr1 : range_contains 0x80000000 0x1000 (bv_add_Z (hart_pc mul_fixture_hart) 2) W2 = true).
  { vm_compute. reflexivity. }
  destruct (fetch32_bare_ram vm_cfg mul_fixture_hart mul_fixture_ram
    0x80000000 0x1000 Halign Hnon Hbare Hperm0 Hperm1 Hr0 Hr1) as (ic & Hfvm & Hb).
  assert (Hpc_entry : hart_pc mul_fixture_hart = entry) by (vm_compute; reflexivity).
  rewrite Hpc_entry in Hfvm.
  rewrite mul_fixture_word_matches in Hfvm.
  rewrite mul_fixture_vm_decode in Hfvm.
  change (fetch_instr vm_cfg mul_fixture_hart (fetch32_txns mul_fixture_ram entry)
    (FetchOk 4 mul_decode_fixture_word
      (Some (vm_mul_instr mul_fixture_decoded mul_fixture_rd))
      (hart_tlb mul_fixture_hart) ic)) in Hfvm.
  pose proof (mul_decode_fixture_run_any_state 0x80000000 0x1000
    mul_fixture_ram s0 mul_fixture_misa_sampled) as Hdecode.
  destruct (mul_macro_from_matching_fetch vm_cfg empty_irq_lines (Z_to_bv 64 0)
    mul_fixture_hart mul_fixture_sail s_irq 0x80000000 0x1000 mul_fixture_ram 0 false
    mul_decode_fixture_word mul_fixture_decoded mul_fixture_rd
    (fetch32_txns mul_fixture_ram entry) (hart_tlb mul_fixture_hart) ic false
    tu ti te tf mul_decode_fixture_trace
    Hpc Hx Hc Hinh Hcy Hir Hactive Hnone Help eq_refl eq_refl eq_refl
    Hfvm Hb mul_fixture_decoded_ok Hu' Hdecode Hi He Hf)
    as (s' & tr & Hhart & Hsail & Hreads & Hp' & Hx' & Hc' & Hmtime).
  exists ic, s', tr. cbv zeta.
  exact (conj Hhart (conj Hsail (conj Hreads (conj Hp' (conj Hx' (conj Hc' Hmtime)))))).
Qed.
