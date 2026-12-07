(** * Determinism of successful source scalar read range lists *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceReadDeterminism
  ScalarAccessSourceTranslationDeterminism
  ScalarAccessSourceRamTrace ScalarAccessSourceFetchReadPrefix
  ScalarAccessReadRangeSuccessTrace ScalarAccessMisalignedRam.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_read_chunks_trace_is_load_trace sbuf checks reads bytes :
  scalar_read_chunks sbuf checks reads (inl bytes) -> Forall ram_load_transaction reads.
Proof.
  intro Hchunks.
  remember (inl bytes) as result eqn:Hresult in Hchunks.
  revert bytes Hresult.
  induction Hchunks as [|pa w rest|pa w rest|pa w rest value txns result Hnext IH];
    intros expected Hresult; try discriminate.
  - constructor.
  - destruct result as [tail|fault]; cbn in Hresult; [|discriminate].
    constructor; [exact I|exact (IH tail eq_refl)].
Qed.

Local Lemma scalar_bus_append_inv {S} (bus : BusSlaveRel S) xs ys s0 s2 :
  bus_txns_step bus (xs ++ ys) s0 s2 ->
  exists mid, bus_txns_step bus xs s0 mid /\ bus_txns_step bus ys mid s2.
Proof.
  revert ys s0 s2. induction xs as [|[req resp] xs IH]; intros ys s0 s2 Hbus.
  - exists s0. split; [constructor|exact Hbus].
  - cbn in Hbus. inversion Hbus as [|req' resp' rest s0' s1 s2' Hstep Htail]; subst.
    destruct (IH ys s1 s2 Htail) as (mid & Hleft & Hright).
    exists mid. split; [econstructor; eassumption|exact Hright].
Qed.

Local Lemma scalar_ram_load_trace_preserves_state base size txns ram final :
  Forall ram_load_transaction txns ->
  bus_txns_step (ram_bus_step base size) txns ram final -> final = ram.
Proof.
  intros Hloads Hbus.
  destruct (scalar_ram_read_prefix base size txns [] ram final Hloads
    ltac:(rewrite app_nil_r; exact Hbus)) as (_ & Hnil).
  inversion Hnil. reflexivity.
Qed.

(** Successful reads of any fixed range list have unique bytes and final TLB
    when both served transaction traces execute against the same RAM. *)
Theorem scalar_direct_read_ranges_ram_deterministic base size ram cfg cs priv sbuf tlb ranges
    txns1 txns2 bytes1 bytes2 tlb1 tlb2 :
  scalar_read_ranges translate_addr_direct cfg cs priv sbuf tlb ranges txns1
    (LoadOk bytes1 tlb1) ->
  scalar_read_ranges translate_addr_direct cfg cs priv sbuf tlb ranges txns2
    (LoadOk bytes2 tlb2) ->
  bus_txns_step (ram_bus_step base size) txns1 ram ram ->
  bus_txns_step (ram_bus_step base size) txns2 ram ram ->
  txns1 = txns2 /\ bytes1 = bytes2 /\ tlb1 = tlb2.
Proof.
  intro Hleft.
  remember (LoadOk bytes1 tlb1) as out1 eqn:Eleft in Hleft.
  revert bytes1 tlb1 Eleft txns2 bytes2 tlb2.
  induction Hleft as
    [tlb0
    |tlb0 va len rest trace exc Hwalk
    |tlb0 va len rest trace pa tlb' Hwalk Hpma
    |tlb0 va len rest trace pa tlb' attrs reads fault Hwalk Hpma Hmode Hchunks
    |tlb0 va len rest trace1 pa tlb' attrs trace2 loaded trace3 result
       Hwalk Hpma Hmode Hchunks Htail IH];
    intros bytes1 tlb1 Eleft txns2 bytes2 tlb2 Hright Hbus1 Hbus2; try discriminate.
  - inversion Hright; subst. cbn in Eleft. inversion Eleft. repeat split; reflexivity.
  - inversion Hright; subst.
    destruct result as [tailbytes tailtlb|exc fault tailtlb]; cbn in Eleft; try discriminate.
    pose proof (scalar_read_chunks_trace_is_load_trace sbuf
      (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa len attrs)
      trace2 loaded Hchunks) as Hchunk_success.
    pose proof (scalar_source_translation_only_loads cfg cs tlb0 priv AccLoad va trace1
      (TransOk pa tlb') Hwalk) as Hwalk_success.
    destruct (scalar_bus_append_inv (ram_bus_step base size) trace1 (trace2 ++ trace3) ram ram
      Hbus1) as (after_walk & Hwalkbus & Hrestbus).
    assert (Hafter_walk : after_walk = ram) by
      (exact (scalar_ram_load_trace_preserves_state base size trace1 ram after_walk
        Hwalk_success Hwalkbus)).
    subst after_walk.
    destruct (scalar_bus_append_inv (ram_bus_step base size) trace2 trace3 ram ram
      Hrestbus) as (after_head & Hreadbus & Htailbus).
    assert (Hafter_head : after_head = ram) by
      (exact (scalar_ram_load_trace_preserves_state base size trace2 ram after_head
        Hchunk_success Hreadbus)).
    subst after_head.
    (* Repeat the same decomposition for the other served derivation. *)
    pose proof (scalar_read_chunks_trace_is_load_trace sbuf
      (scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa0 len attrs0)
      ts2 bytes H8) as Hchunk_success0.
    pose proof (scalar_source_translation_only_loads cfg cs tlb0 priv AccLoad va ts1
      (TransOk pa0 tlb'0) H3) as Hwalk_success0.
    destruct (scalar_bus_append_inv (ram_bus_step base size) ts1 (ts2 ++ ts3) ram ram
      Hbus2) as (after_walk0 & Hwalkbus0 & Hrestbus0).
    assert (Hafter_walk0 : after_walk0 = ram) by
      (exact (scalar_ram_load_trace_preserves_state base size ts1 ram after_walk0
        Hwalk_success0 Hwalkbus0)).
    subst after_walk0.
    destruct (scalar_bus_append_inv (ram_bus_step base size) ts2 ts3 ram ram
      Hrestbus0) as (after_head0 & Hreadbus0 & Htailbus0).
    assert (Hafter_head0 : after_head0 = ram) by
      (exact (scalar_ram_load_trace_preserves_state base size ts2 ram after_head0
        Hchunk_success0 Hreadbus0)).
    subst after_head0.
    destruct (scalar_source_direct_translation_ram_deterministic base size ram cfg cs tlb0 priv
      AccLoad va trace1 (TransOk pa tlb') ts1 (TransOk pa0 tlb'0)
      Hwalk H3 Hwalkbus Hwalkbus0) as (Hwalk_eq0 & Hresult_eq).
    inversion Hresult_eq; subst pa0 tlb'0.
    rewrite Hpma in H5. inversion H5; subst attrs0.
    destruct (scalar_source_successful_read_fragment_ram_deterministic base size ram cfg cs tlb0 priv
      sbuf va len trace1 ts1 pa pa tlb' tlb' attrs trace2 ts2 loaded bytes
      Hwalk H3 Hwalkbus Hwalkbus0 Hpma Hpma Hmode Hchunks H8 Hreadbus Hreadbus0)
      as (Hwalk_eq & Hpa_eq & Htlb_eq & Hreads_eq & Hloaded_eq).
    subst ts1 ts2 bytes.
    destruct result0 as [later tlb_later|exc fault tlb_later]; cbn in H2; try discriminate.
    inversion H2; subst bytes2 tlb2.
    destruct (IH tailbytes tailtlb eq_refl ts3 later tlb_later H9 Htailbus Htailbus0)
      as (Htrace_tail & Hbytes_tail & Htlb_tail).
    cbn in Eleft. inversion Eleft; subst bytes1 tlb1.
    split; [now rewrite Htrace_tail|].
    split; [now rewrite Hbytes_tail|exact Htlb_tail].
Qed.

(** Ordinary misaligned scalar LOADs use the fixed virtual range plan. *)
Theorem scalar_load_scalar_using_misaligned_ram_deterministic
    base size ram cfg cs priv sbuf tlb va w txns1 txns2 bytes1 bytes2 tlb1 tlb2 :
  cfg_sail_scalar_access cfg = true ->
  is_aligned va w = false ->
  load_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w txns1
    (LoadOk bytes1 tlb1) ->
  load_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w txns2
    (LoadOk bytes2 tlb2) ->
  bus_txns_step (ram_bus_step base size) txns1 ram ram ->
  bus_txns_step (ram_bus_step base size) txns2 ram ram ->
  txns1 = txns2 /\ bytes1 = bytes2 /\ tlb1 = tlb2.
Proof.
  intros Hpolicy Hmisaligned Hload1 Hload2 Hbus1 Hbus2.
  pose proof (proj1 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv sbuf
    tlb va w txns1 (LoadOk bytes1 tlb1) Hpolicy Hmisaligned) Hload1) as Hranges1.
  pose proof (proj1 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv sbuf
    tlb va w txns2 (LoadOk bytes2 tlb2) Hpolicy Hmisaligned) Hload2) as Hranges2.
  eapply scalar_direct_read_ranges_ram_deterministic; eassumption.
Qed.
