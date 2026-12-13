(** On fixed RAM, one successful translation determines the physical address
    and TLB for every served trace of the same access. *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import RamChunks ScalarAccessSourceTranslationDeterminism.

Open Scope Z_scope.

Definition scalar_source_served_translation_above
    base size ram cfg cs tlb priv access va pa tlb' : Prop :=
  exists walk,
    translate_addr_direct cfg cs tlb priv access va walk (TransOk pa tlb') /\
    bus_txns_step (ram_bus_step base size) walk ram ram /\
    base <= bv_unsigned pa.

Lemma scalar_source_served_translation_witness_unique
    base size ram cfg cs tlb priv access va pa tlb' pa2 tlb2 walk :
  scalar_source_served_translation_above base size ram cfg cs tlb priv access va pa tlb' ->
  translate_addr_direct cfg cs tlb priv access va walk (TransOk pa2 tlb2) ->
  bus_txns_step (ram_bus_step base size) walk ram ram ->
  pa = pa2 /\ tlb' = tlb2.
Proof.
  intros (walk1 & Hfirst & Hbus1 & _) Hsecond Hbus2.
  destruct (scalar_source_direct_translation_ram_deterministic
    base size ram cfg cs tlb priv access va walk1 (TransOk pa tlb')
    walk (TransOk pa2 tlb2) Hfirst Hsecond Hbus1 Hbus2) as [_ Heq].
  now inversion Heq.
Qed.

Lemma scalar_source_served_translation_witness_bound
    base size ram cfg cs tlb priv access va pa tlb' :
  (exists pa1 tlb1,
    scalar_source_served_translation_above base size ram cfg cs tlb priv access va pa1 tlb1) ->
  forall walk, translate_addr_direct cfg cs tlb priv access va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step base size) walk ram ram -> base <= bv_unsigned pa.
Proof.
  intros (pa1 & tlb1 & Hwitness) walk Htranslate Hwalk.
  pose proof (scalar_source_served_translation_witness_unique
    base size ram cfg cs tlb priv access va pa1 tlb1 pa tlb' walk
    Hwitness Htranslate Hwalk) as [<- _].
  destruct Hwitness as (_ & _ & _ & Hbound). exact Hbound.
Qed.
