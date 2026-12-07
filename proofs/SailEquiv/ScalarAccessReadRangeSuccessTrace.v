(** * Successful scalar read derivations contain only successful RAM loads *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_read_chunks_success_trace sbuf checks reads bytes :
  scalar_read_chunks sbuf checks reads (inl bytes) ->
  Forall scalar_ram_load_store_success reads.
Proof.
  intro Hchunks.
  remember (inl bytes) as result eqn:Hresult in Hchunks.
  revert bytes Hresult.
  induction Hchunks as [| pa w rest | pa w rest | pa w rest value txns result Hnext IH];
    intros expected Hresult; try discriminate.
  - constructor.
  - destruct result as [tail|fault]; cbn in Hresult; [|discriminate].
    constructor.
    + split; [exact I|]. exists value. reflexivity.
    + exact (IH tail eq_refl).
Qed.

(** Any successful direct source read range consists only of successful walks
    and successful physical load chunks. *)
Theorem scalar_direct_read_ranges_success_trace cfg cs priv sbuf tlb ranges txns bytes tlb' :
  scalar_read_ranges translate_addr_direct cfg cs priv sbuf tlb ranges txns
    (LoadOk bytes tlb') ->
  Forall scalar_ram_load_store_success txns.
Proof.
  intro Hrange.
  remember (LoadOk bytes tlb') as result eqn:Hresult in Hrange.
  revert bytes tlb' Hresult.
  induction Hrange as
    [tlb
    | tlb va len rest walk exc Hwalk
    | tlb va len rest walk pa tlb_data Hwalk Hpma
    | tlb va len rest walk pa tlb_data attrs reads fault Hwalk Hpma Hmode Hchunks
    | tlb va len rest walk pa tlb_data attrs reads loaded tail result
      Hwalk Hpma Hmode Hchunks Htail IH];
    intros expected final_tlb Hresult; try discriminate.
  - constructor.
  - destruct result as [later tlb_later|exc fault tlb_fault]; cbn in Hresult; [|discriminate].
    apply Forall_app. split.
    + exact (scalar_direct_success_translation_load_store_trace
        cfg cs tlb priv AccLoad va walk pa tlb_data Hwalk).
    + apply Forall_app. split.
      * exact (scalar_read_chunks_success_trace _ _ _ _ Hchunks).
      * exact (IH later tlb_later eq_refl).
Qed.
