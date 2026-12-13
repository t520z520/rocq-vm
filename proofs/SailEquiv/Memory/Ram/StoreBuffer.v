From Stdlib Require Import List.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart FloatOps.

Import ListNotations.

(* A nonempty RAM payload cannot finish the chunk with an empty buffer.
   The transaction list of this rule is only the translation trace. *)
Lemma ram_store_chunk_buffers cfg cs priv tlb va w b bs txns pa tlb' attrs :
  translate_addr cfg cs tlb priv AccStore va txns (TransOk pa tlb') ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa w AccStore = true ->
  pma_check_access cfg pa w AccStore false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  exists e rest,
    store_chunk cfg cs priv [] tlb va w (b :: bs) txns
      (StoreOk (e :: rest) tlb').
Proof.
  intros Htrans Hpmp Hpma Hram.
  eexists _, _.
  exact (StoreChunk_RamOk translate_addr cfg cs priv [] tlb va w (b :: bs)
    txns pa tlb' attrs Htrans Hpmp Hpma Hram).
Qed.

(* This is a closure of the actual Step_SbufDrain rule, not a bus-slave
   execution: the caller still has to prove that these transactions succeed. *)
Section Drain.
  Context `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64).

  Definition drain_txn (e : StoreBufEntry) : BusTxn :=
    (BusStore (sb_addr e) W1 (zext64 (sb_byte e)), BusOk (Z_to_bv 64 0)).

  Inductive singleton_bus_trace : HartState -> list BusTxn -> HartState -> Prop :=
  | SingletonBusDone h : singleton_bus_trace h [] h
  | SingletonBusNext h t ts h1 h2 :
      hart_step cfg irqs mtime h (HBus [t]) h1 ->
      singleton_bus_trace h1 ts h2 ->
      singleton_bus_trace h (t :: ts) h2.

  Lemma drain_buffer h :
    singleton_bus_trace h (map drain_txn (hart_sbuf h)) (set_sbuf h []).
  Proof.
    remember (hart_sbuf h) as es eqn:He.
    revert h He.
    induction es as [|e es IH]; intros h He.
    - destruct h; simpl in He; subst; constructor.
    - simpl. eapply SingletonBusNext.
      + unfold drain_txn. apply Step_SbufDrain. symmetry. exact He.
      + change (singleton_bus_trace (set_sbuf h es) (map drain_txn es)
                  (set_sbuf (set_sbuf h es) [])).
        apply IH. reflexivity.
  Qed.
End Drain.
