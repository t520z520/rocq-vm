(** Recover the served translation of an aligned LOAD from its RAM read. *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVMProofs.SailEquiv Require Import MemComposition RamChunks ScalarAccessSourceFetchReadPrefix.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_source_load_empty_buffer_overlay pa bytes :
  sbuf_overlay_bytes [] pa bytes = bytes.
Proof. revert pa. induction bytes; intros; cbn; now rewrite ?IHbytes. Qed.

Theorem scalar_source_aligned_load_served_translation
    cfg cs priv tlb va w txns bytes tlb' ram :
  is_aligned va w = true ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb
    va w txns (LoadOk bytes tlb') ->
  bus_txns_step (ram_bus_step 0x80000000 0x80000000) txns ram ram ->
  exists pa walk value,
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') /\
    bus_txns_step (ram_bus_step 0x80000000 0x80000000) walk ram ram /\
    pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa w AccLoad = true /\
    range_contains 0x80000000 0x80000000 pa w = true /\
    txns = walk ++ [(BusLoad pa w RData, BusOk value)] /\
    bytes = mem_read_bytes ram pa (width_bytes w).
Proof.
  intros Haligned Hload Hbus.
  assert (Hrem : Z.rem (bv_unsigned va) (width_bytes_Z w) = 0).
  { rewrite Z.rem_mod_nonneg.
    - unfold is_aligned in Haligned. exact (bool_decide_eq_true_1 _ Haligned).
    - pose proof (bv_unsigned_in_range 64 va). lia.
    - destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  unfold load_scalar_using in Hload.
  rewrite Haligned, andb_false_r, (split_access_chunks_aligned va w Hrem) in Hload.
  inversion Hload as [|? ? ? ? ? ? ? ? ?|? ? ? ? ? ? ? ? result Hchunk Htail];
    subst; try discriminate.
  inversion Htail; subst.
  all: unfold final_res in *.
  repeat match goal with
    | H : LoadOk _ _ = LoadOk _ _ |- _ => inversion H; clear H; subst
    end.
  inversion Hchunk; subst; try discriminate.
  all: repeat rewrite app_nil_r in *.
  all: match goal with
    | Hresult : LoadOk _ _ = LoadOk _ _ |- _ =>
        inversion Hresult; subst
    | _ => idtac
    end.
  all: match goal with
    | Htrans : translate_addr_direct _ _ _ _ AccLoad _ ?walk
        (TransOk ?pa ?data_tlb),
      Hbus : bus_txns_step _ (?walk ++ ?data) ?ram ?ram |- _ =>
        pose proof (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Htrans)
          as Hloads;
        destruct (scalar_ram_read_prefix 0x80000000 0x80000000
          walk data ram ram Hloads Hbus) as [Hwalk Hdata]
    end.
  all: inversion Hdata as [|? ? ? ? ? ? Hsingle Hnil]; subst.
  all: match goal with
    | Htrans : translate_addr_direct _ _ _ _ AccLoad _ ?walk
        (TransOk ?pa ?data_tlb),
      Hread : ram_bus_step 0x80000000 0x80000000 (BusLoad ?pa _ RData)
        _ (BusOk ?value) _ |- _ =>
        exists pa, walk, value;
        inversion Hread; subst; repeat split; try assumption
    end.
  all: try unfold fwd_bs.
  all: rewrite ?scalar_source_load_empty_buffer_overlay.
  all: try unfold raw_bs.
  all: try solve [assumption | reflexivity].
  all: rewrite bytes_word_roundtrip by apply length_mem_read_bytes.
  all: reflexivity.
Qed.

