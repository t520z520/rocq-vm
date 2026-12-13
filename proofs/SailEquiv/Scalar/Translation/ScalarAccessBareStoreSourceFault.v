(** * Recover a PMP or PMA denial from an aligned Bare STORE access fault *)
From Stdlib Require Import List Bool.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVMProofs.SailEquiv Require Import MemComposition ScalarAccessAlignedSource.

Import ListNotations.

Local Lemma scalar_bare_store_translation_result cfg cs tlb priv va txns result :
  translation_active cs (effective_priv cs priv AccStore) = false ->
  translate_addr_direct cfg cs tlb priv AccStore va txns result ->
  result = TransOk va tlb.
Proof.
  intros Hbare Htranslate.
  inversion Htranslate; subst; try reflexivity.
  all: lazymatch goal with
    | Hactive : translation_active _ _ = true |- _ =>
      change (translation_active cs (effective_priv cs priv AccStore) = true) in Hactive;
      rewrite Hbare in Hactive; discriminate Hactive
    end.
Qed.

Theorem scalar_aligned_bare_store_access_fault_is_protection cfg cs priv sbuf tlb va w bs
    fault_va sbuf' tlb' :
  let eff := effective_priv cs priv AccStore in
  is_aligned va w = true ->
  translation_active cs eff = false ->
  store_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w bs []
    (StoreFault ExcStoreAccessFault fault_va sbuf' tlb') ->
  fault_va = va /\ sbuf' = sbuf /\ tlb' = tlb /\
  (pmp_check (csr_pmp cs) eff va w AccStore = false \/
   pma_check_access cfg va w AccStore false false = None).
Proof.
  intros eff Halign Hbare Hstore. unfold eff in *.
  unfold store_scalar_using in Hstore.
  rewrite Halign, andb_false_r, split_access_chunks_aligned in Hstore by
    now apply ScalarAccessAlignedSource.scalar_aligned_remainder.
  inversion Hstore; subst.
  - match goal with
    | Hchunk : store_chunk_using _ _ _ _ _ _ _ _ _ [] (StoreFault _ _ _ _) |- _ =>
      inversion Hchunk; subst
    end.
    + lazymatch goal with
      | Htrans : context[TransFault _] |- _ =>
        pose proof (scalar_bare_store_translation_result _ _ _ _ _ _ _ Hbare Htrans) as Hresult;
        discriminate Hresult
      end.
    + lazymatch goal with
      | Htrans : context[TransOk _ _] |- _ =>
        pose proof (scalar_bare_store_translation_result _ _ _ _ _ _ _ Hbare Htrans) as Hresult;
        inversion Hresult; subst
      end.
      repeat split; assumption || reflexivity.
    + match goal with
      | Hnil : (_ ++ [_]) = [] |- _ => apply app_eq_nil in Hnil as [_ Hbad]; discriminate Hbad
      | Hnil : [] = (_ ++ [_]) |- _ => symmetry in Hnil; apply app_eq_nil in Hnil as [_ Hbad]; discriminate Hbad
      end.
  - match goal with
    | Hrest : store_chunks_using _ _ _ _ _ _ [] _ _ (StoreFault _ _ _ _) |- _ =>
      inversion Hrest
    end.
Qed.
