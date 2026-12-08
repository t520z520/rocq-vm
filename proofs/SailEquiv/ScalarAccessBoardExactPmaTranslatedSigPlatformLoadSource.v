(** * Exact source requests of a translated aligned SIG platform register load *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus MemComposition
  BoardMmioTrace RamChunks ScalarAccessAlignedSource ScalarAccessAlignedPmpDenial.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Definition scalar_sig_platform_load_pa : paddr := Z_to_bv 64 (sail_sig_base + 4).
Definition scalar_sig_platform_load_value : word64 := Z_to_bv 64 0.
Definition scalar_sig_platform_load_txn : BusTxn :=
  (BusLoad scalar_sig_platform_load_pa W4 RData, BusOk scalar_sig_platform_load_value).

Local Lemma scalar_sig_platform_load_route sys :
  bus (BusLoad scalar_sig_platform_load_pa W4 RData) sys
    (BusOk scalar_sig_platform_load_value) sys.
Proof. destruct sys. eapply Route_SailSig; reflexivity. Qed.

Theorem scalar_exact_board_translated_aligned_sig_platform_load_source va cs priv tlb tlb' walk sys sys' :
  let pa := scalar_sig_platform_load_pa in
  let allowed := pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa W4 AccLoad in
  let suffix := if allowed then [scalar_sig_platform_load_txn] else [] in
  let result := if allowed then LoadOk (word_to_le_bytes W4 scalar_sig_platform_load_value) tlb'
                else LoadFault ExcLoadAccessFault va tlb' in
  is_aligned va W4 = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys' ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va W4 (walk ++ suffix) result /\
  bus_txns_step bus (walk ++ suffix) sys sys' /\
  board_mmio_trace board suffix = suffix.
Proof.
  intros pa allowed suffix result Halign Htranslate Hwalk.
  pose proof (ScalarAccessAlignedSource.scalar_aligned_remainder va W4 Halign) as Hrem.
  pose proof (split_access_chunks_aligned va W4 Hrem) as Hsplit.
  unfold suffix, result. destruct allowed eqn:Hallow.
  - split.
    2: { split; [|reflexivity].
         eapply bus_txns_step_append; [exact Hwalk|].
         econstructor; [exact (scalar_sig_platform_load_route sys') | constructor]. }
    unfold load_scalar_using. rewrite Halign, andb_false_r, Hsplit.
    rewrite <- (app_nil_r (walk ++ [scalar_sig_platform_load_txn])),
      <- (app_nil_r (word_to_le_bytes W4 scalar_sig_platform_load_value)).
    eapply LoadChunks_Step with
      (txns1 := walk ++ [scalar_sig_platform_load_txn]) (txns2 := [])
      (bs1 := word_to_le_bytes W4 scalar_sig_platform_load_value)
      (tlb1 := tlb') (res2 := LoadOk [] tlb').
    + eapply LoadChunk_IoOk with (txns := walk) (pa := pa)
        (attrs := pma_mmio_attrs) (rdata := scalar_sig_platform_load_value).
      * exact Htranslate.
      * exact Hallow.
      * reflexivity.
      * reflexivity.
      * reflexivity.
    + constructor.
  - rewrite app_nil_r. split; [|exact (conj Hwalk eq_refl)].
    exact (scalar_aligned_load_pmp_denied_source translate_addr_direct cfg cs priv [] tlb tlb'
      va pa W4 walk Halign Htranslate Hallow).
Qed.
