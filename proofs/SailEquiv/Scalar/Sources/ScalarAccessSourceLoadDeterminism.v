(** * Determinism of RAM-served direct scalar LOADs for both access plans *)
From Stdlib Require Import List.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart PMP.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceFetchReadPrefix
  ScalarAccessSourceTranslationDeterminism ScalarAccessSourceReadRangesFullDeterminism
  ScalarAccessSourceReadRangesReadOnly.

Import ListNotations.

Local Lemma scalar_direct_load_chunk_head cfg cs priv sbuf tlb va w txns outcome :
  load_chunk_using translate_addr_direct cfg cs priv sbuf tlb va w txns outcome ->
  exists walk result suffix,
    translate_addr_direct cfg cs tlb priv AccLoad va walk result /\
    txns = walk ++ suffix /\
    match result with
    | TransFault exc => suffix = [] /\ outcome = LoadFault exc va tlb
    | TransOk pa tlb' =>
      match if pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa w AccLoad
            then pma_check_access cfg pa w AccLoad false false else None with
      | None => suffix = [] /\ outcome = LoadFault ExcLoadAccessFault va tlb'
      | Some attrs => exists reply,
          suffix = [(BusLoad pa w RData, reply)] /\
          outcome = match reply with
                    | BusFault => LoadFault ExcLoadAccessFault va tlb'
                    | BusOk value =>
                      let raw := word_to_le_bytes w value in
                      LoadOk (match pma_mem_type attrs with
                              | MainMemory => sbuf_overlay_bytes sbuf pa raw
                              | IOMemory => raw
                              end) tlb'
                    end
      end
    end.
Proof.
  intro Hchunk.
  inversion Hchunk as [walk exc Hwalk
    | walk pa tlb' eff Hwalk Hdeny
    | walk pa tlb' attrs value eff Hwalk Hpmp Hpma Hkind raw forwarded
    | walk pa tlb' attrs value eff Hwalk Hpmp Hpma Hkind Hempty
    | walk pa tlb' attrs eff Hwalk Hpmp Hpma Hguard]; subst; cbn beta iota zeta in *.
  - exists txns, (TransFault exc), []. rewrite app_nil_r. repeat split; assumption || reflexivity.
  - exists txns, (TransOk pa tlb'), []. rewrite app_nil_r.
    split; [exact Hwalk|]. split; [reflexivity|].
    unfold eff in Hdeny. destruct Hdeny as [Hdeny|Hdeny].
    + rewrite Hdeny. now split.
    + destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa w AccLoad);
        rewrite ?Hdeny; now split.
  - exists walk, (TransOk pa tlb'), [(BusLoad pa w RData, BusOk value)].
    split; [exact Hwalk|]. split; [reflexivity|].
    unfold eff in Hpmp. rewrite Hpmp, Hpma. exists (BusOk value). now rewrite Hkind.
  - exists walk, (TransOk pa tlb'), [(BusLoad pa w RData, BusOk value)].
    split; [exact Hwalk|]. split; [reflexivity|].
    unfold eff in Hpmp. rewrite Hpmp, Hpma. exists (BusOk value). now rewrite Hkind.
  - exists walk, (TransOk pa tlb'), [(BusLoad pa w RData, BusFault)].
    split; [exact Hwalk|]. split; [reflexivity|].
    unfold eff in Hpmp. rewrite Hpmp, Hpma. now exists BusFault.
Qed.

Local Lemma scalar_direct_load_chunk_only_loads cfg cs priv sbuf tlb va w txns outcome :
  load_chunk_using translate_addr_direct cfg cs priv sbuf tlb va w txns outcome ->
  Forall ram_load_transaction txns.
Proof.
  inversion 1; subst; try (apply Forall_app; split; [|repeat constructor]);
    eapply scalar_source_translation_only_loads; eassumption.
Qed.

Local Lemma scalar_direct_load_chunk_ram_deterministic base size ram cfg cs priv sbuf tlb va w
    txns1 txns2 outcome1 outcome2 :
  load_chunk_using translate_addr_direct cfg cs priv sbuf tlb va w txns1 outcome1 ->
  load_chunk_using translate_addr_direct cfg cs priv sbuf tlb va w txns2 outcome2 ->
  bus_txns_step (ram_bus_step base size) txns1 ram ram ->
  bus_txns_step (ram_bus_step base size) txns2 ram ram ->
  txns1 = txns2 /\ outcome1 = outcome2.
Proof.
  intros Hleft Hright Hbus1 Hbus2.
  destruct (scalar_direct_load_chunk_head _ _ _ _ _ _ _ _ _ Hleft)
    as (walk1 & result1 & suffix1 & Hwalk1 & -> & Hview1).
  destruct (scalar_direct_load_chunk_head _ _ _ _ _ _ _ _ _ Hright)
    as (walk2 & result2 & suffix2 & Hwalk2 & -> & Hview2).
  destruct (scalar_ram_read_prefix _ _ walk1 suffix1 ram ram
    (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Hwalk1) Hbus1) as (Hwalk_bus1 & Hsuffix1).
  destruct (scalar_ram_read_prefix _ _ walk2 suffix2 ram ram
    (scalar_source_translation_only_loads _ _ _ _ _ _ _ _ Hwalk2) Hbus2) as (Hwalk_bus2 & Hsuffix2).
  destruct (scalar_source_direct_translation_ram_deterministic base size ram cfg cs tlb priv AccLoad va
    walk1 result1 walk2 result2 Hwalk1 Hwalk2 Hwalk_bus1 Hwalk_bus2) as (-> & ->).
  destruct result2 as [pa tlb'|exc].
  2: { destruct Hview1 as [-> ->]. destruct Hview2 as [-> ->]. now split. }
  destruct (if pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa w AccLoad
            then pma_check_access cfg pa w AccLoad false false else None) as [attrs|].
  2: { destruct Hview1 as [-> ->]. destruct Hview2 as [-> ->]. now split. }
  destruct Hview1 as (reply1 & -> & ->).
  destruct Hview2 as (reply2 & -> & ->).
  destruct (scalar_ram_load_trace_head base size pa w RData ram reply1 [] ram Hsuffix1) as (Hreply1 & _).
  destruct (scalar_ram_load_trace_head base size pa w RData ram reply2 [] ram Hsuffix2) as (Hreply2 & _).
  now rewrite Hreply1, Hreply2.
Qed.

Local Lemma scalar_direct_load_chunks_head cfg cs priv sbuf tlb va w chunks txns outcome :
  load_chunks_using translate_addr_direct cfg cs priv sbuf tlb ((va, w) :: chunks) txns outcome ->
  exists head result tail,
    load_chunk_using translate_addr_direct cfg cs priv sbuf tlb va w head result /\
    txns = head ++ tail /\
    match result with
    | LoadFault exc target tlb' => tail = [] /\ outcome = LoadFault exc target tlb'
    | LoadOk bytes tlb' => exists next,
        load_chunks_using translate_addr_direct cfg cs priv sbuf tlb' chunks tail next /\
        outcome = match next with
                  | LoadOk later tlb'' => LoadOk (bytes ++ later) tlb''
                  | LoadFault exc target tlb'' => LoadFault exc target tlb''
                  end
    end.
Proof.
  intro Hchunks.
  inversion Hchunks as [|cache address width rest head exc target cache' Hhead
    |cache address width rest head tail bytes cache' next Hhead Htail result]; subst.
  - exists txns, (LoadFault exc target cache'), []. rewrite app_nil_r.
    exact (conj Hhead (conj eq_refl (conj eq_refl eq_refl))).
  - exists head, (LoadOk bytes cache'), tail.
    split; [exact Hhead|]. split; [reflexivity|]. now exists next.
Qed.

Local Lemma scalar_direct_load_chunks_ram_deterministic base size ram cfg cs priv sbuf tlb chunks
    txns1 txns2 outcome1 outcome2 :
  load_chunks_using translate_addr_direct cfg cs priv sbuf tlb chunks txns1 outcome1 ->
  load_chunks_using translate_addr_direct cfg cs priv sbuf tlb chunks txns2 outcome2 ->
  bus_txns_step (ram_bus_step base size) txns1 ram ram ->
  bus_txns_step (ram_bus_step base size) txns2 ram ram ->
  txns1 = txns2 /\ outcome1 = outcome2.
Proof.
  revert tlb txns1 txns2 outcome1 outcome2.
  induction chunks as [|[va w] chunks IH]; intros tlb txns1 txns2 outcome1 outcome2
    Hleft Hright Hbus1 Hbus2.
  - inversion Hleft; inversion Hright; subst. now split.
  - destruct (scalar_direct_load_chunks_head _ _ _ _ _ _ _ _ _ _ Hleft)
      as (head1 & result1 & tail1 & Hhead1 & -> & Hview1).
    destruct (scalar_direct_load_chunks_head _ _ _ _ _ _ _ _ _ _ Hright)
      as (head2 & result2 & tail2 & Hhead2 & -> & Hview2).
    destruct (scalar_ram_read_prefix _ _ head1 tail1 ram ram
      (scalar_direct_load_chunk_only_loads _ _ _ _ _ _ _ _ _ Hhead1) Hbus1) as (Hhead_bus1 & Htail_bus1).
    destruct (scalar_ram_read_prefix _ _ head2 tail2 ram ram
      (scalar_direct_load_chunk_only_loads _ _ _ _ _ _ _ _ _ Hhead2) Hbus2) as (Hhead_bus2 & Htail_bus2).
    destruct (scalar_direct_load_chunk_ram_deterministic base size ram cfg cs priv sbuf tlb va w
      head1 head2 result1 result2 Hhead1 Hhead2 Hhead_bus1 Hhead_bus2) as (-> & ->).
    destruct result2 as [bytes tlb'|exc target tlb'].
    2: { destruct Hview1 as [-> ->]. destruct Hview2 as [-> ->]. now split. }
    destruct Hview1 as (next1 & Htail1 & ->).
    destruct Hview2 as (next2 & Htail2 & ->).
    destruct (IH tlb' tail1 tail2 next1 next2 Htail1 Htail2 Htail_bus1 Htail_bus2) as (-> & ->).
    now split.
Qed.

Local Lemma scalar_direct_load_chunks_only_loads cfg cs priv sbuf tlb chunks txns outcome :
  load_chunks_using translate_addr_direct cfg cs priv sbuf tlb chunks txns outcome ->
  Forall ram_load_transaction txns.
Proof.
  induction 1.
  - constructor.
  - eapply scalar_direct_load_chunk_only_loads; eassumption.
  - apply Forall_app. split; [eapply scalar_direct_load_chunk_only_loads; eassumption|assumption].
Qed.

Theorem scalar_direct_load_ram_preserves base size cfg cs priv sbuf tlb va w txns outcome before after :
  load_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w txns outcome ->
  bus_txns_step (ram_bus_step base size) txns before after ->
  after = before.
Proof.
  unfold load_scalar_using.
  destruct (cfg_sail_scalar_access cfg && negb (is_aligned va w))%bool.
  - apply scalar_direct_read_ranges_ram_preserves.
  - intros Hchunks Hbus.
    pose proof (scalar_direct_load_chunks_only_loads _ _ _ _ _ _ _ _ Hchunks) as Hloads.
    destruct (scalar_ram_read_prefix base size txns [] before after Hloads
      ltac:(now rewrite app_nil_r)) as (_ & Hempty).
    now inversion Hempty.
Qed.

Theorem scalar_direct_load_ram_outcome_deterministic base size ram cfg cs priv sbuf tlb va w
    txns1 txns2 outcome1 outcome2 after1 after2 :
  load_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w txns1 outcome1 ->
  load_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w txns2 outcome2 ->
  bus_txns_step (ram_bus_step base size) txns1 ram after1 ->
  bus_txns_step (ram_bus_step base size) txns2 ram after2 ->
  txns1 = txns2 /\ outcome1 = outcome2 /\ after1 = ram /\ after2 = ram.
Proof.
  intros Hleft Hright Hbus1 Hbus2.
  pose proof (scalar_direct_load_ram_preserves _ _ _ _ _ _ _ _ _ _ _ _ _ Hleft Hbus1) as Hafter1.
  pose proof (scalar_direct_load_ram_preserves _ _ _ _ _ _ _ _ _ _ _ _ _ Hright Hbus2) as Hafter2.
  subst after1 after2.
  assert (Hsame : txns1 = txns2 /\ outcome1 = outcome2).
  { revert Hleft Hright Hbus1 Hbus2.
    unfold load_scalar_using.
    destruct (cfg_sail_scalar_access cfg && negb (is_aligned va w))%bool.
    - apply scalar_direct_read_ranges_ram_outcome_deterministic.
    - apply scalar_direct_load_chunks_ram_deterministic. }
  exact (conj (proj1 Hsame) (conj (proj2 Hsame) (conj eq_refl eq_refl))).
Qed.
