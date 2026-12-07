(** * Determinism of every direct write-range outcome served by RAM *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceTranslationDeterminism
  ScalarAccessSourceFetchReadPrefix ScalarAccessSourceRamWriteDeterminism
  ScalarAccessSourceIoWriteDeterminism.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_direct_write_ranges_head_view cfg cs priv sbuf tlb va len rest bytes txns outcome :
  scalar_write_ranges translate_addr_direct cfg cs priv sbuf tlb ((va, len) :: rest) bytes txns outcome ->
  exists walk result suffix,
    translate_addr_direct cfg cs tlb priv AccStore va walk result /\
    txns = walk ++ suffix /\
    match result with
    | TransFault exc => suffix = [] /\ outcome = StoreFault exc va sbuf tlb
    | TransOk pa tlb' =>
      match pma_check_range cfg pa (Z.of_nat len) AccStore false false with
      | None => suffix = [] /\ outcome = StoreFault ExcStoreAccessFault va sbuf tlb'
      | Some attrs =>
        let checks := scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len attrs in
        match scalar_first_denied checks with
        | Some fault => suffix = [] /\
            outcome = StoreFault ExcStoreAccessFault (scalar_fault_address va pa fault) sbuf tlb'
        | None =>
            exists writes tail fault sbuf',
              suffix = writes ++ tail /\
              scalar_write_range attrs checks sbuf pa len bytes writes (fault, sbuf') /\
              match fault with
              | Some failed => tail = [] /\
                  outcome = StoreFault ExcStoreAccessFault (scalar_fault_address va pa failed) sbuf' tlb'
              | None =>
                  let commit := scalar_commit_fragment rest sbuf' in
                  exists tail_txns,
                    tail = fst commit ++ tail_txns /\
                    scalar_write_ranges translate_addr_direct cfg cs priv (snd commit) tlb'
                      rest (skipn len bytes) tail_txns outcome
              end
        end
      end
    end.
Proof.
  intro Hrange.
  inversion Hrange as [buffer cache data
    | buffer cache address width tail data walk exc Hwalk
    | buffer cache address width tail data walk pa tlb' Hwalk Hpma
    | buffer cache address width tail data walk pa tlb' attrs fault Hwalk Hpma checks Hdenied
    | buffer cache address width tail data walk pa tlb' attrs writes fault sbuf'
        Hwalk Hpma checks Hallowed Hwrite
    | buffer cache address width tail data walk pa tlb' attrs writes sbuf' remaining result
        Hwalk Hpma checks Hallowed Hwrite committed Hnext]; subst; cbn beta iota zeta in *.
  - exists txns, (TransFault exc), [].
    split; [exact Hwalk|]. rewrite app_nil_r. repeat split; reflexivity.
  - exists txns, (TransOk pa tlb'), [].
    split; [exact Hwalk|]. rewrite app_nil_r. split; [reflexivity|].
    rewrite Hpma. exact (conj eq_refl eq_refl).
  - exists txns, (TransOk pa tlb'), [].
    split; [exact Hwalk|]. rewrite app_nil_r. split; [reflexivity|].
    rewrite Hpma. unfold checks in Hdenied. rewrite Hdenied. exact (conj eq_refl eq_refl).
  - exists walk, (TransOk pa tlb'), writes.
    split; [exact Hwalk|]. split; [reflexivity|]. rewrite Hpma. unfold checks in Hallowed. rewrite Hallowed.
    exists writes, [], (Some fault), sbuf'. rewrite app_nil_r.
    exact (conj eq_refl (conj Hwrite (conj eq_refl eq_refl))).
  - set (drain := fst (scalar_commit_fragment rest sbuf')).
    exists walk, (TransOk pa tlb'), (writes ++ drain ++ remaining).
    split; [exact Hwalk|]. split; [reflexivity|]. rewrite Hpma. unfold checks in Hallowed. rewrite Hallowed.
    exists writes, (drain ++ remaining), None, sbuf'.
    split; [reflexivity|]. split; [exact Hwrite|].
    exists remaining. exact (conj eq_refl Hnext).
Qed.

Theorem scalar_direct_write_ranges_ram_outcome_deterministic base size cfg cs priv sbuf tlb ranges bytes
    txns1 txns2 outcome1 outcome2 before after1 after2 :
  scalar_write_ranges translate_addr_direct cfg cs priv sbuf tlb ranges bytes txns1 outcome1 ->
  scalar_write_ranges translate_addr_direct cfg cs priv sbuf tlb ranges bytes txns2 outcome2 ->
  bus_txns_step (ram_bus_step base size) txns1 before after1 ->
  bus_txns_step (ram_bus_step base size) txns2 before after2 ->
  txns1 = txns2 /\ outcome1 = outcome2 /\ after1 = after2.
Proof.
  revert sbuf tlb bytes txns1 txns2 outcome1 outcome2 before after1 after2.
  induction ranges as [|[va len] rest IH]; intros sbuf tlb bytes txns1 txns2 outcome1 outcome2
    before after1 after2 Hleft Hright Hbus1 Hbus2.
  - inversion Hleft; inversion Hright; subst.
    split; [reflexivity|]. split; [reflexivity|].
    exact (scalar_ram_bus_txns_deterministic _ _ _ _ _ _ Hbus1 Hbus2).
  - destruct (scalar_direct_write_ranges_head_view cfg cs priv sbuf tlb va len rest bytes txns1 outcome1 Hleft)
      as (walk1 & result1 & suffix1 & Hwalk1 & Htxns1 & Hview1).
    destruct (scalar_direct_write_ranges_head_view cfg cs priv sbuf tlb va len rest bytes txns2 outcome2 Hright)
      as (walk2 & result2 & suffix2 & Hwalk2 & Htxns2 & Hview2).
    subst txns1 txns2.
    pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccStore va walk1 result1 Hwalk1)
      as Hload1.
    pose proof (scalar_source_translation_only_loads cfg cs tlb priv AccStore va walk2 result2 Hwalk2)
      as Hload2.
    destruct (scalar_ram_read_prefix base size walk1 suffix1 before after1 Hload1 Hbus1)
      as (Hwalk_bus1 & Hsuffix_bus1).
    destruct (scalar_ram_read_prefix base size walk2 suffix2 before after2 Hload2 Hbus2)
      as (Hwalk_bus2 & Hsuffix_bus2).
    destruct (scalar_source_direct_translation_ram_deterministic base size before cfg cs tlb priv AccStore va
      walk1 result1 walk2 result2 Hwalk1 Hwalk2 Hwalk_bus1 Hwalk_bus2) as (Hwalk & Hresult).
    subst walk2 result2.
    destruct result1 as [pa tlb'|exc].
    2: { destruct Hview1 as [-> ->]. destruct Hview2 as [-> ->].
         split; [reflexivity|]. split; [reflexivity|].
         exact (scalar_ram_bus_txns_deterministic _ _ _ _ _ _ Hbus1 Hbus2). }
    destruct (pma_check_range cfg pa (Z.of_nat len) AccStore false false) as [attrs|] eqn:Hpma.
    2: { destruct Hview1 as [-> ->]. destruct Hview2 as [-> ->].
         split; [reflexivity|]. split; [reflexivity|].
         exact (scalar_ram_bus_txns_deterministic _ _ _ _ _ _ Hbus1 Hbus2). }
    cbn beta iota zeta in Hview1, Hview2.
    set (checks := scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len attrs) in *.
    destruct (scalar_first_denied checks) as [denied|] eqn:Hallowed.
    { destruct Hview1 as [-> ->]. destruct Hview2 as [-> ->].
      split; [reflexivity|]. split; [reflexivity|].
      exact (scalar_ram_bus_txns_deterministic _ _ _ _ _ _ Hbus1 Hbus2). }
    destruct Hview1 as (writes1 & tail1 & fault1 & sbuf1 & -> & Hwrite1 & Htail1).
    destruct Hview2 as (writes2 & tail2 & fault2 & sbuf2 & -> & Hwrite2 & Htail2).
    destruct (scalar_ram_write_trace_split _ _ _ _ _ _ Hsuffix_bus1)
      as (mid1 & Hwrites1 & Htail_bus1).
    destruct (scalar_ram_write_trace_split _ _ _ _ _ _ Hsuffix_bus2)
      as (mid2 & Hwrites2 & Htail_bus2).
    destruct (scalar_write_range_ram_deterministic base size attrs checks sbuf pa len bytes
      writes1 writes2 (fault1, sbuf1) (fault2, sbuf2) before mid1 mid2
      Hwrite1 Hwrite2 Hwrites1 Hwrites2) as (Hwrites & Hresult & Hmid).
    subst writes2 mid2. inversion Hresult; subst fault2 sbuf2.
    destruct fault1 as [failed|].
    { destruct Htail1 as [-> ->]. destruct Htail2 as [-> ->].
      split; [reflexivity|]. split; [reflexivity|].
      exact (scalar_ram_bus_txns_deterministic _ _ _ _ _ _ Hbus1 Hbus2). }
    set (commit := scalar_commit_fragment rest sbuf1) in *.
    destruct Htail1 as (rest1 & -> & Hrest1).
    destruct Htail2 as (rest2 & -> & Hrest2).
    destruct (scalar_ram_write_trace_split _ _ _ _ _ _ Htail_bus1)
      as (next1 & Hcommit1 & Hrest_bus1).
    destruct (scalar_ram_write_trace_split _ _ _ _ _ _ Htail_bus2)
      as (next2 & Hcommit2 & Hrest_bus2).
    pose proof (scalar_ram_bus_txns_deterministic _ _ _ _ _ _ Hcommit1 Hcommit2) as Hsame_memory.
    subst next2.
    destruct (IH (snd commit) tlb' (skipn len bytes) rest1 rest2 outcome1 outcome2
      next1 after1 after2 Hrest1 Hrest2 Hrest_bus1 Hrest_bus2)
      as (Hrest & Houtcome & Hfinal).
    subst rest2 outcome2 after2. repeat split; reflexivity.
Qed.
