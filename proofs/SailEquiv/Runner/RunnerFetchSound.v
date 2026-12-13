(** * Relating runner instruction fetch to the source fetch rules *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart Decode.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RamChunks RunnerSystemSchedule
  RunnerSv39WalkSound RunnerTranslationSound.

Import ListNotations.
Open Scope Z_scope.

Definition runner_fetch_reads_match (board : VirtBoardConfig) (master : BusMaster) : Prop :=
  forall (pa : paddr) exec sys resp exec',
    runner_state_agrees exec sys ->
    exec_bus_route board master (BusLoad pa W2 RFetch) exec = (resp, exec') ->
    exists sys', bus_route_step board master (BusLoad pa W2 RFetch) sys resp sys' /\
      runner_state_agrees exec' sys'.

(** The runner reads memory on each fetch and leaves its I-cache unchanged.
    The relational bus rule inserts the bytes it read in the I-cache. *)
Inductive runner_half_fetch_agrees : HalfFetchRes -> HalfFetchRes -> Prop :=
| RunnerHalfOk word tlb runner_ic source_ic :
    runner_half_fetch_agrees (HalfOk word tlb runner_ic) (HalfOk word tlb source_ic)
| RunnerHalfFault exc va tlb :
    runner_half_fetch_agrees (HalfFault exc va tlb) (HalfFault exc va tlb).

Inductive runner_fetch_agrees : FetchResult -> FetchResult -> Prop :=
| RunnerFetchOk len raw instr tlb runner_ic source_ic :
    runner_fetch_agrees (FetchOk len raw instr tlb runner_ic) (FetchOk len raw instr tlb source_ic)
| RunnerFetchFault exc va tlb :
    runner_fetch_agrees (FetchFault exc va tlb) (FetchFault exc va tlb).

Theorem exec_fetch_half_sound board cfg master cs tlb runner_ic source_ic priv va
    exec sys out exec' :
  runner_ptw_reads_match board master ->
  runner_fetch_reads_match board master ->
  runner_state_agrees exec sys ->
  exec_fetch_half board cfg master cs tlb runner_ic priv va exec = (out, exec') ->
  exists txns sys' source_out,
    fetch_half_using (runner_translation_policy board) cfg cs tlb source_ic priv va txns source_out /\
    runner_half_fetch_agrees out source_out /\
    bus_txns_step (bus_route_step board master) txns sys sys' /\
    runner_state_agrees exec' sys'.
Proof.
  intros Hptw Hfetch Hrel Hrun.
  unfold exec_fetch_half in Hrun.
  destruct (exec_translate board cfg master cs tlb priv AccFetch va exec) as [tr mid_exec]
    eqn:Htranslate.
  destruct (exec_translate_sound board cfg master cs tlb priv AccFetch va
    exec sys tr mid_exec Hptw Hrel Htranslate) as (walk & mid_sys & Htrans & Hwalk & Hmid).
  destruct tr as [pa tlb1|exc].
  2: { injection Hrun as <- <-.
       exists walk, mid_sys, (HalfFault exc va tlb). split.
       - now apply FetchHalf_TransFault.
       - split; [constructor|auto]. }
  destruct (pmp_check (csr_pmp cs) priv pa W2 AccFetch) eqn:Hpmp.
  2: { cbn [negb] in Hrun. injection Hrun as <- <-.
       exists walk, mid_sys, (HalfFault ExcInstrAccessFault va tlb1). split.
       - eapply FetchHalf_PmpPmaFault; [exact Htrans|now left].
       - split; [constructor|auto]. }
  cbn [negb] in Hrun.
  destruct (pma_check_access cfg pa W2 AccFetch false false) as [attrs|] eqn:Hpma.
  2: { injection Hrun as <- <-.
       exists walk, mid_sys, (HalfFault ExcInstrAccessFault va tlb1). split.
       - eapply FetchHalf_PmpPmaFault; [exact Htrans|now right].
       - split; [constructor|auto]. }
  assert (Hallowed : pma_check_access cfg pa W2 AccFetch false false <> None) by congruence.
  destruct (exec_bus_route board master (BusLoad pa W2 RFetch) mid_exec) as [resp next_exec]
    eqn:Hroute.
  destruct (Hfetch pa mid_exec mid_sys resp next_exec Hmid Hroute) as (next_sys & Hbus & Hnext).
  assert (Htrace : bus_txns_step (bus_route_step board master)
    (walk ++ [(BusLoad pa W2 RFetch, resp)]) sys next_sys).
  { eapply bus_txns_step_append; [exact Hwalk | econstructor; [exact Hbus|constructor]]. }
  destruct resp as [word|]; injection Hrun as <- <-.
  - exists (walk ++ [(BusLoad pa W2 RFetch, BusOk word)]), next_sys,
      (HalfOk (bv_extract 0 16 word) tlb1 (icache_insert_half source_ic pa (bv_extract 0 16 word))).
    split; [now apply FetchHalf_BusOk | split; [constructor|auto]].
  - exists (walk ++ [(BusLoad pa W2 RFetch, BusFault)]), next_sys,
      (HalfFault ExcInstrAccessFault va tlb1).
    split; [now apply FetchHalf_BusFault | split; [constructor|auto]].
Qed.

Theorem exec_fetch_instr_sound board cfg master h exec sys out exec' :
  runner_ptw_reads_match board master ->
  runner_fetch_reads_match board master ->
  runner_state_agrees exec sys ->
  exec_fetch_instr board cfg master h exec = (out, exec') ->
  exists txns sys' source_out,
    fetch_instr_using (runner_translation_policy board) cfg h txns source_out /\
    runner_fetch_agrees out source_out /\
    bus_txns_step (bus_route_step board master) txns sys sys' /\
    runner_state_agrees exec' sys'.
Proof.
  intros Hptw Hfetch Hrel Hrun. unfold exec_fetch_instr in Hrun.
  destruct (bv_bit (hart_pc h) 0) eqn:Halign.
  { injection Hrun as <- <-.
    exists [], sys, (FetchFault ExcInstrAddrMisaligned (hart_pc h) (hart_tlb h)).
    split; [now apply Fetch_Misaligned | split; [constructor | split; [constructor|exact Hrel]]]. }
  destruct (exec_fetch_half board cfg master (hart_csr h) (hart_tlb h) (hart_icache h)
    (hart_priv h) (hart_pc h) exec) as [low mid_exec] eqn:Hlow.
  destruct (exec_fetch_half_sound board cfg master (hart_csr h) (hart_tlb h)
    (hart_icache h) (hart_icache h) (hart_priv h) (hart_pc h)
    exec sys low mid_exec Hptw Hfetch Hrel Hlow)
    as (low_txns & mid_sys & low_source & Hlow_step & Hlow_out & Hlow_bus & Hmid).
  revert Hrun Hlow_step. destruct Hlow_out as [lo tlb1 runner_ic source_ic | exc va tlb1];
    intros Hrun Hlow_step.
  2: { injection Hrun as <- <-. exists low_txns, mid_sys, (FetchFault exc va tlb1).
       split; [now apply Fetch_LoFault | split; [constructor|auto]]. }
  destruct (is_compressed lo) eqn:Hcompressed.
  { injection Hrun as <- <-.
    exists low_txns, mid_sys, (FetchOk 2 (zext32 lo) (decode16 lo) tlb1 source_ic).
    split; [now apply Fetch_Compressed | split; [constructor|auto]]. }
  destruct (exec_fetch_half board cfg master (hart_csr h) tlb1 runner_ic
    (hart_priv h) (bv_add_Z (hart_pc h) 2) mid_exec) as [high next_exec] eqn:Hhigh.
  destruct (exec_fetch_half_sound board cfg master (hart_csr h) tlb1 runner_ic source_ic
    (hart_priv h) (bv_add_Z (hart_pc h) 2) mid_exec mid_sys high next_exec Hptw Hfetch Hmid Hhigh)
    as (high_txns & next_sys & high_source & Hhigh_step & Hhigh_out & Hhigh_bus & Hnext).
  assert (Htrace : bus_txns_step (bus_route_step board master)
    (low_txns ++ high_txns) sys next_sys) by (eapply bus_txns_step_append; eassumption).
  revert Hrun Hhigh_step. destruct Hhigh_out as [hi tlb2 runner_ic2 source_ic2 | exc va tlb2];
    intros Hrun Hhigh_step; injection Hrun as <- <-.
  - set (word := bv_concat 32 hi lo).
    exists (low_txns ++ high_txns), next_sys, (FetchOk 4 word (decode32 word) tlb2 source_ic2).
    split; [eapply Fetch_32Ok; eassumption | split; [constructor|auto]].
  - exists (low_txns ++ high_txns), next_sys, (FetchFault exc va tlb2).
    split; [eapply Fetch_HiFault; eassumption | split; [constructor|auto]].
Qed.
