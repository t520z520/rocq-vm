(** * Relating runner legacy scalar loads to the source chunk rules *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RamChunks RunnerSystemSchedule
  RunnerSv39WalkSound RunnerTranslationSound RunnerSailBoardBusSound.

Import ListNotations.
Open Scope Z_scope.

Definition runner_data_reads_match (board : VirtBoardConfig) (master : BusMaster) : Prop :=
  forall (pa : paddr) (w : AccessWidth) exec sys resp exec',
    runner_state_agrees exec sys ->
    exec_bus_route board master (BusLoad pa w RData) exec = (resp, exec') ->
    exists sys', bus_route_step board master (BusLoad pa w RData) sys resp sys' /\
      runner_state_agrees exec' sys'.

(** The source chunk relation admits forwarding from a nonempty buffer for
    RAM. For IO it requires the buffer to have been drained before the load. *)
Definition runner_load_buffer_compatible cfg (sbuf : list StoreBufEntry) : Prop :=
  forall pa w attrs,
    pma_check_access cfg pa w AccLoad false false = Some attrs ->
    pma_mem_type attrs = IOMemory ->
    sbuf = [].

Lemma runner_empty_load_buffer_compatible cfg :
  runner_load_buffer_compatible cfg [].
Proof. intros pa w attrs Hpma Hio. reflexivity. Qed.

Theorem exec_load_chunks_sound board cfg master cs priv sbuf tlb chunks
    exec sys out sbuf' exec' :
  runner_ptw_reads_match board master ->
  runner_data_reads_match board master ->
  runner_load_buffer_compatible cfg sbuf ->
  runner_state_agrees exec sys ->
  exec_load_chunks board cfg master cs priv sbuf tlb chunks exec = (out, sbuf', exec') ->
  exists txns sys',
    load_chunks_using (runner_translation_policy board) cfg cs priv sbuf tlb chunks txns out /\
    bus_txns_step (bus_route_step board master) txns sys sys' /\
    runner_state_agrees exec' sys' /\
    sbuf' = sbuf.
Proof.
  intros Hptw Hloads Hcompat. revert tlb exec sys out sbuf' exec'.
  induction chunks as [|[va w] rest IH]; intros tlb exec sys out sbuf' exec' Hrelated Hrun.
  { cbn [exec_load_chunks] in Hrun. injection Hrun as <- <- <-.
    exists [], sys. split; [constructor | split; [constructor | auto]]. }
  cbn [exec_load_chunks] in Hrun.
  destruct (exec_translate board cfg master cs tlb priv AccLoad va exec)
    as [tr walk_exec] eqn:Hwalk_exec.
  destruct (exec_translate_sound board cfg master cs tlb priv AccLoad va exec sys
    tr walk_exec Hptw Hrelated Hwalk_exec) as (walk & walk_sys & Htrans & Hwalk & Hwalk_related).
  destruct tr as [pa tlb1|exc].
  2: { injection Hrun as <- <- <-.
       exists walk, walk_sys. split; [|auto].
       apply LoadChunks_Fault. now apply LoadChunk_TransFault. }
  destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa w AccLoad) eqn:Hpmp.
  2: { cbn [negb] in Hrun. injection Hrun as <- <- <-.
       exists walk, walk_sys. split; [|auto].
       apply LoadChunks_Fault. eapply LoadChunk_PmpPmaFault; [exact Htrans | now left]. }
  cbn [negb] in Hrun.
  destruct (pma_check_access cfg pa w AccLoad false false) as [attrs|] eqn:Hpma.
  2: { injection Hrun as <- <- <-.
       exists walk, walk_sys. split; [|auto].
       apply LoadChunks_Fault. eapply LoadChunk_PmpPmaFault; [exact Htrans | now right]. }
  assert (Hready :
    (match pma_mem_type attrs with
     | MainMemory => (sbuf, walk_exec)
     | IOMemory => ([], exec_drain_sbuf board master sbuf walk_exec)
     end) = (sbuf, walk_exec)).
  { destruct (pma_mem_type attrs) eqn:Htype; [reflexivity|].
    now rewrite (Hcompat pa w attrs Hpma Htype). }
  rewrite Hready in Hrun. cbn beta iota zeta in Hrun.
  destruct (exec_bus_route board master (BusLoad pa w RData) walk_exec)
    as [resp data_exec] eqn:Hroute.
  destruct (Hloads pa w walk_exec walk_sys resp data_exec Hwalk_related Hroute)
    as (data_sys & Hread & Hdata_related).
  assert (Hdata : bus_txns_step (bus_route_step board master)
    (walk ++ [(BusLoad pa w RData, resp)]) sys data_sys).
  { eapply bus_txns_step_append; [exact Hwalk | econstructor; [exact Hread | constructor]]. }
  destruct resp as [word|].
  2: { injection Hrun as <- <- <-.
       exists (walk ++ [(BusLoad pa w RData, BusFault)]), data_sys. split; [|auto].
       apply LoadChunks_Fault. eapply LoadChunk_BusFault; [exact Htrans | exact Hpmp | exact Hpma |].
       destruct (pma_mem_type attrs) eqn:Htype; [now left | right; now apply (Hcompat pa w attrs)]. }
  set (bytes := match pma_mem_type attrs with
                | MainMemory => sbuf_overlay_bytes sbuf pa (word_to_le_bytes w word)
                | IOMemory => word_to_le_bytes w word
                end) in *.
  assert (Hchunk : load_chunk_using (runner_translation_policy board) cfg cs priv sbuf tlb va w
    (walk ++ [(BusLoad pa w RData, BusOk word)]) (LoadOk bytes tlb1)).
  { unfold bytes. destruct (pma_mem_type attrs) eqn:Htype.
    - eapply LoadChunk_RamOk; eassumption.
    - eapply LoadChunk_IoOk; [exact Htrans | exact Hpmp | exact Hpma | exact Htype |].
      now apply (Hcompat pa w attrs). }
  destruct (exec_load_chunks board cfg master cs priv sbuf tlb1 rest data_exec)
    as [[tail tail_sbuf] tail_exec] eqn:Htail.
  destruct (IH tlb1 data_exec data_sys tail tail_sbuf tail_exec Hdata_related Htail)
    as (tail_txns & tail_sys & Htail_step & Htail_bus & Htail_related & Htail_sbuf).
  destruct tail as [tail_bytes tlb2|exc fva tlb2].
  all: injection Hrun as <- <- <-;
    exists ((walk ++ [(BusLoad pa w RData, BusOk word)]) ++ tail_txns), tail_sys.
  all: split.
  1,3: exact (LoadChunks_Step _ _ _ _ _ tlb va w rest _ _ bytes tlb1 _ Hchunk Htail_step).
  all: split; [eapply bus_txns_step_append; eassumption | auto].
Qed.

Corollary exec_load_scalar_legacy_sound board cfg master cs priv sbuf tlb va w
    exec sys out sbuf' exec' :
  (cfg_sail_scalar_access cfg && negb (is_aligned va w)) = false ->
  runner_ptw_reads_match board master ->
  runner_data_reads_match board master ->
  runner_load_buffer_compatible cfg sbuf ->
  runner_state_agrees exec sys ->
  exec_load_scalar board cfg master cs priv sbuf tlb va w exec = (out, sbuf', exec') ->
  exists txns sys',
    load_scalar_using (runner_translation_policy board) cfg cs priv sbuf tlb va w txns out /\
    bus_txns_step (bus_route_step board master) txns sys sys' /\
    runner_state_agrees exec' sys' /\
    sbuf' = sbuf.
Proof.
  intros Hlegacy Hptw Hloads Hcompat Hrelated Hrun.
  unfold exec_load_scalar in Hrun. unfold load_scalar_using.
  rewrite Hlegacy in Hrun |- *. eapply exec_load_chunks_sound; eassumption.
Qed.

Lemma runner_sail_board_data_reads_match ram_size master :
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_data_reads_match (sail_rva20s64_board_config ram_size) master.
Proof.
  intros Hrange pa w exec sys resp exec' Hrelated Hrun.
  eapply runner_sail_board_load_route_sound; eassumption.
Qed.

Lemma runner_sail_board_ptw_reads_match ram_size master :
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_ptw_reads_match (sail_rva20s64_board_config ram_size) master.
Proof.
  intros Hrange pa exec sys resp exec' Hrelated Hrun.
  eapply runner_sail_board_load_route_sound; eassumption.
Qed.

Corollary exec_sail_board_load_scalar_legacy_sound ram_size cfg master cs priv sbuf tlb va w
    exec sys out sbuf' exec' :
  let board := sail_rva20s64_board_config ram_size in
  0x80000000 + ram_size <= bv_modulus 64 ->
  (cfg_sail_scalar_access cfg && negb (is_aligned va w)) = false ->
  runner_load_buffer_compatible cfg sbuf ->
  runner_state_agrees exec sys ->
  exec_load_scalar board cfg master cs priv sbuf tlb va w exec = (out, sbuf', exec') ->
  exists txns sys',
    load_scalar_using translate_addr_direct cfg cs priv sbuf tlb va w txns out /\
    bus_txns_step (bus_route_step board master) txns sys sys' /\
    runner_state_agrees exec' sys' /\
    sbuf' = sbuf.
Proof.
  intros board Hrange Hlegacy Hcompat Hrelated Hrun.
  exact (exec_load_scalar_legacy_sound board cfg master cs priv sbuf tlb va w
    exec sys out sbuf' exec' Hlegacy
    (runner_sail_board_ptw_reads_match ram_size master Hrange)
    (runner_sail_board_data_reads_match ram_size master Hrange) Hcompat Hrelated Hrun).
Qed.
