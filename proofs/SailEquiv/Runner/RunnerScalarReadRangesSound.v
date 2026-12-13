(** * Relating runner scalar range loads to the source split-read rules *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RamChunks RunnerSystemSchedule RunnerSv39WalkSound
  RunnerTranslationSound RunnerFetchSound RunnerLoadChunksSound RunnerHartLoadSound.

Import ListNotations.
Open Scope Z_scope.

Theorem exec_scalar_read_chunks_sound board master sbuf chunks exec sys out exec' :
  runner_data_reads_match board master ->
  runner_state_agrees exec sys ->
  exec_scalar_read_chunks board master sbuf chunks exec = (out, exec') ->
  exists txns sys',
    scalar_read_chunks sbuf chunks txns out /\
    bus_txns_step (bus_route_step board master) txns sys sys' /\
    runner_state_agrees exec' sys'.
Proof.
  intro Hreads. revert exec sys out exec'.
  induction chunks as [|[[pa w] granted] rest IH]; intros exec sys out exec' Hrelated Hrun.
  { cbn [exec_scalar_read_chunks] in Hrun. injection Hrun as <- <-.
    exists [], sys. split; [constructor | split; [constructor | exact Hrelated]]. }
  destruct granted.
  2: { cbn [exec_scalar_read_chunks] in Hrun. injection Hrun as <- <-.
       exists [], sys. split; [constructor | split; [constructor | exact Hrelated]]. }
  cbn [exec_scalar_read_chunks] in Hrun.
  destruct (exec_bus_route board master (BusLoad pa w RData) exec)
    as [resp mid_exec] eqn:Hroute.
  destruct (Hreads pa w exec sys resp mid_exec Hrelated Hroute)
    as (mid_sys & Hbus & Hmid).
  destruct resp as [word|].
  2: { injection Hrun as <- <-.
       exists [(BusLoad pa w RData, BusFault)], mid_sys.
       split; [constructor | split; [econstructor; [exact Hbus | constructor] | exact Hmid]]. }
  destruct (exec_scalar_read_chunks board master sbuf rest mid_exec)
    as [tail tail_exec] eqn:Htail.
  destruct (IH mid_exec mid_sys tail tail_exec Hmid Htail)
    as (tail_txns & tail_sys & Htail_step & Htail_bus & Htail_related).
  destruct tail as [bytes|fault].
  all: injection Hrun as <- <-;
    exists ((BusLoad pa w RData, BusOk word) :: tail_txns), tail_sys.
  all: split; [exact (ScalarReadNext sbuf pa w rest word tail_txns _ Htail_step) |].
  all: split; [econstructor; eassumption | exact Htail_related].
Qed.

(** The relational source drains an IO load's buffer before entering the
    range relation. A RAM load may forward from arbitrary buffered bytes. *)
Definition runner_scalar_read_buffer_compatible cfg (sbuf : list StoreBufEntry) : Prop :=
  forall pa len attrs,
    pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some attrs ->
    pma_mem_type attrs = IOMemory ->
    sbuf = [].

Lemma runner_empty_scalar_read_buffer_compatible cfg :
  runner_scalar_read_buffer_compatible cfg [].
Proof. intros pa len attrs Hpma Hio. reflexivity. Qed.

Theorem exec_scalar_read_ranges_sound board cfg master cs priv sbuf tlb ranges
    exec sys out sbuf' exec' :
  runner_ptw_reads_match board master ->
  runner_data_reads_match board master ->
  runner_scalar_read_buffer_compatible cfg sbuf ->
  runner_state_agrees exec sys ->
  exec_scalar_read_ranges board cfg master cs priv sbuf tlb ranges exec = (out, sbuf', exec') ->
  exists txns sys',
    scalar_read_ranges (runner_translation_policy board) cfg cs priv sbuf tlb ranges txns out /\
    bus_txns_step (bus_route_step board master) txns sys sys' /\
    runner_state_agrees exec' sys' /\
    sbuf' = sbuf.
Proof.
  intros Hptw Hloads Hcompat. revert tlb exec sys out sbuf' exec'.
  induction ranges as [|[va len] rest IH]; intros tlb exec sys out sbuf' exec' Hrelated Hrun.
  { cbn [exec_scalar_read_ranges] in Hrun. injection Hrun as <- <- <-.
    exists [], sys. split; [constructor | split; [constructor | auto]]. }
  cbn [exec_scalar_read_ranges] in Hrun.
  destruct (exec_translate board cfg master cs tlb priv AccLoad va exec)
    as [tr walk_exec] eqn:Hwalk_exec.
  destruct (exec_translate_sound board cfg master cs tlb priv AccLoad va exec sys
    tr walk_exec Hptw Hrelated Hwalk_exec) as (walk & walk_sys & Htrans & Hwalk & Hwalk_related).
  destruct tr as [pa tlb1|exc].
  2: { injection Hrun as <- <- <-.
       exists walk, walk_sys. split; [now apply ScalarReadRangesTranslationFault | auto]. }
  destruct (pma_check_range cfg pa (Z.of_nat len) AccLoad false false) as [attrs|] eqn:Hpma.
  2: { injection Hrun as <- <- <-.
       exists walk, walk_sys. split; [eapply ScalarReadRangesPmaFault; eassumption | auto]. }
  assert (Hready :
    (match pma_mem_type attrs with
     | MainMemory => (sbuf, walk_exec)
     | IOMemory => ([], exec_drain_sbuf board master sbuf walk_exec)
     end) = (sbuf, walk_exec)).
  { destruct (pma_mem_type attrs) eqn:Htype; [reflexivity|].
    now rewrite (Hcompat pa len attrs Hpma Htype). }
  assert (Htype : pma_mem_type attrs = MainMemory \/ sbuf = []).
  { destruct (pma_mem_type attrs) eqn:Hmem; [now left | right; now apply (Hcompat pa len attrs)]. }
  rewrite Hready in Hrun. cbn beta iota zeta in Hrun.
  set (chunks := scalar_physical_checks cs (effective_priv cs priv AccLoad) AccLoad pa len attrs) in *.
  destruct (exec_scalar_read_chunks board master sbuf chunks walk_exec)
    as [got data_exec] eqn:Hread.
  destruct (exec_scalar_read_chunks_sound board master sbuf chunks walk_exec walk_sys got data_exec
    Hloads Hwalk_related Hread) as (data_txns & data_sys & Hdata & Hdata_bus & Hdata_related).
  destruct got as [bytes|fault].
  2: { injection Hrun as <- <- <-.
       exists (walk ++ data_txns), data_sys. split.
       - eapply ScalarReadRangesAccessFault; [exact Htrans | exact Hpma | exact Htype | exact Hdata].
       - split; [eapply bus_txns_step_append; eassumption | auto]. }
  destruct (exec_scalar_read_ranges board cfg master cs priv sbuf tlb1 rest data_exec)
    as [[tail tail_sbuf] tail_exec] eqn:Htail.
  destruct (IH tlb1 data_exec data_sys tail tail_sbuf tail_exec Hdata_related Htail)
    as (tail_txns & tail_sys & Htail_step & Htail_bus & Htail_related & Htail_sbuf).
  destruct tail as [tail_bytes tlb2|exc fva tlb2].
  all: injection Hrun as <- <- <-; exists (walk ++ data_txns ++ tail_txns), tail_sys.
  all: split.
  1: eapply ScalarReadRangesNext with (result := LoadOk tail_bytes tlb2);
    [exact Htrans | exact Hpma | exact Htype | exact Hdata | exact Htail_step].
  2: eapply ScalarReadRangesNext with (result := LoadFault exc fva tlb2);
    [exact Htrans | exact Hpma | exact Htype | exact Hdata | exact Htail_step].
  all: split; [eapply bus_txns_step_append; [exact Hwalk | eapply bus_txns_step_append; eassumption] | auto].
Qed.

Theorem exec_load_scalar_ranges_sound board cfg master cs priv sbuf tlb va w
    exec sys out sbuf' exec' :
  (cfg_sail_scalar_access cfg && negb (is_aligned va w)) = true ->
  runner_ptw_reads_match board master ->
  runner_data_reads_match board master ->
  runner_scalar_read_buffer_compatible cfg sbuf ->
  runner_state_agrees exec sys ->
  exec_load_scalar board cfg master cs priv sbuf tlb va w exec = (out, sbuf', exec') ->
  exists txns sys',
    load_scalar_using (runner_translation_policy board) cfg cs priv sbuf tlb va w txns out /\
    bus_txns_step (bus_route_step board master) txns sys sys' /\
    runner_state_agrees exec' sys' /\
    sbuf' = sbuf.
Proof.
  intros Hranges Hptw Hloads Hcompat Hrelated Hrun.
  unfold exec_load_scalar in Hrun. unfold load_scalar_using.
  rewrite Hranges in Hrun |- *. eapply exec_scalar_read_ranges_sound; eassumption.
Qed.

Corollary exec_sail_board_hart_step_misaligned_load_sound ram_size hid exec sys h len raw w signed
    rd rs imm fetched_tlb fetched_ic fetch_exec out sbuf' data_exec :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let master := MasterHart hid in
  let va := bv_add (read_xreg h rs) imm in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = Some h ->
  hart_icache h = ∅ ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys hid)
    (clint_mtime (sys_clint sys)) = None ->
  (cfg_sail_scalar_access cfg && negb (is_aligned va w)) = true ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some (I_Load w signed rd rs imm)) fetched_tlb fetched_ic, fetch_exec) ->
  exec_load_scalar board cfg master (hart_csr h) (hart_priv h) [] fetched_tlb va w fetch_exec =
    (out, sbuf', data_exec) ->
  exists next, sys_silent_steps board sys next /\
    runner_state_agrees (exec_hart_step board hid exec) next.
Proof.
  intros board cfg master va Hrange Hrelated Hhart Hcache Hbuf Hwait Hnone Hranges Hfetch Hload.
  pose proof (runner_sail_board_ptw_reads_match ram_size master Hrange) as Hptw.
  pose proof (runner_sail_board_data_reads_match ram_size master Hrange) as Hreads.
  pose proof (runner_sail_board_fetch_reads_match ram_size master Hrange) as Hfetches.
  eapply exec_hart_step_load_sound_from_access; try eassumption.
  intros fetch_sys Hfetch_related.
  eapply exec_load_scalar_ranges_sound; [exact Hranges | exact Hptw | exact Hreads | | |].
  - apply runner_empty_scalar_read_buffer_compatible.
  - exact Hfetch_related.
  - exact Hload.
Qed.
