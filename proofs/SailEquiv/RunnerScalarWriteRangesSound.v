(** * Relating runner scalar range stores to source split writes and drains *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RamChunks RunnerSystemSchedule RunnerSv39WalkSound
  RunnerTranslationSound RunnerFetchSound RunnerLoadChunksSound RunnerHartLoadSound
  RunnerStoreChunksSound RunnerHartStoreSound RunnerRamSound RunnerRamRouteSound RunnerHartDrainSound.

Import ListNotations.
Open Scope Z_scope.

Theorem exec_drain_sbuf_ram_sound board master sbuf exec sys :
  vb_ram_base board + vb_ram_size board <= bv_modulus 64 ->
  Forall (runner_drain_ram_target board) sbuf ->
  runner_state_agrees exec sys ->
  exists sys',
    bus_txns_step (bus_route_step board master) (scalar_drain_txns sbuf) sys sys' /\
    runner_state_agrees (exec_drain_sbuf board master sbuf exec) sys'.
Proof.
  intros Hnowrap Htargets. revert exec sys.
  induction Htargets as [|entry rest Htarget Htail IH]; intros exec sys Hrelated.
  { exists sys. split; [constructor|exact Hrelated]. }
  set (req := runner_drain_request entry).
  destruct Htarget as [Hrom [Hclint [Hsig [Hplic [Huart [Hblk Hram]]]]]].
  fold req in Hrom, Hclint, Hsig, Hplic, Huart, Hblk, Hram.
  destruct (exec_bus_route board master req exec) as [resp mid_exec] eqn:Hrun.
  assert (Hok : resp = BusOk (Z_to_bv 64 0)).
  { pose proof Hrun as Hexec. unfold exec_bus_route in Hexec.
    rewrite Hrom, Hclint, Hsig, Hplic, Huart, Hblk, Hram in Hexec.
    change (range_contains (vb_ram_base board) (vb_ram_size board) (sb_addr entry) W1 = true) in Hram.
    unfold req, runner_drain_request in Hexec. cbn [exec_ram_step] in Hexec.
    rewrite Hram in Hexec. now inversion Hexec. }
  subst resp.
  destruct (exec_bus_route_ram_sound board master req exec sys _ mid_exec
    Hnowrap Hrom Hclint Hsig Hplic Huart Hblk Hram Hrelated Hrun)
    as (mid_sys & Hbus & Hmid).
  destruct (IH mid_exec mid_sys Hmid) as (next_sys & Hbus_tail & Hnext).
  exists next_sys. split; [econstructor; eassumption|].
  cbn [exec_drain_sbuf]. unfold req, runner_drain_request in Hrun.
  now rewrite Hrun.
Qed.

Lemma scalar_first_denied_none_all_allowed chunks :
  scalar_first_denied chunks = None ->
  Forall (fun '(_, _, allowed) => allowed = true) chunks.
Proof.
  induction chunks as [|[[pa w] allowed] rest IH]; [intros _; constructor|].
  cbn [scalar_first_denied]. destruct allowed; [|discriminate].
  intro H. constructor; [reflexivity | now apply IH].
Qed.

Theorem exec_scalar_write_io_chunks_sound board master chunks bytes exec sys fault exec' :
  runner_data_stores_match board master ->
  scalar_first_denied chunks = None ->
  runner_state_agrees exec sys ->
  exec_scalar_write_io_chunks board master chunks bytes exec = (fault, exec') ->
  exists txns sys',
    scalar_write_io_chunks chunks bytes txns fault /\
    bus_txns_step (bus_route_step board master) txns sys sys' /\
    runner_state_agrees exec' sys'.
Proof.
  intros Hstores Hall. apply scalar_first_denied_none_all_allowed in Hall.
  revert bytes exec sys fault exec'. induction Hall as [|[[pa w] allowed] rest Hallowed Htail IH];
    intros bytes exec sys fault exec' Hrelated Hrun.
  { cbn [exec_scalar_write_io_chunks] in Hrun. injection Hrun as <- <-.
    exists [], sys. split; [constructor | split; [constructor|exact Hrelated]]. }
  cbn in Hallowed. subst allowed. cbn [exec_scalar_write_io_chunks] in Hrun.
  set (data := le_bytes_to_word64 (firstn (width_bytes w) bytes)) in *.
  destruct (exec_bus_route board master (BusStore pa w data) exec) as [resp mid_exec] eqn:Hroute.
  destruct (Hstores pa w data exec sys resp mid_exec Hrelated Hroute) as (mid_sys & Hbus & Hmid).
  destruct resp as [response|].
  2: { injection Hrun as <- <-.
       exists [(BusStore pa w data, BusFault)], mid_sys.
       split; [constructor | split; [econstructor; [exact Hbus|constructor] | exact Hmid]]. }
  destruct (IH (skipn (width_bytes w) bytes) mid_exec mid_sys fault exec' Hmid Hrun)
    as (tail_txns & next_sys & Htail_step & Htail_bus & Hnext).
  exists ((BusStore pa w data, BusOk response) :: tail_txns), next_sys.
  split; [now apply ScalarWriteIoNext | split; [econstructor; eassumption | exact Hnext]].
Qed.

(** The checks precede any commit. For a checked RAM fragment that has a
    successor, every newly enqueued byte must follow the actual RAM route.
    Checked IO fragments use the board's store-route relation. *)
Fixpoint runner_scalar_write_ranges_compatible board cfg master cs priv
    (ranges : list (vaddr * nat)) (bytes : list byte) : Prop :=
  match ranges with
  | [] => True
  | (va, len) :: rest =>
      (forall tlb exec pa tlb1 walk_exec attrs,
        exec_translate board cfg master cs tlb priv AccStore va exec = (TransOk pa tlb1, walk_exec) ->
        pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
        scalar_first_denied
          (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len attrs) = None ->
        (pma_mem_type attrs = MainMemory /\
          (rest <> [] -> Forall (runner_drain_ram_target board)
            (sbuf_enqueue_bytes_aux pa (firstn len bytes)))) \/
        (pma_mem_type attrs = IOMemory /\ runner_data_stores_match board master)) /\
      runner_scalar_write_ranges_compatible board cfg master cs priv rest (skipn len bytes)
  end.

Local Definition runner_scalar_write_fragment board master attrs chunks sbuf pa len bytes exec :=
  let range_bytes := firstn len bytes in
  match pma_mem_type attrs with
  | MainMemory => (None, sbuf_enqueue_bytes sbuf pa range_bytes, exec)
  | IOMemory =>
      let drained := exec_drain_sbuf board master sbuf exec in
      let '(fault, next) := exec_scalar_write_io_chunks board master chunks range_bytes drained in
      (fault, [], next)
  end.

Local Lemma runner_scalar_write_fragment_sound board master attrs chunks sbuf pa len bytes
    exec sys (rest : list (vaddr * nat)) fault queued data_exec :
  (pma_mem_type attrs = MainMemory /\
    (rest <> [] -> Forall (runner_drain_ram_target board)
      (sbuf_enqueue_bytes_aux pa (firstn len bytes)))) \/
  (pma_mem_type attrs = IOMemory /\ runner_data_stores_match board master) ->
  vb_ram_base board + vb_ram_size board <= bv_modulus 64 ->
  Forall (runner_drain_ram_target board) sbuf ->
  scalar_first_denied chunks = None ->
  runner_state_agrees exec sys ->
  runner_scalar_write_fragment board master attrs chunks sbuf pa len bytes exec =
    (fault, queued, data_exec) ->
  exists txns data_sys,
    scalar_write_range attrs chunks sbuf pa len bytes txns (fault, queued) /\
    bus_txns_step (bus_route_step board master) txns sys data_sys /\
    runner_state_agrees data_exec data_sys /\
    (rest <> [] -> Forall (runner_drain_ram_target board) queued).
Proof.
  intros [[Hram Hnew] | [Hio Hstores]] Hnowrap Hbuffer Hall Hrelated Hrun.
  - unfold runner_scalar_write_fragment in Hrun. rewrite Hram in Hrun. injection Hrun as <- <- <-.
    exists [], sys. split.
    + unfold scalar_write_range. now rewrite Hram.
    + split; [constructor|]. split; [exact Hrelated|].
      intro Hrest. unfold sbuf_enqueue_bytes. apply Forall_app. auto.
  - unfold runner_scalar_write_fragment in Hrun. rewrite Hio in Hrun.
    destruct (exec_drain_sbuf_ram_sound board master sbuf exec sys Hnowrap Hbuffer Hrelated)
      as (drained & Hdrain & Hdrained).
    destruct (exec_scalar_write_io_chunks board master chunks (firstn len bytes)
      (exec_drain_sbuf board master sbuf exec)) as [got end_exec] eqn:Hio_run.
    injection Hrun as <- <- <-.
    destruct (exec_scalar_write_io_chunks_sound board master chunks (firstn len bytes)
      (exec_drain_sbuf board master sbuf exec) drained got end_exec Hstores Hall Hdrained Hio_run)
      as (writes & data_sys & Hsource & Hwrites & Hdata).
    exists (scalar_drain_txns sbuf ++ writes), data_sys. split.
    + unfold scalar_write_range. rewrite Hio. exists got, writes. auto.
    + split; [eapply bus_txns_step_append; eassumption|]. split; [exact Hdata | constructor].
Qed.

Theorem exec_scalar_write_ranges_sound board cfg master cs priv sbuf tlb ranges bytes
    exec sys out exec' :
  vb_ram_base board + vb_ram_size board <= bv_modulus 64 ->
  runner_ptw_reads_match board master ->
  Forall (runner_drain_ram_target board) sbuf ->
  runner_scalar_write_ranges_compatible board cfg master cs priv ranges bytes ->
  runner_state_agrees exec sys ->
  exec_scalar_write_ranges board cfg master cs priv sbuf tlb ranges bytes exec = (out, exec') ->
  exists txns sys',
    scalar_write_ranges (runner_translation_policy board) cfg cs priv sbuf tlb ranges bytes txns out /\
    bus_txns_step (bus_route_step board master) txns sys sys' /\
    runner_state_agrees exec' sys'.
Proof.
  intros Hnowrap Hptw. revert sbuf tlb bytes exec sys out exec'.
  induction ranges as [|[va len] rest IH];
    intros sbuf tlb bytes exec sys out exec' Hbuffer Hcompat Hrelated Hrun.
  { cbn [exec_scalar_write_ranges] in Hrun. injection Hrun as <- <-.
    exists [], sys. split; [constructor | split; [constructor | exact Hrelated]]. }
  cbn [exec_scalar_write_ranges] in Hrun.
  destruct (exec_translate board cfg master cs tlb priv AccStore va exec)
    as [tr walk_exec] eqn:Hwalk_exec.
  destruct (exec_translate_sound board cfg master cs tlb priv AccStore va exec sys
    tr walk_exec Hptw Hrelated Hwalk_exec) as (walk & walk_sys & Htrans & Hwalk & Hwalk_related).
  destruct tr as [pa tlb1|exc].
  2: { injection Hrun as <- <-.
       exists walk, walk_sys. split; [now apply ScalarWriteRangesTranslationFault | auto]. }
  destruct (pma_check_range cfg pa (Z.of_nat len) AccStore false false) as [attrs|] eqn:Hpma.
  2: { injection Hrun as <- <-.
       exists walk, walk_sys. split; [eapply ScalarWriteRangesPmaFault; eassumption | auto]. }
  set (chunks := scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len attrs) in *.
  destruct (scalar_first_denied chunks) as [denied|] eqn:Hallowed.
  { injection Hrun as <- <-.
    exists walk, walk_sys. split; [eapply ScalarWriteRangesPmpFault; eassumption | auto]. }
  destruct Hcompat as [Hfragment Hrest].
  specialize (Hfragment tlb exec pa tlb1 walk_exec attrs Hwalk_exec Hpma Hallowed).
  fold (runner_scalar_write_fragment board master attrs chunks sbuf pa len bytes walk_exec) in Hrun.
  destruct (runner_scalar_write_fragment board master attrs chunks sbuf pa len bytes walk_exec)
    as [[fault queued] data_exec] eqn:Happly.
  destruct (runner_scalar_write_fragment_sound board master attrs chunks sbuf pa len bytes walk_exec
    walk_sys rest fault queued data_exec Hfragment Hnowrap Hbuffer Hallowed Hwalk_related Happly)
    as (data_txns & data_sys & Hdata & Hdata_bus & Hdata_related & Hcommittable).
  destruct fault as [fault|].
  { injection Hrun as <- <-.
    exists (walk ++ data_txns), data_sys. split.
    - eapply ScalarWriteRangesBusFault; [exact Htrans | exact Hpma | exact Hallowed | exact Hdata].
    - split; [eapply bus_txns_step_append; eassumption | exact Hdata_related]. }
  destruct rest as [|next_range later].
  { injection Hrun as <- <-.
    exists (walk ++ data_txns ++ [] ++ []), data_sys. split.
    - eapply ScalarWriteRangesNext with (ts1 := walk) (ts2 := data_txns) (sbuf' := queued) (ts3 := []);
        [exact Htrans | exact Hpma | exact Hallowed | exact Hdata | constructor].
    - cbn [app]. rewrite app_nil_r. split; [eapply bus_txns_step_append; eassumption | exact Hdata_related]. }
  destruct (exec_drain_sbuf_ram_sound board master queued data_exec data_sys
    Hnowrap (Hcommittable ltac:(discriminate)) Hdata_related) as (committed & Hcommitted & Hcommit_related).
  destruct (IH [] tlb1 (skipn len bytes) (exec_drain_sbuf board master queued data_exec) committed
    out exec' (Forall_nil _) Hrest Hcommit_related Hrun) as (tail_txns & next_sys & Htail & Htail_bus & Hnext).
  exists (walk ++ data_txns ++ scalar_drain_txns queued ++ tail_txns), next_sys. split.
  - eapply ScalarWriteRangesNext with (ts1 := walk) (ts2 := data_txns) (sbuf' := queued) (ts3 := tail_txns);
      [exact Htrans | exact Hpma | exact Hallowed | exact Hdata | exact Htail].
  - split; [|exact Hnext].
    eapply bus_txns_step_append; [exact Hwalk |].
    eapply bus_txns_step_append; [exact Hdata_bus |].
    eapply bus_txns_step_append; eassumption.
Qed.

Corollary exec_store_scalar_ranges_sound board cfg master cs priv sbuf tlb va w bytes
    exec sys out exec' :
  let ranges := scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccStore)) va w in
  (cfg_sail_scalar_access cfg && negb (is_aligned va w)) = true ->
  vb_ram_base board + vb_ram_size board <= bv_modulus 64 ->
  runner_ptw_reads_match board master ->
  Forall (runner_drain_ram_target board) sbuf ->
  runner_scalar_write_ranges_compatible board cfg master cs priv ranges bytes ->
  runner_state_agrees exec sys ->
  exec_store_scalar board cfg master cs priv sbuf tlb va w bytes exec = (out, exec') ->
  exists txns sys',
    store_scalar_using (runner_translation_policy board) cfg cs priv sbuf tlb va w bytes txns out /\
    bus_txns_step (bus_route_step board master) txns sys sys' /\
    runner_state_agrees exec' sys'.
Proof.
  intros ranges Hswitch Hnowrap Hptw Hbuffer Hcompat Hrelated Hrun.
  unfold exec_store_scalar in Hrun. unfold store_scalar_using.
  rewrite Hswitch in Hrun |- *. eapply exec_scalar_write_ranges_sound; eassumption.
Qed.

Corollary exec_sail_board_hart_step_misaligned_store_sound ram_size hid exec sys h len raw w
    rs1 rs2 imm fetched_tlb fetched_ic fetch_exec out data_exec :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let master := MasterHart hid in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let va := bv_add (read_xreg h rs1) imm in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let ranges := scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccStore)) va w in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = Some h ->
  hart_icache h = ∅ ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt cs priv (derive_irqs board sys hid)
    (clint_mtime (sys_clint sys)) = None ->
  (cfg_sail_scalar_access cfg && negb (is_aligned va w)) = true ->
  runner_scalar_write_ranges_compatible board cfg master cs priv ranges bytes ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some (I_Store w rs1 rs2 imm)) fetched_tlb fetched_ic, fetch_exec) ->
  exec_store_scalar board cfg master cs priv [] fetched_tlb va w bytes fetch_exec =
    (out, data_exec) ->
  exists next, sys_silent_steps board sys next /\
    runner_state_agrees (exec_hart_step board hid exec) next.
Proof.
  intros board cfg master cs priv va bytes ranges Hnowrap Hrelated Hhart Hcache Hbuffer Hwait Hnone
    Hswitch Hcompat Hfetch Hstore.
  pose proof (runner_sail_board_ptw_reads_match ram_size master Hnowrap) as Hptw.
  pose proof (runner_sail_board_fetch_reads_match ram_size master Hnowrap) as Hfetches.
  eapply exec_hart_step_store_sound_from_access; try eassumption.
  intros fetch_sys Hfetch_related.
  eapply exec_store_scalar_ranges_sound;
    [exact Hswitch | exact Hnowrap | exact Hptw | constructor | exact Hcompat | exact Hfetch_related | exact Hstore].
Qed.

Lemma runner_sail_board_enqueued_bytes_drain_target ram_size pa bytes :
  0x80000000 + ram_size <= bv_modulus 64 ->
  0x80000000 <= bv_unsigned pa ->
  bv_unsigned pa + Z.of_nat (length bytes) <= 0x80000000 + ram_size ->
  Forall (runner_drain_ram_target (sail_rva20s64_board_config ram_size))
    (sbuf_enqueue_bytes_aux pa bytes).
Proof.
  intro Hnowrap. revert pa.
  induction bytes as [|b rest IH]; intros pa Hbase Hend; [constructor|].
  change (bv_unsigned pa + Z.of_nat (S (length rest)) <= 0x80000000 + ram_size) in Hend.
  rewrite Nat2Z.inj_succ in Hend.
  cbn [sbuf_enqueue_bytes_aux]. constructor.
  - apply runner_sail_board_drain_ram_target; [exact Hnowrap |].
    unfold range_contains. apply bool_decide_true.
    change (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 1 <= 0x80000000 + ram_size).
    lia.
  - destruct rest as [|b' rest]; [constructor|].
    assert (Hnext : bv_unsigned pa + 1 < bv_modulus 64).
    { change (bv_unsigned pa + Z.succ (Z.of_nat (S (length rest))) <= 0x80000000 + ram_size) in Hend.
      rewrite Nat2Z.inj_succ in Hend. lia. }
    apply IH; rewrite RunnerRamSound.runner_next_byte_unsigned by exact Hnext; lia.
Qed.

Definition runner_sail_checked_store_range_ram ram_size cfg master cs priv (range : vaddr * nat) : Prop :=
  let '(va, len) := range in
  forall tlb exec pa tlb1 walk_exec attrs,
    exec_translate (sail_rva20s64_board_config ram_size) cfg master cs tlb priv AccStore va exec =
      (TransOk pa tlb1, walk_exec) ->
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
    scalar_first_denied
      (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len attrs) = None ->
    pma_mem_type attrs = MainMemory /\
    0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + Z.of_nat len <= 0x80000000 + ram_size.

Lemma runner_sail_checked_store_ranges_compatible ram_size cfg master cs priv ranges bytes :
  0x80000000 + ram_size <= bv_modulus 64 ->
  Forall (runner_sail_checked_store_range_ram ram_size cfg master cs priv) ranges ->
  runner_scalar_write_ranges_compatible (sail_rva20s64_board_config ram_size) cfg master cs priv ranges bytes.
Proof.
  intros Hnowrap Hranges. revert bytes.
  induction Hranges as [|[va len] rest Hhead Htail IH]; intro bytes; [exact I|].
  split; [|apply IH].
  intros tlb exec pa tlb1 walk_exec attrs Htrans Hpma Hall.
  destruct (Hhead tlb exec pa tlb1 walk_exec attrs Htrans Hpma Hall) as (Hram & Hlo & Hhi).
  left. split; [exact Hram|]. intro Hrest.
  apply runner_sail_board_enqueued_bytes_drain_target; [exact Hnowrap | exact Hlo |].
  rewrite length_firstn. assert (Hle : Z.of_nat (Nat.min len (length bytes)) <= Z.of_nat len)
    by (apply Nat2Z.inj_le; apply Nat.le_min_l).
  lia.
Qed.
