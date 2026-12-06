(** * Relating runner legacy scalar stores to the source chunk rules *)
From Stdlib Require Import List Bool.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR PMP Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RamChunks RunnerSystemSchedule
  RunnerSv39WalkSound RunnerTranslationSound.

Import ListNotations.

Definition runner_data_stores_match (board : VirtBoardConfig) (master : BusMaster) : Prop :=
  forall (pa : paddr) (w : AccessWidth) (data : word64) exec sys resp exec',
    runner_state_agrees exec sys ->
    exec_bus_route board master (BusStore pa w data) exec = (resp, exec') ->
    exists sys', bus_route_step board master (BusStore pa w data) sys resp sys' /\
      runner_state_agrees exec' sys'.

(** Only translations that pass PMP and PMA constrain the memory kind. *)
Definition runner_store_chunk_ram_only board cfg master cs priv (chunk : vaddr * AccessWidth) : Prop :=
  let '(va, w) := chunk in
  forall tlb exec pa tlb' exec' attrs,
    exec_translate board cfg master cs tlb priv AccStore va exec = (TransOk pa tlb', exec') ->
    pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa w AccStore = true ->
    pma_check_access cfg pa w AccStore false false = Some attrs ->
    pma_mem_type attrs = MainMemory.

(** RAM chunks may enqueue ahead of a later fault. A singleton IO store
    can use the same chunk rules if it starts with an empty buffer. *)
Inductive runner_store_chunks_profile board cfg master cs priv :
    list StoreBufEntry -> list (vaddr * AccessWidth) -> Prop :=
| RunnerStoreRamOnly sbuf chunks :
    Forall (runner_store_chunk_ram_only board cfg master cs priv) chunks ->
    runner_store_chunks_profile board cfg master cs priv sbuf chunks
| RunnerStoreEmptySingleton va w :
    runner_data_stores_match board master ->
    runner_store_chunks_profile board cfg master cs priv [] [(va, w)].

Local Lemma runner_store_chunks_profile_tail board cfg master cs priv sbuf queued va w rest :
  runner_store_chunks_profile board cfg master cs priv sbuf ((va, w) :: rest) ->
  runner_store_chunks_profile board cfg master cs priv queued rest.
Proof.
  intro Hprofile. inversion Hprofile as [sbuf0 chunks Hall | va0 w0 Hstores]; subst;
    apply RunnerStoreRamOnly.
  - now inversion Hall.
  - constructor.
Qed.

Local Lemma runner_store_chunks_profile_io board cfg master cs priv sbuf tlb exec va w
    rest pa tlb1 walk_exec attrs :
  runner_store_chunks_profile board cfg master cs priv sbuf ((va, w) :: rest) ->
  exec_translate board cfg master cs tlb priv AccStore va exec = (TransOk pa tlb1, walk_exec) ->
  pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa w AccStore = true ->
  pma_check_access cfg pa w AccStore false false = Some attrs ->
  pma_mem_type attrs = IOMemory ->
  sbuf = [] /\ rest = [] /\ runner_data_stores_match board master.
Proof.
  intros Hprofile Htrans Hpmp Hpma Hio.
  inversion Hprofile as [sbuf0 chunks Hall | va0 w0 Hstores]; subst.
  - inversion Hall as [|item tail Hfirst Hrest]; subst.
    pose proof (Hfirst tlb exec pa tlb1 walk_exec attrs Htrans Hpmp Hpma) as Hram.
    congruence.
  - auto.
Qed.

Theorem exec_store_chunks_sound board cfg master cs priv sbuf tlb chunks bytes
    exec sys out exec' :
  runner_ptw_reads_match board master ->
  runner_store_chunks_profile board cfg master cs priv sbuf chunks ->
  runner_state_agrees exec sys ->
  exec_store_chunks board cfg master cs priv sbuf tlb chunks bytes exec = (out, exec') ->
  exists txns sys',
    store_chunks_using (runner_translation_policy board) cfg cs priv sbuf tlb chunks bytes txns out /\
    bus_txns_step (bus_route_step board master) txns sys sys' /\
    runner_state_agrees exec' sys'.
Proof.
  intro Hptw. revert sbuf tlb bytes exec sys out exec'.
  induction chunks as [|[va w] rest IH]; intros sbuf tlb bytes exec sys out exec' Hprofile Hrelated Hrun.
  { cbn [exec_store_chunks] in Hrun. injection Hrun as <- <-.
    exists [], sys. split; [constructor | split; [constructor | exact Hrelated]]. }
  cbn [exec_store_chunks] in Hrun.
  destruct (exec_translate board cfg master cs tlb priv AccStore va exec)
    as [tr walk_exec] eqn:Hwalk_exec.
  destruct (exec_translate_sound board cfg master cs tlb priv AccStore va exec sys
    tr walk_exec Hptw Hrelated Hwalk_exec) as (walk & walk_sys & Htrans & Hwalk & Hwalk_related).
  destruct tr as [pa tlb1|exc].
  2: { injection Hrun as <- <-.
       exists walk, walk_sys. split; [|auto].
       apply StoreChunks_Fault. now apply StoreChunk_TransFault. }
  destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa w AccStore) eqn:Hpmp.
  2: { cbn [negb] in Hrun. injection Hrun as <- <-.
       exists walk, walk_sys. split; [|auto].
       apply StoreChunks_Fault. eapply StoreChunk_PmpPmaFault; [exact Htrans | now left]. }
  cbn [negb] in Hrun.
  destruct (pma_check_access cfg pa w AccStore false false) as [attrs|] eqn:Hpma.
  2: { injection Hrun as <- <-.
       exists walk, walk_sys. split; [|auto].
       apply StoreChunks_Fault. eapply StoreChunk_PmpPmaFault; [exact Htrans | now right]. }
  destruct (pma_mem_type attrs) eqn:Htype.
  - set (queued := sbuf_enqueue_bytes sbuf pa (firstn (width_bytes w) bytes)) in *.
    pose proof (runner_store_chunks_profile_tail _ _ _ _ _ _ queued _ _ _ Hprofile) as Htail_profile.
    destruct (IH queued tlb1 (skipn (width_bytes w) bytes) walk_exec walk_sys out exec'
      Htail_profile Hwalk_related Hrun) as (tail_trace & final_sys & Htail & Htail_bus & Hfinal).
    exists (walk ++ tail_trace), final_sys. split.
    + eapply StoreChunks_Step; [|exact Htail].
      unfold queued. eapply StoreChunk_RamOk; eassumption.
    + split; [eapply bus_txns_step_append; eassumption | exact Hfinal].
  - destruct (runner_store_chunks_profile_io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Hprofile Hwalk_exec Hpmp Hpma Htype) as (Hempty & Htail_empty & Hstore).
    subst sbuf rest.
    cbn [exec_drain_sbuf exec_store_chunks] in Hrun.
    set (req := BusStore pa w (le_bytes_to_word64 (firstn (width_bytes w) bytes))) in *.
    destruct (exec_bus_route board master req walk_exec) as [resp data_exec] eqn:Hroute.
    destruct (Hstore pa w (le_bytes_to_word64 (firstn (width_bytes w) bytes)) walk_exec
      walk_sys resp data_exec Hwalk_related Hroute) as (data_sys & Hwrite & Hdata_related).
    assert (Hbus : bus_txns_step (bus_route_step board master) (walk ++ [(req, resp)]) sys data_sys).
    { eapply bus_txns_step_append; [exact Hwalk | econstructor; [exact Hwrite|constructor]]. }
    destruct resp as [dummy|]; injection Hrun as <- <-.
    + exists (walk ++ [(req, BusOk dummy)]), data_sys. split; [|auto].
      rewrite <- (app_nil_r (walk ++ [(req, BusOk dummy)])).
      eapply StoreChunks_Step; [|constructor].
      unfold req. eapply StoreChunk_IoOk; [exact Htrans | exact Hpmp | exact Hpma | exact Htype | reflexivity].
    + exists (walk ++ [(req, BusFault)]), data_sys. split; [|auto].
      apply StoreChunks_Fault. unfold req.
      eapply StoreChunk_IoBusFault; [exact Htrans | exact Hpmp | exact Hpma | exact Htype | reflexivity].
Qed.

Corollary exec_store_scalar_legacy_sound board cfg master cs priv sbuf tlb va w bytes
    exec sys out exec' :
  (cfg_sail_scalar_access cfg && negb (is_aligned va w)) = false ->
  runner_ptw_reads_match board master ->
  runner_store_chunks_profile board cfg master cs priv sbuf (split_access_chunks va w) ->
  runner_state_agrees exec sys ->
  exec_store_scalar board cfg master cs priv sbuf tlb va w bytes exec = (out, exec') ->
  exists txns sys',
    store_scalar_using (runner_translation_policy board) cfg cs priv sbuf tlb va w bytes txns out /\
    bus_txns_step (bus_route_step board master) txns sys sys' /\
    runner_state_agrees exec' sys'.
Proof.
  intros Hlegacy Hptw Hprofile Hrelated Hrun.
  unfold exec_store_scalar in Hrun. unfold store_scalar_using.
  rewrite Hlegacy in Hrun |- *. eapply exec_store_chunks_sound; eassumption.
Qed.
