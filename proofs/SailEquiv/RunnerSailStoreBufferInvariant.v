(** * A checked Sail board store preserves RAM-targeted buffered bytes *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart FloatOps FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RunnerHartDrainSound RunnerScalarWriteRangesSound
  RunnerSailReducedCoverage RunnerSailCoveredRounds RunnerSystemSchedule.

Import ListNotations.
Open Scope Z_scope.

Definition runner_store_result_buffer (result : MemStoreRes) : list StoreBufEntry :=
  match result with
  | StoreOk sbuf _ | StoreFault _ _ sbuf _ => sbuf
  end.

Definition runner_sail_buffer_in_ram ram_size (sbuf : list StoreBufEntry) : Prop :=
  Forall (fun entry => range_contains 0x80000000 ram_size (sb_addr entry) W1 = true) sbuf.

Local Lemma runner_sail_pma_enqueue_in_ram ram_size hid pa len attrs bytes sbuf :
  0x80000000 + ram_size <= bv_modulus 64 ->
  pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    pa len AccStore false false = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  Z.of_nat (length bytes) <= len ->
  runner_sail_buffer_in_ram ram_size sbuf ->
  runner_sail_buffer_in_ram ram_size (sbuf_enqueue_bytes sbuf pa bytes).
Proof.
  intros Hnowrap Hpma Hram Hbytes Hbuffer.
  destruct (runner_sail_main_memory_pma_bounds ram_size hid pa len AccStore false false attrs Hpma Hram)
    as [Hlo Hhi].
  unfold runner_sail_buffer_in_ram, sbuf_enqueue_bytes. apply Forall_app. split; [exact Hbuffer|].
  pose proof (runner_sail_board_enqueued_bytes_drain_target ram_size pa bytes Hnowrap Hlo
    ltac:(lia)) as Htargets.
  eapply Forall_impl; [|exact Htargets].
  intros entry (_ & _ & _ & _ & _ & _ & Htarget). exact Htarget.
Qed.

Local Lemma runner_sail_store_chunk_buffer_in_ram ram_size hid translate cs priv sbuf tlb va w
    bytes txns out :
  0x80000000 + ram_size <= bv_modulus 64 ->
  (length bytes <= width_bytes w)%nat ->
  store_chunk_using translate (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    cs priv sbuf tlb va w bytes txns out ->
  runner_sail_buffer_in_ram ram_size sbuf ->
  runner_sail_buffer_in_ram ram_size (runner_store_result_buffer out).
Proof.
  intros Hrange Hbytes Hchunk Hsafe. destruct Hchunk; cbn [runner_store_result_buffer]; try exact Hsafe.
  - eapply runner_sail_pma_enqueue_in_ram; try eassumption.
    unfold width_bytes_Z. now apply Nat2Z.inj_le.
  - constructor.
  - constructor.
Qed.

Lemma runner_sail_store_chunks_buffer_in_ram ram_size hid translate cs priv sbuf tlb ranges bytes txns out :
  0x80000000 + ram_size <= bv_modulus 64 ->
  store_chunks_using translate (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    cs priv sbuf tlb ranges bytes txns out ->
  runner_sail_buffer_in_ram ram_size sbuf ->
  runner_sail_buffer_in_ram ram_size (runner_store_result_buffer out).
Proof.
  intros Hrange Hstore. induction Hstore; intro Hsafe.
  - exact Hsafe.
  - eapply runner_sail_store_chunk_buffer_in_ram; try eassumption.
    rewrite length_firstn. apply Nat.le_min_l.
  - apply IHHstore.
    eapply runner_sail_store_chunk_buffer_in_ram with (out := StoreOk sbuf1 tlb1); try eassumption.
    rewrite length_firstn. apply Nat.le_min_l.
Qed.

Local Lemma runner_sail_write_fragment_buffer_in_ram ram_size hid pa len attrs chunks bytes
    sbuf txns fault queued :
  0x80000000 + ram_size <= bv_modulus 64 ->
  pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    pa (Z.of_nat len) AccStore false false = Some attrs ->
  scalar_write_range attrs chunks sbuf pa len bytes txns (fault, queued) ->
  runner_sail_buffer_in_ram ram_size sbuf ->
  runner_sail_buffer_in_ram ram_size queued.
Proof.
  intros Hrange Hpma Hwrite Hsafe.
  unfold scalar_write_range in Hwrite.
  destruct (pma_mem_type attrs) eqn:Hmem.
  - destruct Hwrite as [_ Heq]. injection Heq as _ ->.
    eapply runner_sail_pma_enqueue_in_ram; try eassumption.
    rewrite length_firstn. apply Nat2Z.inj_le, Nat.le_min_l.
  - destruct Hwrite as (fault' & writes & Hsource & Htrace & Heq).
    injection Heq as _ ->. constructor.
Qed.

Lemma runner_sail_scalar_write_ranges_buffer_in_ram ram_size hid translate cs priv sbuf tlb
    ranges bytes txns out :
  0x80000000 + ram_size <= bv_modulus 64 ->
  scalar_write_ranges translate (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    cs priv sbuf tlb ranges bytes txns out ->
  runner_sail_buffer_in_ram ram_size sbuf ->
  runner_sail_buffer_in_ram ram_size (runner_store_result_buffer out).
Proof.
  intros Hrange Hstore. induction Hstore; intro Hsafe; cbn [runner_store_result_buffer]; try exact Hsafe.
  - eapply runner_sail_write_fragment_buffer_in_ram; eassumption.
  - apply IHHstore. destruct rest; cbn [scalar_commit_fragment].
    + eapply runner_sail_write_fragment_buffer_in_ram; eassumption.
    + constructor.
Qed.

Theorem runner_sail_store_scalar_buffer_in_ram ram_size hid translate cs priv sbuf tlb va w bytes txns out :
  0x80000000 + ram_size <= bv_modulus 64 ->
  store_scalar_using translate (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    cs priv sbuf tlb va w bytes txns out ->
  runner_sail_buffer_in_ram ram_size sbuf ->
  runner_sail_buffer_in_ram ram_size (runner_store_result_buffer out).
Proof.
  intros Hrange Hstore Hsafe. unfold store_scalar_using in Hstore.
  destruct (cfg_sail_scalar_access _ && negb (is_aligned va w))%bool in Hstore;
    [eapply runner_sail_scalar_write_ranges_buffer_in_ram | eapply runner_sail_store_chunks_buffer_in_ram];
    eassumption.
Qed.

Local Lemma runner_write_xreg_preserves_sbuf h rd value :
  hart_sbuf (write_xreg h rd value) = hart_sbuf h.
Proof. unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. Qed.

Local Lemma runner_apply_trap_preserves_sbuf h irq code value :
  hart_sbuf (apply_trap h irq code value) = hart_sbuf h.
Proof.
  unfold apply_trap. destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) irq code value)
    as [[mode pc] cs]. reflexivity.
Qed.

Local Lemma runner_wfi_wait_preserves_sbuf irqs time h :
  hart_sbuf (step_waiting_wfi irqs time h) = hart_sbuf h.
Proof.
  unfold step_waiting_wfi.
  destruct (bool_decide (pending_interrupts (hart_csr h) irqs time <> Z_to_bv 64 0));
    [reflexivity|].
  destruct (irq_exit_wfi irqs); [|reflexivity].
  destruct (wfi_tw_fault h); [apply runner_apply_trap_preserves_sbuf|reflexivity].
Qed.

Local Lemma runner_wfi_entry_preserves_sbuf cfg h len :
  hart_sbuf (enter_wfi cfg h len) = hart_sbuf h.
Proof. unfold enter_wfi. destruct (cfg_wfi_is_nop cfg); reflexivity. Qed.

Lemma runner_sail_hart_step_buffer_in_ram `{FloatOps} ram_size hid translate irqs time h ev h' :
  0x80000000 + ram_size <= bv_modulus 64 ->
  hart_step_using translate HartEvent (fun _ event => event)
    (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid) irqs time h ev h' ->
  runner_sail_buffer_in_ram ram_size (hart_sbuf h) ->
  runner_sail_buffer_in_ram ram_size (hart_sbuf h').
Proof.
  intros Hrange Hstep. destruct Hstep; intro Hsafe.
  all: cbn [retire_to retire_csr_to set_csr set_pc set_tlb set_icache set_sbuf set_reservation hart_sbuf]
    in *.
  all: repeat progress (rewrite ?runner_write_xreg_preserves_sbuf, ?runner_apply_trap_preserves_sbuf,
      ?runner_wfi_wait_preserves_sbuf, ?runner_wfi_entry_preserves_sbuf;
    cbn [set_csr set_pc set_tlb set_icache set_sbuf set_reservation write_freg hart_sbuf]);
    try exact Hsafe.
  all: try solve [match goal with Hbuffer : hart_sbuf _ = _ :: _ |- _ =>
      rewrite Hbuffer in Hsafe; now inversion Hsafe
    end].
  all: try solve [
    match goal with
    | Hstore : store_scalar_using _ _ _ _ _ _ _ _ _ _ ?out |- _ =>
        exact (runner_sail_store_scalar_buffer_in_ram ram_size hid _ _ _ _ _ _ _ _ _
          out Hrange Hstore Hsafe)
    end].
  all: try solve [destruct (exec_mret (hart_csr h)) as [[mode pc] cs']; exact Hsafe
                 | destruct (exec_sret (hart_csr h)) as [[mode pc] cs']; exact Hsafe].
  unfold h2, h1. cbn [set_csr hart_sbuf].
  now rewrite runner_write_xreg_preserves_sbuf.
Qed.

Definition runner_sail_source_buffers_in_ram ram_size (sys : SysState) : Prop :=
  forall hid h, sys_harts sys !! hid = Some h -> runner_sail_buffer_in_ram ram_size (hart_sbuf h).

Local Lemma runner_snoop_hart_preserves_sbuf board master req hid h :
  hart_sbuf (snoop_hart_reservation board master req hid h) = hart_sbuf h.
Proof.
  unfold snoop_hart_reservation. destruct (bus_req_write_range req) as [[pa len]|]; [|reflexivity].
  destruct master, req, (hart_reservation h); cbn beta iota zeta;
    repeat match goal with
    | |- context [if ?branch then _ else _] => destruct branch
    end;
    reflexivity.
Qed.

Local Lemma runner_sail_bus_buffers_in_ram ram_size master req sys response next :
  bus_route_step (sail_rva20s64_board_config ram_size) master req sys response next ->
  runner_sail_source_buffers_in_ram ram_size sys ->
  runner_sail_source_buffers_in_ram ram_size next.
Proof.
  intros Hbus Hsafe. destruct Hbus; try exact Hsafe.
  destruct resp as [word|]; [|exact Hsafe].
  intros hid h Hhart.
  change (snoop_all_harts (sail_rva20s64_board_config ram_size) master req
    (sys_harts sys) !! hid = Some h) in Hhart.
  unfold snoop_all_harts in Hhart. rewrite map_lookup_imap in Hhart.
  destruct (sys_harts sys !! hid) as [old|] eqn:Hold; [|discriminate].
  injection Hhart as <-. rewrite runner_snoop_hart_preserves_sbuf. now apply (Hsafe hid old).
Qed.

Local Lemma runner_sail_bus_trace_buffers_in_ram ram_size master trace sys next :
  bus_txns_step (bus_route_step (sail_rva20s64_board_config ram_size) master) trace sys next ->
  runner_sail_source_buffers_in_ram ram_size sys ->
  runner_sail_source_buffers_in_ram ram_size next.
Proof. induction 1; intro Hsafe; [exact Hsafe|]. apply IHbus_txns_step. eapply runner_sail_bus_buffers_in_ram; eassumption. Qed.

Local Lemma runner_sail_update_hart_buffer_in_ram ram_size sys hid h':
  runner_sail_source_buffers_in_ram ram_size sys ->
  runner_sail_buffer_in_ram ram_size (hart_sbuf h') ->
  runner_sail_source_buffers_in_ram ram_size
    (BuildSysState (<[hid := h']> (sys_harts sys)) (sys_rom sys) (sys_ram sys)
      (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)).
Proof.
  intros Hsafe Hnew other h Hfind. cbn [sys_harts] in Hfind.
  destruct (decide (hid = other)) as [<-|Hneq].
  - rewrite lookup_insert_eq in Hfind. now injection Hfind as <-.
  - rewrite lookup_insert_ne in Hfind by exact Hneq. now apply (Hsafe other h).
Qed.

Theorem runner_sail_silent_steps_buffers_in_ram ram_size sys next :
  0x80000000 + ram_size <= bv_modulus 64 ->
  sys_silent_steps (sail_rva20s64_board_config ram_size) sys next ->
  runner_sail_source_buffers_in_ram ram_size sys ->
  runner_sail_source_buffers_in_ram ram_size next.
Proof.
  intros Hrange Hsteps. induction Hsteps as [sys|sys mid final Hstep Hrest IH]; intro Hsafe.
  - exact Hsafe.
  - apply IH. inversion Hstep; subst; try solve [assumption | discriminate].
    + eapply runner_sail_update_hart_buffer_in_ram; [exact Hsafe|].
      eapply runner_sail_hart_step_buffer_in_ram; [exact Hrange | | eapply Hsafe; eassumption].
      match goal with Hhart : board_hart_step _ _ _ _ _ _ |- _ =>
        unfold board_hart_step in Hhart; exact Hhart
      end.
    + eapply runner_sail_update_hart_buffer_in_ram.
      * eapply runner_sail_bus_trace_buffers_in_ram; eassumption.
      * eapply runner_sail_hart_step_buffer_in_ram; [exact Hrange | | eapply Hsafe; eassumption].
        match goal with Hhart : board_hart_step _ _ _ _ _ _ |- _ =>
          unfold board_hart_step in Hhart; exact Hhart
        end.
Qed.

Theorem runner_sail_finite_exec_from_empty_icache ram_size rounds exec sys :
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  runner_sail_source_buffers_in_ram ram_size sys ->
  (forall n h, (n < rounds)%nat ->
    esys_harts (runner_sail_exec_after ram_size n exec) !! 0%nat = Some h ->
    hart_icache h = ∅) ->
  exists next,
    sys_silent_steps (sail_rva20s64_board_config ram_size) sys next /\
    runner_state_agrees (runner_sail_exec_after ram_size rounds exec) next.
Proof.
  intros Hrange Hrelated Hbuffers. induction rounds as [|rounds IH]; intro Hcache.
  - exists sys. split; [constructor|exact Hrelated].
  - destruct IH as (mid & Hprefix & Hmid); [intros n h Hn; apply Hcache; lia|].
    pose proof (runner_sail_silent_steps_buffers_in_ram ram_size sys mid Hrange Hprefix Hbuffers) as Hmid_buffers.
    assert (Hsafe : runner_sail_exec_cache_buffer_safe ram_size (runner_sail_exec_after ram_size rounds exec)).
    { intros h Hlookup. split.
      - apply (Hcache rounds h); [lia|exact Hlookup].
      - apply (Hmid_buffers 0%nat h). rewrite <- (runner_harts_agree _ _ Hmid). exact Hlookup. }
    destruct (exec_sail_board_round_sound_from_cache_buffer ram_size
      (runner_sail_exec_after ram_size rounds exec) mid Hrange Hmid Hsafe)
      as (next_exec & next_sys & Hrun & Hstep & Hnext).
    exists next_sys. split; [eapply RunnerSystemSchedule.sys_silent_steps_trans; eassumption |].
    change (runner_state_agrees
      (snd (exec_sys_step (sail_rva20s64_board_config ram_size)
        (runner_sail_exec_after ram_size rounds exec))) next_sys).
    now rewrite Hrun.
Qed.
