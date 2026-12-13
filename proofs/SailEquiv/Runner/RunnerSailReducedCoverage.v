(** * Concrete Sail board routes reduce runner coverage to cache and buffer conditions *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import MemComposition ScalarAccessAlignedSource
  RunnerSystemSchedule RunnerSailCoveredRounds RunnerSailDispatcher RunnerSailAllBusSound
  RunnerStoreChunksSound RunnerScalarWriteRangesSound.

Import ListNotations.
Open Scope Z_scope.

Local Lemma runner_lookup_pma_region regions pa len attrs :
  lookup_pma regions pa len = Some attrs ->
  exists region, In region regions /\ pma_attrs region = attrs /\ pma_region_contains region pa len = true.
Proof.
  induction regions as [|region rest IH]; [discriminate|].
  cbn [lookup_pma]. destruct (pma_region_contains region pa len) eqn:Hcontains.
  - intros [= <-]. exists region. split; [now left | auto].
  - intro H. destruct (IH H) as (found & Hin & Hattrs & Hrange).
    exists found. split; [now right | auto].
Qed.

Local Lemma runner_checked_pma_region cfg pa len acc lrsc ptw attrs :
  pma_check_range cfg pa len acc lrsc ptw = Some attrs ->
  exists region, In region (cfg_regions cfg) /\ pma_attrs region = attrs /\
    pma_region_contains region pa len = true.
Proof.
  unfold pma_check_range.
  destruct (negb (paddr_valid pa)); [discriminate|].
  destruct (lookup_pma (cfg_regions cfg) pa len) as [candidate|] eqn:Hlookup; [|discriminate].
  intro Hchecked.
  lazymatch type of Hchecked with
  | (if ?allowed then _ else _) = _ => destruct allowed; [|discriminate]
  end.
  injection Hchecked as <-. now apply runner_lookup_pma_region in Hlookup.
Qed.

Lemma runner_sail_main_memory_pma_bounds ram_size hid pa len acc lrsc ptw attrs :
  pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    pa len acc lrsc ptw = Some attrs ->
  pma_mem_type attrs = MainMemory ->
  0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + len <= 0x80000000 + ram_size.
Proof.
  intros Hchecked Hram.
  destruct (runner_checked_pma_region _ _ _ _ _ _ _ Hchecked)
    as (region & Hin & Hattrs & Hrange).
  rewrite <- Hattrs in Hram.
  cbn [board_to_platform_cfg cfg_regions sail_rva20s64_board_config vb_sail_profile app In] in Hin.
  destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
    cbn [pma_attrs pma_mem_type pma_mmio_attrs pma_rom_attrs] in Hram; try discriminate.
  unfold pma_region_contains in Hrange. now apply bool_decide_eq_true_1 in Hrange.
Qed.

Lemma runner_sail_scalar_write_ranges_covered ram_size hid cs priv ranges bytes :
  let board := sail_rva20s64_board_config ram_size in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_scalar_write_ranges_compatible board (board_to_platform_cfg board hid)
    (MasterHart hid) cs priv ranges bytes.
Proof.
  intros board Hrange. revert bytes.
  induction ranges as [|[va len] rest IH]; intro bytes; [exact I|].
  split; [|apply IH].
  intros tlb exec pa tlb1 walk_exec attrs Htranslate Hpma Hallowed.
  destruct (pma_mem_type attrs) eqn:Hmem.
  - left. split; [reflexivity|]. intro Hrest.
    destruct (runner_sail_main_memory_pma_bounds ram_size hid pa (Z.of_nat len)
      AccStore false false attrs Hpma Hmem) as [Hlo Hhi].
    apply runner_sail_board_enqueued_bytes_drain_target; [exact Hrange | exact Hlo |].
    rewrite length_firstn.
    assert (Hle : Z.of_nat (Nat.min len (length bytes)) <= Z.of_nat len)
      by (apply Nat2Z.inj_le; apply Nat.le_min_l).
    lia.
  - right. split; [reflexivity|]. now apply runner_sail_board_data_stores_match.
Qed.

Lemma runner_sail_store_profile_covered ram_size h va w bytes :
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_sail_store_profile ram_size h va w bytes.
Proof.
  intro Hrange. unfold runner_sail_store_profile.
  destruct (cfg_sail_scalar_access (board_to_platform_cfg (sail_rva20s64_board_config ram_size) 0%nat)
      && negb (is_aligned va w)) eqn:Hswitch.
  - now apply runner_sail_scalar_write_ranges_covered.
  - change (negb (is_aligned va w) = false) in Hswitch.
    apply negb_false_iff in Hswitch.
    rewrite split_access_chunks_aligned by now apply ScalarAccessAlignedSource.scalar_aligned_remainder.
    apply RunnerStoreEmptySingleton. now apply runner_sail_board_data_stores_match.
Qed.

Lemma runner_sail_instruction_profile_covered ram_size h tlb fetch_exec decoded :
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_sail_instruction_profile ram_size h tlb fetch_exec decoded.
Proof.
  intro Hrange. destruct decoded as [instruction|]; [|exact I].
  destruct instruction; cbn [runner_sail_instruction_profile]; try exact I;
    first [now apply runner_sail_store_profile_covered
          | intros; now apply runner_sail_store_profile_covered
          | now apply runner_sail_board_atomic_routes_match].
Qed.

Definition runner_sail_hart_cache_buffer_safe ram_size (h : HartState) : Prop :=
  hart_icache h = ∅ /\
  Forall (fun entry => range_contains 0x80000000 ram_size (sb_addr entry) W1 = true) (hart_sbuf h).

Definition runner_sail_exec_cache_buffer_safe ram_size (exec : ExecSysState) : Prop :=
  forall h, esys_harts exec !! 0%nat = Some h -> runner_sail_hart_cache_buffer_safe ram_size h.

Theorem runner_sail_round_covered_from_cache_buffer ram_size exec sys :
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  runner_sail_exec_cache_buffer_safe ram_size exec ->
  runner_sail_round_covered ram_size exec sys.
Proof.
  intros Hrange Hrelated Hsafe. unfold runner_sail_round_covered.
  destruct (sys_harts sys !! 0%nat) as [h|] eqn:Hhart; [|exact I].
  assert (Hfind : esys_harts exec !! 0%nat = Some h) by
    (now rewrite (runner_harts_agree _ _ Hrelated)).
  destruct (Hsafe h Hfind) as [Hcache Hbuffer].
  destruct (hart_sbuf h) as [|entry rest]; [|now inversion Hbuffer].
  destruct (hart_wait h); [exact I|].
  destruct (select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs (sail_rva20s64_board_config ram_size) sys 0%nat) (clint_mtime (sys_clint sys)));
    [exact I|].
  unfold runner_sail_fetch_covered.
  destruct (exec_fetch_instr _ _ _ h exec) as [[len raw decoded tlb ic|exc va tlb] fetched];
    [|exact I].
  split; [exact Hcache|now apply runner_sail_instruction_profile_covered].
Qed.

Corollary exec_sail_board_round_sound_from_cache_buffer ram_size exec sys :
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  runner_sail_exec_cache_buffer_safe ram_size exec ->
  runner_sail_board_round_agrees ram_size exec sys.
Proof.
  intros Hrange Hrelated Hsafe.
  apply exec_sail_board_round_dispatch_sound; try assumption.
  now apply runner_sail_round_covered_from_cache_buffer.
Qed.

Definition runner_sail_exec_after ram_size rounds exec : ExecSysState :=
  Nat.iter rounds (fun state => snd (exec_sys_step (sail_rva20s64_board_config ram_size) state)) exec.

(** A finite run is simulated when its executable boundaries have empty
    I-caches and RAM-targeted buffered bytes. No source path is assumed. *)
Theorem runner_sail_finite_exec_from_cache_buffer ram_size rounds exec sys :
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  (forall n, (n < rounds)%nat ->
    runner_sail_exec_cache_buffer_safe ram_size (runner_sail_exec_after ram_size n exec)) ->
  exists next,
    sys_silent_steps (sail_rva20s64_board_config ram_size) sys next /\
    runner_state_agrees (runner_sail_exec_after ram_size rounds exec) next.
Proof.
  intros Hrange Hrelated. induction rounds as [|rounds IH]; intro Hsafe.
  - exists sys. split; [constructor|exact Hrelated].
  - destruct IH as (mid & Hprefix & Hmid); [intros n Hn; apply Hsafe; lia|].
    destruct (exec_sail_board_round_sound_from_cache_buffer ram_size
      (runner_sail_exec_after ram_size rounds exec) mid Hrange Hmid
      (Hsafe rounds (Nat.lt_succ_diag_r rounds)))
      as (next_exec & next_sys & Hrun & Hstep & Hnext).
    exists next_sys. split; [eapply RunnerSystemSchedule.sys_silent_steps_trans; eassumption |].
    change (runner_state_agrees
      (snd (exec_sys_step (sail_rva20s64_board_config ram_size)
        (runner_sail_exec_after ram_size rounds exec))) next_sys).
    now rewrite Hrun.
Qed.
