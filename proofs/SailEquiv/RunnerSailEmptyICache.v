(** * Runner rounds preserve the empty I-cache used at the board boundary *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner FastMem.
From RocqVMProofs.SailEquiv Require Import RunnerSystemSchedule RunnerICacheFrame
  RunnerSailCoveredRounds RunnerSailReducedCoverage RunnerSailStoreBufferInvariant RunnerRamSound.

Import ListNotations.
Open Scope Z_scope.

Definition runner_hart_empty_icache hid (exec : ExecSysState) : Prop :=
  forall h, esys_harts exec !! hid = Some h -> hart_icache h = ∅.

Local Lemma runner_write_xreg_preserves_icache h rd value :
  hart_icache (write_xreg h rd value) = hart_icache h.
Proof. unfold write_xreg. destruct (bool_decide (bv_unsigned rd = 0)); reflexivity. Qed.

Local Lemma runner_apply_trap_preserves_icache h irq code value :
  hart_icache (apply_trap h irq code value) = hart_icache h.
Proof.
  unfold apply_trap. destruct (take_trap (hart_csr h) (hart_priv h) (hart_pc h) irq code value)
    as [[mode pc] cs]. reflexivity.
Qed.

Local Lemma runner_wfi_wait_preserves_icache irqs time h :
  hart_icache (step_waiting_wfi irqs time h) = hart_icache h.
Proof.
  unfold step_waiting_wfi.
  destruct (bool_decide (pending_interrupts (hart_csr h) irqs time <> Z_to_bv 64 0));
    [reflexivity|].
  destruct (irq_exit_wfi irqs); [|reflexivity].
  destruct (wfi_tw_fault h); [apply runner_apply_trap_preserves_icache|reflexivity].
Qed.

Local Lemma runner_wfi_entry_preserves_icache cfg h len :
  hart_icache (enter_wfi cfg h len) = hart_icache h.
Proof. unfold enter_wfi. destruct (cfg_wfi_is_nop cfg); reflexivity. Qed.

(** Stop splitting as soon as the runner has selected its commit record. *)
Local Ltac runner_split_icache_commit :=
  repeat match goal with
  | |- context [esys_harts (match ?decision with _ => _ end)] =>
      destruct decision; cbn beta iota zeta
  end.

Local Ltac runner_finish_icache_commit :=
  cbn [esys_harts]; rewrite lookup_insert_eq; intros [= <-];
  repeat progress (
    cbn [retire_to retire_csr_to set_csr set_pc set_tlb set_icache set_sbuf set_reservation
      write_freg hart_icache];
    rewrite ?runner_write_xreg_preserves_icache, ?runner_apply_trap_preserves_icache,
      ?runner_wfi_wait_preserves_icache, ?runner_wfi_entry_preserves_icache);
  first [reflexivity | assumption].

Theorem exec_hart_step_preserves_own_empty_icache board hid exec :
  runner_hart_empty_icache hid exec ->
  runner_hart_empty_icache hid (exec_hart_step board hid exec).
Proof.
  unfold runner_hart_empty_icache. intros Hsafe new_h.
  unfold exec_hart_step, exec_hart_step_with_wfi_exit.
  destruct (esys_harts exec !! hid) as [h|] eqn:Hfind.
  2: { intro Hlookup. try rewrite Hfind in Hlookup. discriminate. }
  assert (Hcache : hart_icache h = ∅) by (apply Hsafe; first [exact Hfind | reflexivity]).
  cbn beta iota zeta.
  destruct (hart_sbuf h) as [|entry rest].
  2: { runner_split_icache_commit. all: runner_finish_icache_commit. }
  destruct (hart_wait h).
  { runner_finish_icache_commit. }
  destruct (select_pending_interrupt (hart_csr h) (hart_priv h)
    (with_wfi_exit (exec_derive_irqs board exec hid) false) (clint_mtime (esys_clint exec))).
  { runner_finish_icache_commit. }
  destruct (exec_fetch_instr board (board_to_platform_cfg board hid) (MasterHart hid) h exec)
    as [[len raw decoded tlb ic|exc va tlb] fetched] eqn:Hfetch.
  2: { runner_finish_icache_commit. }
  pose proof (exec_fetch_instr_preserves_icache _ _ _ _ _ _ _ _ _ _ _ Hfetch) as Hic.
  rewrite Hcache in Hic. subst ic. destruct decoded as [instruction|].
  2: { runner_finish_icache_commit. }
  destruct instruction; cbn beta iota zeta.
  all: runner_split_icache_commit.
  all: runner_finish_icache_commit.
Qed.

Theorem exec_sail_board_step_preserves_empty_icache ram_size exec :
  runner_hart_empty_icache 0%nat exec ->
  runner_hart_empty_icache 0%nat (snd (exec_sys_step (sail_rva20s64_board_config ram_size) exec)).
Proof.
  intro Hcache. change (runner_hart_empty_icache 0%nat
    (runner_exec_clint_tick (exec_hart_step (sail_rva20s64_board_config ram_size) 0%nat exec))).
  exact (exec_hart_step_preserves_own_empty_icache (sail_rva20s64_board_config ram_size) 0%nat exec Hcache).
Qed.

Lemma runner_sail_exec_after_preserves_empty_icache ram_size rounds exec :
  runner_hart_empty_icache 0%nat exec ->
  runner_hart_empty_icache 0%nat (runner_sail_exec_after ram_size rounds exec).
Proof.
  intro Hcache. induction rounds as [|rounds IH]; [exact Hcache|].
  change (runner_hart_empty_icache 0%nat
    (snd (exec_sys_step (sail_rva20s64_board_config ram_size)
      (runner_sail_exec_after ram_size rounds exec)))).
  now apply exec_sail_board_step_preserves_empty_icache.
Qed.

Corollary runner_sail_finite_exec_from_initial_cache_buffer ram_size rounds exec sys :
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_state_agrees exec sys ->
  runner_sail_source_buffers_in_ram ram_size sys ->
  runner_hart_empty_icache 0%nat exec ->
  exists next,
    sys_silent_steps (sail_rva20s64_board_config ram_size) sys next /\
    runner_state_agrees (runner_sail_exec_after ram_size rounds exec) next.
Proof.
  intros Hrange Hrel Hbuffers Hcache.
  apply runner_sail_finite_exec_from_empty_icache; try assumption.
  intros n h Hn Hlookup.
  exact (runner_sail_exec_after_preserves_empty_icache ram_size n exec Hcache h Hlookup).
Qed.

Local Lemma runner_init_harts_have_empty_cache_buffer n entry_pc dtb hid h :
  init_harts_map n entry_pc dtb !! hid = Some h ->
  hart_icache h = ∅ /\ hart_sbuf h = [].
Proof.
  induction n as [|n IH]; cbn [init_harts_map].
  - rewrite lookup_empty. discriminate.
  - destruct (decide (n = hid)) as [<-|Hne].
    + rewrite lookup_insert_eq. intros [= <-]. split; reflexivity.
    + rewrite lookup_insert_ne by exact Hne. exact IH.
Qed.

Theorem runner_sail_finite_exec_from_init ram_size rounds entry_pc dtb ram_init
    rom_mem ram_mem disk_mem disk_sectors :
  let board := sail_rva20s64_board_config ram_size in
  let exec := init_exec_sys_state board entry_pc rom_mem ram_mem disk_mem disk_sectors in
  let sys := init_sys_state board entry_pc dtb ram_init ∅ disk_sectors in
  0x80000000 + ram_size <= bv_modulus 64 ->
  runner_memory_agrees rom_mem
    (load_bytes_at (Z_to_bv 64 (vb_dtb_addr board)) dtb empty_rom) ->
  runner_memory_agrees ram_mem ram_init ->
  exists next, sys_silent_steps board sys next /\
    runner_state_agrees (runner_sail_exec_after ram_size rounds exec) next.
Proof.
  intros board exec sys Hrange Hrom Hram.
  apply runner_sail_finite_exec_from_initial_cache_buffer; [exact Hrange | | |].
  - constructor; simpl; try reflexivity; assumption.
  - intros hid h Hlookup.
    destruct (runner_init_harts_have_empty_cache_buffer _ _ _ _ _ Hlookup) as [_ ->].
    constructor.
  - intros h Hlookup.
    exact (proj1 (runner_init_harts_have_empty_cache_buffer _ _ _ _ _ Hlookup)).
Qed.

Corollary runner_sail_finite_exec_from_images ram_size rounds entry_pc dtb image disk_mem disk_sectors :
  let board := sail_rva20s64_board_config ram_size in
  let rom_mem := fmem_write_bytes (fmem_create 0x1000 0x1000) 0x1000 dtb in
  let ram_mem := fmem_write_bytes (fmem_create 0x80000000 ram_size) 0x80000000 image in
  let ram_init := load_bytes_at (Z_to_bv 64 0x80000000) image empty_ram in
  let exec := init_exec_sys_state board entry_pc rom_mem ram_mem disk_mem disk_sectors in
  let sys := init_sys_state board entry_pc dtb ram_init ∅ disk_sectors in
  0x80000000 + ram_size <= bv_modulus 64 ->
  Z.of_nat (length dtb) <= 0x1000 ->
  Z.of_nat (length image) <= ram_size ->
  exists next, sys_silent_steps board sys next /\
    runner_state_agrees (runner_sail_exec_after ram_size rounds exec) next.
Proof.
  intros board rom_mem ram_mem ram_init exec sys Hnowrap Hdtb Himage.
  eapply runner_sail_finite_exec_from_init; [exact Hnowrap | |].
  - unfold rom_mem, board. change (runner_memory_agrees
      (fmem_write_bytes (fmem_create 0x1000 0x1000) (bv_unsigned (Z_to_bv 64 0x1000)) dtb)
      (mem_write_bytes empty_rom (Z_to_bv 64 0x1000) dtb)).
    apply runner_write_bytes_agree.
    + intro pa. unfold fmem_create, fmem_read_byte, empty_rom. first [reflexivity | now rewrite !lookup_empty].
    + change (0x1000 + Z.of_nat (length dtb) <= 18446744073709551616). lia.
  - unfold ram_mem, ram_init. change (runner_memory_agrees
      (fmem_write_bytes (fmem_create 0x80000000 ram_size) (bv_unsigned (Z_to_bv 64 0x80000000)) image)
      (mem_write_bytes empty_ram (Z_to_bv 64 0x80000000) image)).
    apply runner_write_bytes_agree.
    + intro pa. unfold fmem_create, fmem_read_byte, empty_ram. first [reflexivity | now rewrite !lookup_empty].
    + change (0x80000000 + Z.of_nat (length image) <= bv_modulus 64). lia.
Qed.
