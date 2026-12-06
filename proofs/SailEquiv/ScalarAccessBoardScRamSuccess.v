(** * Successful generated SC.D announcement and commit on configured RAM *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR Hart PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed RamWriteAdapter
  ScalarAccessBootPma ScalarAccessBoardLrPma ScalarAccessBoardScRamPolicy
  ScalarAccessBoardScRamEffects ScalarAccessBoardScCheckedWrite ScalarAccessBoardScWriteEa
  ScalarAccessBoardClintCheckedRead MemComposition Sv39EquivPmpScan.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_board_sc_ram_w8_commit_from_profile ram_size cs s rom ram pa priv aq rl
    (data : word64) :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  let mem_final := mkSailPhysicalMemory rom (mem_write_bytes ram pa (word_to_le_bytes W8 data)) in
  let handle := sail_scalar_physical_effects board in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  let sailpriv := pmp_sail_priv priv in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W8 = true ->
  is_aligned pa W8 = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa W8 AccStore = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = sail_rva20s64_pma_regions ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists tea tw,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 8 sailpriv kind ST.PBMT_PMA
      (aq && rl) rl true) (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) 8 data sailpriv kind ST.PBMT_PMA
      (aq && rl) rl true) (s, mem) (Values.Ok true) (s, mem_final) tw.
Proof.
  intros board mem mem_final handle kind sailpriv Hsize Hrange Halign Hrelated Hlegal
    Hpmp Htable Hhtif.
  set (info := ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0).
  destruct (sail_board_sc_ram_checks_from_profile ram_size cs s rom ram pa AW8 priv aq rl
    Hsize Hrange Halign Hrelated Hlegal Hpmp Htable)
    as (tpmp & tpma & Hpmp_run & Hpma_run).
  destruct (sail_lr_pma_priority_success handle kind ST.PBMT_PMA sailpriv (ST.Physaddr pa)
    8 (s, mem) info tpma Hpma_run) as [tcheck Hcheck].
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) 8 0 ST.CannotSplit =
      ST.returnM (1, 8)).
  { apply ScalarAccessBoardClintCheckedRead.scalar_clint_split_aligned8.
    unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
    rewrite Z.rem_mod_nonneg; [exact Halign | |lia].
    apply bv_unsigned_in_range. }
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + 8 <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  destruct (sail_within_mmio_writable_non_mmio_width (vb_ram_base board) (vb_ram_size board)
    s ram pa 8 ltac:(lia) Hhtif
    ltac:(change (34340864 < bv_unsigned pa + 8); lia)
    ltac:(change (201326624 < bv_unsigned pa + 8); lia)) as [tmmio Hmmio].
  assert (Hmmio' : sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 8)
    (s, mem) false (s, mem) tmmio).
  { eapply ram_read_run_embeds_into_scalar_board with (sr := (s, ram)) (sr' := (s, ram)).
    exact Hmmio. }
  pose proof (sail_board_sc_announce_w8 board s mem aq rl pa) as Hannounce.
  destruct (sail_sc_mem_write_ea_w8 handle ltac:(intros T e [regs memory]; reflexivity)
    aq rl sailpriv ST.PBMT_PMA pa (s, mem) info tcheck tpmp tmmio _
    Hcheck Hsplit Hpmp_run Hmmio' Hannounce) as [te Hea].
  destruct (sail_board_checked_sc_ram_write_w8 board s mem aq rl sailpriv ST.PBMT_PMA
    pa info tcheck tpmp tmmio data Hrange Hcheck Hsplit Hpmp_run Hmmio') as [tw Hwrite].
  rewrite Z_to_bv_bv_unsigned in Hwrite.
  exists te, (tw ++ []). split; [exact Hea |].
  unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
  eapply sail_run_bind; [exact Hwrite | constructor].
Qed.
