(** * Physical store-conditional checks and commits through the exact board PMA *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import base gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart PMP Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  ScalarAccessBoardAtomicGeometry ScalarAccessBoardAtomicRamPolicy ScalarAccessScPma ScalarAccessBootPma
  ScalarAccessPmaRangeComposition ScalarAccessPmpScan Sv39EquivPmpScan
  ScalarAccessBoardScWrite ScalarAccessBoardScWriteEa ScalarAccessBoardScCheckedWrite
  ScalarAccessBoardScWriteW4 ScalarAccessBoardScRamEffects ScalarAccessBoardLrPma
  ScalarAccessBoardScWordExec ScalarAccessBoardScVmemWrite ScalarAccessBoardScVmemExec
  ScalarAccessBoardScExecuteAfterTranslation ScalarAccessBoardLrReservationState
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAtomicRam
  ScalarAccessBoardExactPmaRam ScalarAccessBoardExactPmaTranslation
  MemComposition RamWriteAdapter LrScEquiv XRegBridge SailPostlude ScalarAccessPaging.
Import ListNotations.

Open Scope Z_scope.

Theorem sail_exact_board_sc_ram_checks ram_size cs s rom ram pa aw priv aq rl :
  let board := sail_rva20s64_board_config ram_size in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  is_aligned pa w = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccStore = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  exists tpmp tpma,
    sail_run (sail_scalar_physical_effects board)
      (Sail.pmpCheck (ST.Physaddr pa) width kind (pmp_sail_priv priv))
      (s, mem) None (s, mem) tpmp /\
    sail_run (sail_scalar_physical_effects board)
      (Sail.pmaCheck (ST.Physaddr pa) width kind ST.PBMT_PMA true)
      (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) tpma.
Proof.
  intros board w width mem kind Hsize Hrange Halign Hrelated Hlegal Hallow Htable.
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + width <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Hwidth : 0 < width < 18446744073709551616) by (destruct aw; [change (0 < 4 < 18446744073709551616) | change (0 < 8 < 18446744073709551616)]; lia).
  destruct (sail_aligned_atomic_virtual_geometry pa aw Halign) as [Halign_virt _].
  assert (Halign_phys : Sail.is_aligned_paddr (ST.Physaddr pa) width = true) by exact Halign_virt.
  destruct (sail_exact_board_matching_ram_region ram_size s pa width Hsize ltac:(lia) Hlo Hhi Htable)
    as (region & Hregion & Hattrs).
  destruct (sail_sc_pma_check_selected s pa width aq rl region Hregion Halign_phys
    ltac:(rewrite Hattrs; reflexivity) ltac:(rewrite Hattrs; reflexivity)) as [tpma Hpma].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hpma) as Hpma'.
  destruct (sail_scalar_pmp_scan_from_table_on_board board rom cs s ram pa width priv AccStore
    Hrelated Hlegal ltac:(change (0 <= width < 18446744073709551616); lia)) as [tpmp Hpmp].
  change (sail_run (sail_scalar_physical_effects board)
    (Sail.pmpCheck (ST.Physaddr pa) width (ST.Store ST.Data) (pmp_sail_priv priv))
    (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) priv pa w AccStore))
    (s, mem) tpmp) in Hpmp.
  rewrite Hallow in Hpmp.
  assert (Hpmp' : sail_run (sail_scalar_physical_effects board)
      (Sail.pmpCheck (ST.Physaddr pa) width kind (pmp_sail_priv priv))
      (s, mem) None (s, mem) tpmp).
  { unfold kind. now rewrite sail_sc_pmp_check_is_store. }
  exists tpmp, tpma. exact (conj Hpmp' Hpma').
Qed.

Theorem sail_exact_board_sc_ram_phys_check ram_size cs s rom ram pa aw priv aq rl :
  let board := sail_rva20s64_board_config ram_size in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  is_aligned pa w = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccStore = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  exists trace, sail_run (sail_scalar_physical_effects board)
    (Sail.phys_access_check kind ST.PBMT_PMA (pmp_sail_priv priv) (ST.Physaddr pa) width true)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) trace.
Proof.
  intros board w width mem kind Hsize Hrange Halign Hrelated Hlegal Hallow Htable.
  destruct (sail_exact_board_sc_ram_checks ram_size cs s rom ram pa aw priv aq rl
    Hsize Hrange Halign Hrelated Hlegal Hallow Htable) as (tpmp & tpma & Hpmp & Hpma).
  exact (sail_sc_phys_access_check_success _ (ST.Physaddr pa) width aq rl
    (pmp_sail_priv priv) (s, mem) _ tpmp tpma Hpmp Hpma).
Qed.

Local Lemma sail_exact_board_sc_commit_checks ram_size cs s rom ram pa aw priv aq rl :
  let board := sail_rva20s64_board_config ram_size in
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  let info := ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0 in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa w = true ->
  is_aligned pa w = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa w AccStore = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists tpmp tcheck tmmio,
    sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width kind (pmp_sail_priv priv))
      (s, mem) None (s, mem) tpmp /\
    sail_run handle
      (Sail.check_pma_with_pmp_priority kind ST.PBMT_PMA (pmp_sail_priv priv) (ST.Physaddr pa) width true)
      (s, mem) (Values.Ok info) (s, mem) tcheck /\
    sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) width)
      (s, mem) false (s, mem) tmmio /\
    Sail.split_misaligned (ST.Physaddr pa) width 0 ST.CannotSplit = ST.returnM (1, width).
Proof.
  intros board w width mem handle kind info Hsize Hrange Halign Hrelated Hlegal Hpmp Htable Hhtif.
  destruct (sail_exact_board_sc_ram_checks ram_size cs s rom ram pa aw priv aq rl
    Hsize Hrange Halign Hrelated Hlegal Hpmp Htable) as (tpmp & tpma & Hpmp_run & Hpma_run).
  destruct (sail_lr_pma_priority_success handle kind ST.PBMT_PMA (pmp_sail_priv priv)
    (ST.Physaddr pa) width (s, mem) info tpma Hpma_run) as [tcheck Hcheck].
  assert (Hbounds : 0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + width <= 0x80000000 + ram_size).
  { unfold range_contains in Hrange. exact (bool_decide_eq_true_1 _ Hrange). }
  destruct Hbounds as [Hlo Hhi].
  assert (Hbounds_width : 0 <= width <= 8).
  { destruct aw; [change (0 <= 4 <= 8) | change (0 <= 8 <= 8)]; lia. }
  destruct (sail_within_mmio_writable_non_mmio_width (vb_ram_base board) (vb_ram_size board)
    s ram pa width Hbounds_width Hhtif
    ltac:(change (34340864 < bv_unsigned pa + width); lia)
    ltac:(change (201326624 < bv_unsigned pa + width); lia)) as [tmmio Hmmio].
  assert (Hsplit : Sail.split_misaligned (ST.Physaddr pa) width 0 ST.CannotSplit = ST.returnM (1, width)).
  { apply sail_split_misaligned_aligned.
    unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
    rewrite Z.rem_mod_nonneg; [exact Halign | apply bv_unsigned_in_range |].
    destruct aw; [change (0 < 4) | change (0 < 8)]; lia. }
  exists tpmp, tcheck, tmmio. split; [exact Hpmp_run|]. split; [exact Hcheck|].
  split; [|exact Hsplit].
  eapply ram_read_run_embeds_into_scalar_board with (sr := (s, ram)) (sr' := (s, ram)).
  exact Hmmio.
Qed.

Theorem sail_exact_board_sc_ram_w4_commit ram_size cs s rom ram pa priv aq rl
    (data : word32) :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory rom ram in
  let mem_final := mkSailPhysicalMemory rom
    (apply_ram_write ram (pa, W4, Z_to_bv 64 (bv_unsigned data))) in
  let handle := sail_scalar_physical_effects board in
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  let sailpriv := pmp_sail_priv priv in
  0 < ram_size <= 0x80000000 ->
  range_contains (vb_ram_base board) (vb_ram_size board) pa W4 = true ->
  is_aligned pa W4 = true ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) priv pa W4 AccStore = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  exists tea tw,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 4 sailpriv kind ST.PBMT_PMA
      (aq && rl) rl true) (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) 4 data sailpriv kind ST.PBMT_PMA
      (aq && rl) rl true) (s, mem) (Values.Ok true) (s, mem_final) tw.
Proof.
  intros board mem mem_final handle kind sailpriv Hsize Hrange Halign Hrelated Hlegal
    Hpmp Htable Hhtif.
  set (info := ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0).
  destruct (sail_exact_board_sc_commit_checks ram_size cs s rom ram pa AW4 priv aq rl
    Hsize Hrange Halign Hrelated Hlegal Hpmp Htable Hhtif)
    as (tpmp & tcheck & tmmio & Hpmp_run & Hcheck & Hmmio' & Hsplit).
  pose proof (sail_board_sc_announce_w4 board s mem aq rl pa) as Hannounce.
  destruct (sail_sc_mem_write_ea_w4 handle
    ltac:(intros T e [regs memory]; reflexivity) aq rl sailpriv ST.PBMT_PMA
    pa (s, mem) info tcheck tpmp tmmio _ Hcheck Hsplit Hpmp_run Hmmio' Hannounce)
    as [tea Hea].
  destruct (sail_board_checked_sc_ram_write_w4 board s mem aq rl sailpriv
    ST.PBMT_PMA pa info tcheck tpmp tmmio data Hrange Hcheck Hsplit Hpmp_run Hmmio')
    as [tw Hwrite].
  exists tea, (tw ++ []). split; [exact Hea |].
  unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
  eapply sail_run_bind; [exact Hwrite | constructor].
Qed.

Theorem sail_exact_board_sc_ram_w8_commit ram_size cs s rom ram pa priv aq rl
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
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions ram_size ->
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
  destruct (sail_exact_board_sc_commit_checks ram_size cs s rom ram pa AW8 priv aq rl
    Hsize Hrange Halign Hrelated Hlegal Hpmp Htable Hhtif)
    as (tpmp & tcheck & tmmio & Hpmp_run & Hcheck & Hmmio' & Hsplit).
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
