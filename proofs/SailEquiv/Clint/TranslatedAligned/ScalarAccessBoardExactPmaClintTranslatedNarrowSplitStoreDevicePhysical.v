(** * Generated permitted split CLINT store rejects its first byte or halfword *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed
  HartStateEquiv PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardExactPmaClintNarrowCheckedRead
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses ScalarAccessPmaRangeComposition
  ScalarAccessExecuteStore ScalarAccessGeometry ScalarAccessSourceGeometry
  ScalarAccessMmioStoreWidth ScalarAccessWriteLoop ScalarAccessWriteAnnounce MemMisalignedMacro
  ScalarAccessBoardExactPmaClintWordOddOffsetStoreFault
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowWindowPhysical
  ScalarAccessBoardExactPmaClintSplitWindowSource
  ScalarAccessBoardExactPmaClintSplitWindowPhysical.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition split_info := ST.Build_Phys_Mem_Access_Info ST.CanSplit 0.

Theorem scalar_exact_board_clint_translated_narrow_split_store_device pa w chunk (source : word64) cs priv sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let ps := pmp_sail_priv eff in
  let n := scalar_clint_window_split_count w chunk in
  scalar_clint_window_narrow_split pa w chunk ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (forall i, 0 <= i < Z.of_nat n ->
    pmp_check (csr_pmp cs) eff (bv_add_Z pa (i * width_bytes_Z chunk)) chunk AccStore = true) ->
  exists tea twrite,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) (width_bytes_Z w) ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) tea /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) (width_bytes_Z w) (scalar_store_payload w source) ps
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) twrite.
Proof.
  intros mem eff ps n Hscope Hhart Hregions Hpmp Hlegal Hallow.
  pose proof Hscope as (_ & Hchunk & Hrange & Halign & _).
  pose proof (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_counts pa w chunk Hscope) as Hcounts.
  cbv zeta in Hcounts. fold n in Hcounts.
  pose proof (scalar_clint_window_narrow_split_count pa w chunk Hscope) as Hn.
  fold n in Hn.
  pose proof (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_width_range chunk) as Hsize.
  destruct (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_sail_pma pa w true ps s mem Hrange Halign Hregions) as (tpma & Hpma).
  pose proof (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_sail_shape pa w chunk Hscope) as Hsplit.
  fold n in Hsplit.
  assert (Hperm : forall addr, pmp_check (csr_pmp cs) eff addr chunk AccStore = true ->
    exists trace, sail_run handle (Sail.pmpCheck (ST.Physaddr addr) (width_bytes_Z chunk) (ST.Store ST.Data) ps)
      (s, mem) None (s, mem) trace).
  { intros addr Hallowed.
    destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
      addr (width_bytes_Z chunk) eff AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (trace & Hrun).
    change (sail_run handle (Sail.pmpCheck (ST.Physaddr addr) (width_bytes_Z chunk) (ST.Store ST.Data) ps)
      (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff addr chunk AccStore))
      (s, mem) trace) in Hrun.
    rewrite Hallowed in Hrun. now exists trace. }
  assert (Hchunks : forall i, 0 <= i < Z.of_nat n ->
    let addr := ST.Physaddr (@add_vec_int 64 pa (i * width_bytes_Z chunk)) in
    exists tp tm,
      sail_run handle (Sail.pmpCheck addr (width_bytes_Z chunk) (ST.Store ST.Data) ps) (s, mem) None (s, mem) tp /\
      sail_run handle (Sail.within_mmio_writable addr (width_bytes_Z chunk)) (s, mem) true (s, mem) tm).
  { intros i Hi addr. unfold addr. rewrite sail_scalar_address_offset.
    destruct (Hperm _ (Hallow i Hi)) as (tp & Hp).
    pose proof (scalar_clint_window_split_chunk_range pa w chunk i Hscope Hi) as Hbounds.
    destruct (ScalarAccessBoardExactPmaClintNarrowWindowPhysical.scalar_clint_narrow_window_mmio_flag
      true (bv_add_Z pa (i * width_bytes_Z chunk)) chunk s mem Hbounds Hhart) as (tm & Hm).
    exists tp, tm. exact (conj Hp Hm). }
  assert (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs physical]. reflexivity. }
  destruct n as [|more]; [lia|].
  destruct (sail_scalar_mmio_announce_from_chunks handle Hnoextra (width_bytes_Z w) more (width_bytes_Z chunk)
    ps ST.PBMT_PMA pa (s, mem) split_info tpma Hpma Hsplit Hchunks) as (tea & Hea).
  destruct (Hchunks 0 ltac:(lia)) as (tpl & tml & Hpl & Hml).
  cbv beta iota zeta in Hpl, Hml.
  rewrite Z.mul_0_l, !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero in Hpl, Hml.
  destruct (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_mmio_reject_write pa chunk
    (@scalar_write_chunk (width_bytes_Z w) (width_bytes_Z chunk) (scalar_store_payload w source) 0)
    sys s Hchunk (scalar_clint_window_split_first_range pa w chunk Hscope) Hhart) as (td & Hd).
  destruct (ScalarAccessBoardExactPmaClintSplitWindowPhysical.scalar_clint_split_checked_first_write pa sys s ps (width_bytes_Z w)
    (Z.of_nat (Datatypes.S more)) (width_bytes_Z chunk) (scalar_store_payload w source)
    tpma tpl tml td Hcounts Hpma Hsplit Hpl Hml Hd) as (twrite & Hwrite).
  exists tea, (twrite ++ []). split; [exact Hea|].
  unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
  eapply sail_run_bind; [exact Hwrite|]. cbn beta iota zeta. constructor.
Qed.
