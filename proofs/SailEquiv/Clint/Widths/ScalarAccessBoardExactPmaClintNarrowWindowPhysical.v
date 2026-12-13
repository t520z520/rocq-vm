(** * Generated CLINT denial of byte and halfword MMIO across the full window *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed ScalarAccessPmaRangeComposition
  ScalarAccessGeometry ScalarAccessExecuteStore ScalarAccessBoardClintCheckedRead
  ScalarAccessBoardExactPmaClintNarrowWindowSource.

From RocqVMProofs.SailEquiv Require Import HartStateEquiv PmpEquiv ScalarAccessPmpScan
  Sv39EquivPmpScan ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaClintNarrowCheckedRead ScalarAccessBoardExactPmaClintNarrowCheckedWrite
  ScalarAccessMmioStoreWidth ScalarAccessWriteAnnounce MemComposition.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Lemma scalar_clint_window_within pa len s :
  scalar_clint_window pa len ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists trace, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr pa) len) s true s trace.
Proof.
  intros [Hlo Hhi] Hhart.
  unfold Sail.within_clint. change (negb Sail.plat_have_clint) with false.
  eexists. eapply SailRunNext; [reflexivity|]. cbn beta zeta. rewrite Hhart.
  change (@uint 64 (Z_to_bv 64 0)) with 0.
  change (@uint 64 Sail.plat_clint_base) with 0x02000000.
  change (@uint 64 Sail.plat_clint_size) with 0xC0000.
  cbn beta iota zeta.
  cbn [Z.geb Z.compare Sail.__id].
  rewrite ScalarAccessGeometry.scalar_uint64.
  assert (Hb : ((0x02000000 <=? bv_unsigned pa) &&
    (bv_unsigned pa + len <=? 0x020C0000)) = true).
  { apply Bool.andb_true_iff. split; now apply Z.leb_le. }
  unfold Sail.__id.
  change (33554432 + 786432) with 34340864.
  rewrite Hb. constructor.
Qed.

Lemma scalar_clint_narrow_window_mmio_load pa w sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  w = W1 \/ w = W2 -> scalar_clint_window pa (width_bytes_Z w) ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists trace, sail_run handle
    (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr pa) (width_bytes_Z w))
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace.
Proof.
  intros mem Hwidth Hrange Hhart.
  destruct (scalar_clint_window_within pa (width_bytes_Z w) s Hrange Hhart)
    as (twithin & Hwithin).
  assert (Hdevice : exists trace, sail_run (with_registers reject_effects)
    (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr pa) (width_bytes_Z w))
    s (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) s trace).
  { eexists. unfold Sail.mmio_read. eapply sail_run_bind; [exact Hwithin|].
    cbn beta iota. unfold Sail.clint_load.
    do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
    destruct Hwidth as [-> | ->];
      change (width_bytes_Z W1) with 1;
      change (width_bytes_Z W2) with 2;
      unfold Sail.__id;
      change (1 =? 4) with false;
      change (1 =? 8) with false;
      change (2 =? 4) with false;
      change (2 =? 8) with false;
      change (false || false) with false;
      rewrite !Bool.andb_false_r; constructor. }
  destruct Hdevice as (trace & Hdevice). exists trace.
  now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

Lemma scalar_clint_narrow_window_mmio_store pa w (source : word64) sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  w = W1 \/ w = W2 -> scalar_clint_window pa (width_bytes_Z w) ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists trace, sail_run handle
    (Sail.mmio_write (ST.Physaddr pa) (width_bytes_Z w) (scalar_store_payload w source))
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace.
Proof.
  intros mem Hwidth Hrange Hhart.
  destruct (scalar_clint_window_within pa (width_bytes_Z w) s Hrange Hhart)
    as (twithin & Hwithin).
  assert (Hdevice : exists trace, sail_run (with_registers reject_effects)
    (Sail.mmio_write (ST.Physaddr pa) (width_bytes_Z w) (scalar_store_payload w source))
    s (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) s trace).
  { eexists. unfold Sail.mmio_write. eapply sail_run_bind; [exact Hwithin|].
    cbn beta iota. unfold Sail.clint_store.
    do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
    destruct Hwidth as [-> | ->];
      change (width_bytes_Z W1) with 1;
      change (width_bytes_Z W2) with 2;
      unfold Sail.__id;
      change (1 =? 4) with false;
      change (1 =? 8) with false;
      change (2 =? 4) with false;
      change (2 =? 8) with false;
      change (false || false) with false;
      rewrite !Bool.andb_false_r; constructor. }
  destruct Hdevice as (trace & Hdevice). exists trace.
  now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

Local Lemma scalar_clint_narrow_window_mmio_flag (store : bool) pa w s mem :
  scalar_clint_window pa (width_bytes_Z w) ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists trace, sail_run handle
    ((if store then Sail.within_mmio_writable else Sail.within_mmio_readable)
      (ST.Physaddr pa) (width_bytes_Z w))
    (s, mem) true (s, mem) trace.
Proof.
  intros Hrange Hhart.
  destruct (scalar_clint_window_within pa (width_bytes_Z w) s Hrange Hhart) as (trace & Hwithin).
  exists (trace ++ []). destruct store.
  all: unfold Sail.within_mmio_writable, Sail.within_mmio_readable;
    cbn [Sail.get_config_rvfi]; unfold ST.Defs.or_boolM at 1.
  all: eapply sail_run_bind;
    [eapply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical; exact Hwithin
    |cbn beta iota zeta; constructor].
Qed.

Theorem scalar_exact_board_clint_narrow_window_checked_load_fault pa w cs priv tlb sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  let width := width_bytes_Z w in
  w = W1 \/ w = W2 ->
  scalar_clint_window pa width ->
  Z.rem (bv_unsigned pa) width = 0 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  exists trace,
    sail_run handle (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w
      [scalar_clint_window_load_fault_txn pa w] (LoadFault ExcLoadAccessFault pa tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_window_load_fault_txn pa w] sys sys.
Proof.
  intros mem eff width Hnarrow Hrange Hrem Hhart Hbare Hregions Hpmp Hlegal Hallow.
  destruct (scalar_exact_board_clint_narrow_window_source_load_fault pa w cs priv tlb sys
    Hnarrow Hrange Hrem Hbare Hallow) as (Hsource & Hbus).
  destruct (scalar_clint_narrow_window_mmio_load pa w sys s Hnarrow Hrange Hhart)
    as (tread & Hread).
  destruct (scalar_clint_narrow_window_mmio_flag false pa w s mem Hrange Hhart)
    as (tmmio & Hmmio).
  assert (Hsize : 0 < width <= 8).
  { unfold width. destruct Hnarrow as [-> | ->].
    - change (0 < 1 <= 8). lia.
    - change (0 < 2 <= 8). lia. }
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) width = true).
  { unfold Sail.is_aligned_paddr. rewrite ScalarAccessGeometry.scalar_uint64, Hrem. reflexivity. }
  assert (Hpma : pma_check_range cfg pa width AccLoad false false = Some pma_mmio_attrs).
  { apply scalar_clint_window_pma; [lia|exact Hrange|tauto]. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s false pa width
    ltac:(lia) Hregions Hsize) as (tpma & Hsail_pma).
  change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa width AccLoad false false = Some pma_mmio_attrs) in Hpma.
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Halign in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa width eff AccLoad Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (tpmp & Hpmp_run).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff pa w AccLoad))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hallow in Hpmp_run.
  pose proof (sail_split_misaligned_aligned pa w 0 ST.CannotSplit Hrem) as Hsplit.
  destruct (sail_checked_mem_read_clint_narrow_fault handle ltac:(intros T e [regs physical]; reflexivity)
    pa w (pmp_sail_priv eff) ST.PBMT_PMA (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)
    (ST.Physaddr pa, ST.E_Load_Access_Fault tt) _ tpmp tmmio tread
    Hnarrow Hpriority Hsplit Hpmp_run Hmmio Hread) as (trace & Hchecked).
  exists trace. split.
  - now apply sail_mem_read_clint_from_checked_fault.
  - exact (conj Hsource Hbus).
Qed.

Theorem scalar_exact_board_clint_narrow_window_checked_store_fault pa w (source : word64) cs priv tlb sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z w in
  w = W1 \/ w = W2 ->
  scalar_clint_window pa width ->
  Z.rem (bv_unsigned pa) width = 0 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  exists ea_trace write_trace,
    sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width (pmp_sail_priv eff)
      (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Ok tt) (s, mem) ea_trace /\
    sail_run handle (Sail.mem_write_value (ST.Physaddr pa) width (scalar_store_payload w source)
      (pmp_sail_priv eff) (ST.Store ST.Data) ST.PBMT_PMA false false false)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) write_trace /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb pa w (word_to_le_bytes w source)
      [scalar_clint_window_store_fault_txn pa w source] (StoreFault ExcStoreAccessFault pa [] tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_window_store_fault_txn pa w source] sys sys.
Proof.
  intros mem eff width Hnarrow Hrange Hrem Hhart Hbare Hregions Hpmp Hlegal Hallow.
  destruct (scalar_exact_board_clint_narrow_window_source_store_fault pa w source cs priv tlb sys
    Hnarrow Hrange Hrem Hbare Hallow) as (Hsource & Hbus).
  destruct (scalar_clint_narrow_window_mmio_store pa w source sys s Hnarrow Hrange Hhart)
    as (twrite & Hwrite).
  destruct (scalar_clint_narrow_window_mmio_flag true pa w s mem Hrange Hhart)
    as (tmmio & Hmmio).
  assert (Hsize : 0 < width <= 8).
  { unfold width. destruct Hnarrow as [-> | ->].
    - change (0 < 1 <= 8). lia.
    - change (0 < 2 <= 8). lia. }
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) width = true).
  { unfold Sail.is_aligned_paddr. rewrite ScalarAccessGeometry.scalar_uint64, Hrem. reflexivity. }
  assert (Hpma : pma_check_range cfg pa width AccStore false false = Some pma_mmio_attrs).
  { apply scalar_clint_window_pma; [lia|exact Hrange|tauto]. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s true pa width
    ltac:(lia) Hregions Hsize) as (tpma & Hsail_pma).
  change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa width AccStore false false = Some pma_mmio_attrs) in Hpma.
  cbv beta iota zeta in Hsail_pma. rewrite Hpma, Halign in Hsail_pma.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hsail_pma) as Hpma_physical.
  assert (Hpriority : sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Store ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) (tpma ++ [])).
  { unfold Sail.check_pma_with_pmp_priority.
    eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hpma_physical|constructor]. }
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa width eff AccStore Hpmp Hlegal ltac:(unfold bv_modulus; lia)) as (tpmp & Hpmp_run).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width (ST.Store ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccStore (pmp_check (csr_pmp cs) eff pa w AccStore))
    (s, mem) tpmp) in Hpmp_run.
  rewrite Hallow in Hpmp_run.
  pose proof (sail_split_misaligned_aligned pa w 0 ST.CannotSplit Hrem) as Hsplit.
  assert (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs physical]. reflexivity. }
  destruct (sail_mem_write_ea_mmio_single handle Hnoextra pa (pmp_sail_priv eff) ST.PBMT_PMA
    (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) w _ tpmp tmmio
    Halign Hpriority Hsplit Hpmp_run Hmmio) as (tea & Hea).
  destruct (sail_checked_mem_write_mmio_single_fault handle Hnoextra pa (pmp_sail_priv eff) ST.PBMT_PMA
    (s, mem) (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0) w (scalar_store_payload w source)
    (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt) _ tpmp tmmio twrite
    Halign Hpriority Hsplit Hpmp_run Hmmio Hwrite) as (tchecked & Hchecked).
  exists tea, (tchecked ++ []). split; [exact Hea|]. split.
  - unfold Sail.mem_write_value, Sail.mem_write_value_priv_meta.
    eapply sail_run_bind; [exact Hchecked |]. cbn beta iota zeta. constructor.
  - exact (conj Hsource Hbus).
Qed.
