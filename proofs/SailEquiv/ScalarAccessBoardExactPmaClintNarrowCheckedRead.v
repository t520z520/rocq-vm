(** * Checked aligned byte and halfword MMIO fault propagation *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailEarlyReturn Sv39EquivWalkRun ScalarAccessBoardClintCheckedRead
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardExactPmaClintNarrowLoadFault
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessPmaRangeComposition PmpEquiv ScalarAccessPmpScan Sv39EquivPmpScan MemComposition
  PCBridge ScalarAccessBoardExactPmaBareLoadDenial ScalarAccessFaultAddress
  ScalarAccessPaging ScalarAccessBareTranslation ScalarAccessVirtualRead ScalarAccessSourceGeometry
  ScalarAccessOrdinaryTrapHandler ScalarAccessTrapHandler ClockBridge HartStateEquiv.
From RocqVM.Base Require Import Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_checked_mem_read_clint_narrow_fault {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (pa : paddr) (w : AccessWidth) (priv : ST.Privilege) (pbmt : ST.page_based_mem_type)
    (state : S) (info : ST.Phys_Mem_Access_Info) fault tpma tpmp tmmio tread :
  let width := width_bytes_Z w in
  w = W1 \/ w = W2 ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) width false)
    state (Values.Ok info) state tpma ->
  Sail.split_misaligned (ST.Physaddr pa) width (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, width) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) width (ST.Load ST.Data) priv)
    state None state tpmp ->
  sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) width)
    state true state tmmio ->
  sail_run handle (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr pa) width)
    state (Values.Err fault) state tread ->
  exists trace, sail_run handle
    (Sail.checked_mem_read (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) width false false false false)
    state (Values.Err fault) state trace.
Proof.
  cbn zeta. intros [-> | ->] Hpma Hsplit Hpmp Hmmio Hread.
  all: eexists; unfold Sail.checked_mem_read.
  all: eapply run_lift_then_catch; [exact no_extra | exact Hpma |].
  all: cbn beta iota zeta; rewrite mr_bind_return.
  all: rewrite Hsplit, mr_lift_return, mr_bind_return.
  all: cbn beta iota zeta.
  all: cbn [Sail.misaligned_order Sail.sys_misaligned_order_decreasing Sail.read_kind_of_flags].
  all: rewrite mr_lift_return, mr_bind_return.
  all: cbn beta iota zeta.
  all: cbn [ST.Defs.untilMT ST.Defs.untilMT' ST.Defs.Zwf_guarded].
  all: rewrite ScalarAccessBoardClintCheckedRead.scalar_clint_assert_true, mr_lift_return, mr_bind_return.
  all: cbn [Sail.bits_of_physaddr].
  all: first [change (0 * 1) with 0 | change (0 * 2) with 0].
  all: rewrite !ScalarAccessBoardClintCheckedRead.scalar_clint_checked_add_zero.
  all: eapply run_lift_then_catch3; [exact no_extra | exact Hpmp |].
  all: cbn beta iota zeta; rewrite mr_seq_return.
  all: eapply run_lift_then_catch3; [exact no_extra | exact Hmmio |].
  all: cbn beta iota zeta.
  all: eapply ScalarAccessBoardClintCheckedRead.scalar_clint_run_lift_then_catch4;
    [exact no_extra | exact Hread | constructor].
Qed.

Theorem sail_mem_read_clint_from_checked_fault {S} (handle : effect_handler_on S)
    (pa : paddr) width priv pbmt state fault trace :
  sail_run handle
    (Sail.checked_mem_read (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) width false false false false)
    state (Values.Err fault) state trace ->
  sail_run handle
    (Sail.mem_read (ST.Load ST.Data) pbmt priv (ST.Physaddr pa) width false false false)
    state (Values.Err fault) state trace.
Proof.
  intro Hread.
  replace trace with ((trace ++ []) ++ []) by now rewrite !app_nil_r.
  unfold Sail.mem_read, Sail.mem_read_priv_meta.
  cbn beta iota zeta.
  eapply sail_run_bind with (tr1 := trace ++ []) (tr2 := []).
  - eapply sail_run_bind with (tr1 := trace) (tr2 := []); [exact Hread | constructor].
  - constructor.
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma scalar_clint_narrow_within_mmio target w s mem :
  w = W1 \/ w = W2 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists trace, sail_run handle
    (Sail.within_mmio_readable (ST.Physaddr (scalar_clint_word_address target)) (width_bytes_Z w))
    (s, mem) true (s, mem) trace.
Proof.
  intros Hnarrow Hhart.
  assert (Hwithin : exists trace, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr (scalar_clint_word_address target)) (width_bytes_Z w))
    s true s trace).
  { unfold Sail.within_clint.
    change (negb Sail.plat_have_clint) with false.
    eexists. eapply SailRunNext; [reflexivity|].
    cbn beta zeta. rewrite Hhart.
    destruct Hnarrow as [-> | ->]; destruct target as [|compare high];
      try (destruct compare, high); constructor. }
  destruct Hwithin as (trace & Hwithin).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hwithin) as Hphysical.
  exists (trace ++ []). unfold Sail.within_mmio_readable. cbn [Sail.get_config_rvfi].
  unfold ST.Defs.or_boolM at 1. eapply sail_run_bind; [exact Hphysical|].
  cbn beta iota zeta. constructor.
Qed.

Theorem scalar_exact_board_clint_narrow_checked_load_fault target w cs priv tlb sys s :
  let pa := scalar_clint_word_address target in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  let width := width_bytes_Z w in
  w = W1 \/ w = W2 ->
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
      [scalar_clint_narrow_load_fault_txn target w] (LoadFault ExcLoadAccessFault pa tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_narrow_load_fault_txn target w] sys sys.
Proof.
  intros pa mem eff width Hnarrow Hhart Hbare Hregions Hpmp Hlegal Hallow.
  destruct (scalar_exact_board_clint_narrow_load_fault_body target w cs priv tlb sys s
      Hnarrow Hhart Hbare Hallow) as (tread & Hread & Hsource & Hbus).
  destruct (scalar_clint_narrow_within_mmio target w s mem Hnarrow Hhart) as (tmmio & Hmmio).
  assert (Hsize : 0 < width <= 8).
  { unfold width. destruct Hnarrow as [-> | ->].
    - change (0 < 1 <= 8). lia.
    - change (0 < 2 <= 8). lia. }
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) width = true).
  { unfold pa, width. destruct Hnarrow as [-> | ->]; destruct target as [|compare high];
      try (destruct compare, high); reflexivity. }
  assert (Hrem : Z.rem (bv_unsigned pa) width = 0).
  { unfold pa, width. destruct Hnarrow as [-> | ->]; destruct target as [|compare high];
      try (destruct compare, high); reflexivity. }
  assert (Hpma : pma_check_range cfg pa width AccLoad false false = Some pma_mmio_attrs).
  { unfold pa, width. destruct Hnarrow as [-> | ->]; destruct target as [|compare high];
      try (destruct compare, high); reflexivity. }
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

Theorem scalar_exact_board_clint_narrow_virtual_load_fault target w cs priv tlb sys s :
  let pa := scalar_clint_word_address target in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let eff := effective_priv cs priv AccLoad in
  let width := width_bytes_Z w in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let context := scalar_address_exception_context (ST.E_Load_Access_Fault tt) pa in
  w = W1 \/ w = W2 ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  scalar_paging_registers cs eff s ->
  translation_active cs eff = false ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
  exists trace,
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr pa) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg s, context, sail_pc s)))
      (s, mem) trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w
      [scalar_clint_narrow_load_fault_txn target w] (LoadFault ExcLoadAccessFault pa tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      [scalar_clint_narrow_load_fault_txn target w] sys sys.
Proof.
  intros pa mem eff width ai context Hnarrow Hhart Hprofile Hbare Hregions Hpmp Hlegal Hallow.
  destruct (scalar_exact_board_clint_narrow_checked_load_fault target w cs priv tlb sys s
    Hnarrow Hhart Hbare Hregions Hpmp Hlegal Hallow) as (tread & Hread & Hsource & Hbus).
  destruct (sail_scalar_translate_bare board cs eff pa (ST.Load ST.Data) s mem
    Hprofile Hbare eq_refl) as (ttrans & Htrans).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff s Hprofile) as (tpage & Hpage).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) (translation_active cs eff) (s, mem) tpage) in Hpage.
  rewrite Hbare in Hpage.
  destruct (sail_bare_load_fragment_fault_address board s mem ai pa pa tpage Hpage)
    as (taddr & Haddr).
  set (current := ST.register_lookup sail_priv_reg s).
  set (outcome := ST.Trap (current, context, sail_pc s)).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  assert (Hcontext : Sail.mem_exception_context (ST.E_Load_Access_Fault tt) pa ai = context)
    by exact (scalar_fault_mem_context true false pa ai Hgva).
  assert (Herror : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_Load_Access_Fault tt) pa ai) (s, mem) outcome (s, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, current, sail_priv_reg, sail_pc.
    rewrite Hcontext. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Herror as (ttrap & Htrap).
  pose proof (sail_translate_and_read_scalar_physical_fault handle pa pa pa width ai ST.PBMT_PMA tt
    (ST.E_Load_Access_Fault tt) pa outcome (s, mem) (s, mem) (s, mem) (s, mem) (s, mem)
    ttrans tread taddr ttrap Htrans Hread Haddr Htrap) as Hfragment.
  destruct (sail_scalar_virtual_ranges_agree pa false w) as (first & second & Hsplit & _).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as (pre & Hpre).
  exists (pre ++ tpage ++ (ttrans ++ tread ++ taddr ++ ttrap)). split.
  - exact (sail_vmem_read_addr_single_fragment_fault handle
      ltac:(intros T e [regs memory]; reflexivity) (ST.Virtaddr pa) w ai
      (s, mem) (s, mem) current false first second outcome pre tpage
      (ttrans ++ tread ++ taddr ++ ttrap) Hpre
      ltac:(apply MemComposition.memory_trigger_before_disabled)
      eq_refl Hsplit eq_refl Hpage Hfragment).
  - exact (conj Hsource Hbus).
Qed.
