(** * Exact paged split LOAD stopping at a low-fragment PMP denial *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  HartStateEquiv ClockBridge PCBridge SailPhysicalBus SailScalarPhysicalBus
  Sv39EquivPmpScan RamChunks ScalarAccessSailPma
  ScalarAccessFaultAddress ScalarAccessTrapHandler ScalarAccessOrdinaryTrapHandler
  ScalarAccessReadRangeFaultSuccessTrace ScalarAccessPmpLoadRangeFault ScalarAccessSourceRamTrace
  ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad ScalarAccessMisalignedRam
  ScalarAccessVirtualReadSplitFault MemComposition
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange.

Import ListNotations.
Open Scope Z_scope.

(** Any legal fragment width is paired with Sail's checked RAM read loop.
    The read prefix may be nonempty. The denied physical chunk contributes
    its offset to the trap's virtual address and is never read. *)
Local Lemma scalar_exact_board_load_fragment_pmp_denied_served
    ram_size cs priv tlb tlb' s translated rom ram va pa fault len rest ai walk ttrans tfaultpage :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccLoad in
  let width := Z.of_nat len in
  let target := scalar_fault_address va pa fault in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) target in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  0 < ram_size <= 0x80000000 ->
  (1 <= len <= 8)%nat ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = Some fault ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tfaultpage ->
  exists reads prefix_len trace,
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb ((va, len) :: rest)
      (walk ++ reads) (LoadFault ExcLoadAccessFault target tlb') /\
    bus_txns_step bus (walk ++ reads) ram ram /\
    Forall scalar_ram_load_store_success (walk ++ reads) /\
    flat_map data_read_bytes reads = addressed_bytes pa (mem_read_bytes ram pa prefix_len) /\
    (prefix_len <= len)%nat /\
    sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros board cfg mem handle bus eff width target ctx outcome Hsize Hlen Htable Hhtif Hpriv Hgva Hpmp Hlegal
    Hrange Hdenied Hsource Hbus Htranslate Hfaultpage.
  destruct (scalar_exact_board_ram_range_permissions ram_size translated pa len false
    Hsize Hlen Hrange Htable) as (Hpma & _ & Hnowrap & Hclint & Hsig).
  assert (Hregions : Forall2 R_scalar_pma_region (cfg_regions cfg)
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated)).
  { rewrite Htable. exact (proj1 (scalar_exact_board_pma_tables_agree ram_size Hsize)). }
  pose proof Hrange as Hbounds.
  unfold sail_physical_byte_range in Hbounds.
  apply bool_decide_eq_true_1 in Hbounds as [Hlo Hhi].
  assert (Hvalid : paddr_valid pa = true).
  { unfold paddr_valid. apply bool_decide_true.
    change (bv_unsigned pa < 72057594037927936).
    change (bv_unsigned pa + width <= 0x80000000 + ram_size) in Hhi. lia. }
  destruct (scalar_ram_read_first_denied_prefix_success cs eff [] pa len pma_ram_attrs fault
      (vb_ram_base board) (vb_ram_size board) ram Hlen eq_refl Hdenied Hlo Hhi Hnowrap)
    as (reads & prefix_len & Hchunks & Hreads & Hsuccess & Hbytes & Hprefix).
  assert (Hranges : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    ((va, len) :: rest) (walk ++ reads) (LoadFault ExcLoadAccessFault target tlb')).
  { unfold target.
    eapply ScalarReadRangesAccessFault with (attrs := pma_ram_attrs) (fault := fault);
      [exact Hsource|exact Hpma|now left|exact Hchunks]. }
  destruct (scalar_load_pmp_range_fault_agrees board cfg translate_addr_direct
    cs priv tlb tlb' translated rom ram va pa fault len pma_ram_attrs walk reads
    Hlen Hsource Hpma eq_refl Hdenied Hchunks Hregions Hpmp Hlegal Hvalid Hrange Hnowrap Hhtif Hclint Hsig)
    as (tread & _ & Hphysical).
  change (sail_run handle
    (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (pmp_sail_priv eff)
      (ST.Physaddr pa) width false false false)
    (translated, mem) (Values.Err (ST.Physaddr fault, ST.E_Load_Access_Fault tt))
    (translated, mem) tread) in Hphysical.
  rewrite <- Hpriv in Htranslate, Hphysical.
  pose proof (sail_scalar_fault_address_paged handle ai va pa fault
    (translated, mem) tfaultpage Hfaultpage) as Haddress.
  assert (Hcontext : Sail.mem_exception_context (ST.E_Load_Access_Fault tt) target ai = ctx).
  { exact (scalar_fault_mem_context true false target ai Hgva). }
  assert (Herror : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_Load_Access_Fault tt) target ai)
    (translated, mem) outcome (translated, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, sail_priv_reg, sail_pc.
    rewrite Hcontext. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Herror as (ttrap & Htrap).
  exists reads, prefix_len, (ttrans ++ tread ++ tfaultpage ++ ttrap).
  split; [exact Hranges|].
  split; [eapply bus_txns_step_append; eassumption|].
  split.
  { apply Forall_app. split; [|exact Hsuccess].
    exact (scalar_direct_success_translation_load_store_trace
      cfg cs tlb priv AccLoad va walk pa tlb' Hsource). }
  split; [exact Hbytes|]. split; [exact Hprefix|].
  exact (sail_translate_and_read_scalar_physical_fault handle va pa fault width ai ST.PBMT_PMA tt
    (ST.E_Load_Access_Fault tt) target outcome (s, mem) (translated, mem) (translated, mem)
    (translated, mem) (translated, mem) ttrans tread tfaultpage ttrap Htranslate Hphysical Haddress Htrap).
Qed.

(** In a split LOAD, low-fragment denial stops the generated virtual access
    before its high translation and retains the successful low translation
    and all served reads before the denied PMP check. *)
Theorem scalar_exact_board_two_fragment_load_low_pmp_denied
    ram_size cs priv tlb tlb' s translated rom ram va pa fault w first ai walk
    tpaging ttrans tfaultpage :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccLoad in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let target := scalar_fault_address va pa fault in
  let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) target in
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) in
  0 < ram_size <= 0x80000000 ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat first) = true ->
  scalar_first_denied
    (scalar_physical_checks cs eff AccLoad pa (Z.to_nat first) pma_ram_attrs) = Some fault ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) tpaging ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tfaultpage ->
  exists reads prefix_len trace,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w (walk ++ reads)
      (LoadFault ExcLoadAccessFault target tlb') /\
    bus_txns_step bus (walk ++ reads) ram ram /\
    Forall scalar_ram_load_store_success (walk ++ reads) /\
    flat_map data_read_bytes reads = addressed_bytes pa (mem_read_bytes ram pa prefix_len) /\
    (prefix_len <= Z.to_nat first)%nat /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros board cfg mem handle bus eff width second va_high target ctx outcome Hsize Hfirst Hsplit Hactive Htable
    Hhtif Hpriv Hgva Hpmp Hlegal Hrange Hdenied Hsource Hbus Hpaging Htranslate Hfaultpage.
  assert (Hbound : width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
  assert (Hlen : Z.of_nat (Z.to_nat first) = first) by (apply Z2Nat.id; lia).
  assert (Hlen_range : (1 <= Z.to_nat first <= 8)%nat).
  { split; apply Nat2Z.inj_le; rewrite Hlen; lia. }
  destruct (scalar_exact_board_load_fragment_pmp_denied_served
    ram_size cs priv tlb tlb' s translated rom ram va pa fault (Z.to_nat first)
    [(va_high, Z.to_nat second)] ai walk ttrans tfaultpage
    Hsize Hlen_range Htable Hhtif Hpriv Hgva Hpmp Hlegal Hrange Hdenied Hsource Hbus
    Htranslate Hfaultpage)
    as (reads & prefix_len & tlow & Hranges & Hdata_bus & Hsuccess & Hbytes & Hprefix & Hlow).
  rewrite Hlen in Hlow.
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hplan).
  fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hmisaligned : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate Hplan. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as [pre Hpre].
  exists reads, prefix_len, (pre ++ tpaging ++ tlow). split.
  - apply (proj2 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      tlb va w (walk ++ reads) (LoadFault ExcLoadAccessFault target tlb') eq_refl Hmisaligned)).
    change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) (walk ++ reads)
      (LoadFault ExcLoadAccessFault target tlb')).
    rewrite Hactive, Hplan. exact Hranges.
  - split; [exact Hdata_bus|]. split; [exact Hsuccess|].
    split; [exact Hbytes|]. split; [exact Hprefix|].
    exact (sail_vmem_read_addr_two_fragments_low_fault handle
      ltac:(intros T e [regs memory]; reflexivity) (ST.Virtaddr va) w ai first
      (s, mem) (translated, mem) current outcome pre tpaging tlow
      Hfirst Hpre ltac:(apply MemComposition.memory_trigger_before_disabled)
      eq_refl Hsplit Hpaging Hlow).
Qed.
