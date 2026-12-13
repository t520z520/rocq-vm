(** * Reflect an actual paged LOAD protection error after address translation *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv PCBridge ClockBridge
  Sv39EquivPmpScan ScalarAccessBoardExactPma ScalarAccessBoardExactPmaRamRange
  ScalarAccessPaging ScalarAccessTranslatedRamRead
  ScalarAccessVirtualPmaDenial ScalarAccessOrdinaryTrapHandler
  ScalarAccessBoardExactPmaLoadFragmentDenial ScalarAccessBoardExactPmaLoadFragmentPmpDenial.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_paged_read_protection_error_reflects
    ram_size cs priv tlb tlb' s translated rom ram va pa (len : nat) rest ai
    walk translate_trace paging_trace error final trace :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory rom ram in
  0 < ram_size <= 0x80000000 ->
  (1 <= len <= 8)%nat ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions ram_size ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  Sail.access_is_gva ai = false ->
  R_pmp cs translated ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None \/
   sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true) ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  bus_txns_step bus walk ram ram ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) translate_trace ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) paging_trace ->
  sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va) (Z.of_nat len)
      (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Err error) final trace ->
  exists txns target,
    let ctx := scalar_address_exception_context (ST.E_Load_Access_Fault tt) target in
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb ((va, len) :: rest) txns
      (LoadFault ExcLoadAccessFault target tlb') /\
    bus_txns_step bus txns ram ram /\
    error = ST.Trap (ST.register_lookup sail_priv_reg translated, ctx, sail_pc translated) /\
    final = (translated, mem) /\
    ((pma_check_range cfg pa (Z.of_nat len) AccLoad false false = None /\ target = va /\ txns = walk) \/
     exists fault reads,
       scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = Some fault /\
       target = scalar_fault_address va pa fault /\ txns = walk ++ reads /\
       sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true).
Proof.
  intros board cfg handle bus eff mem Hsize Hlen Htable Hhtif Hpriv Hgva Hpmp Hlegal
    [Hpma|Hrange] Hsource Hserved Htranslate Hpaging Hactual.
  - assert (Hwidth : 0 < Z.of_nat len <= 8) by lia.
    destruct (scalar_exact_board_load_fragment_pma_denied ram_size cs priv tlb tlb'
      s translated rom ram va pa len rest ai walk translate_trace paging_trace
      Hsize Hwidth Htable Hpriv Hgva Hpmp Hlegal Hpma Hsource Htranslate Hpaging)
      as (expected_trace & Hfault & _ & Hexpected).
    destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hexpected)
      as (Hresult & Hfinal & _).
    injection Hresult as Herror.
    exists walk, va.
    split; [exact Hfault|]. split; [exact Hserved|]. split; [exact Herror|].
    exact (conj Hfinal (or_introl (conj Hpma (conj eq_refl eq_refl)))).
  - destruct (scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs))
      as [fault|] eqn:Hdenied.
    + destruct (scalar_exact_board_load_fragment_pmp_denied ram_size cs priv tlb tlb'
        s translated rom ram va pa fault len rest ai walk translate_trace paging_trace
        Hsize Hlen Htable Hhtif Hpriv Hgva Hpmp Hlegal Hrange Hdenied Hsource Hserved Htranslate Hpaging)
        as (reads & prefix_len & expected_trace & Hfault & Hbus & _ & _ & Hexpected).
      destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hexpected)
        as (Hresult & Hfinal & _).
      injection Hresult as Herror.
      exists (walk ++ reads), (scalar_fault_address va pa fault).
      split; [exact Hfault|]. split; [exact Hbus|]. split; [exact Herror|]. split; [exact Hfinal|].
      right. exists fault, reads. exact (conj eq_refl (conj eq_refl (conj eq_refl Hrange))).
    + destruct (scalar_exact_board_ram_range_permissions ram_size translated pa len false
        Hsize Hlen Hrange Htable) as (Hpma & Hsail_pma & Hnowrap & Hclint & Hsig).
      destruct (scalar_translated_ram_range_agrees board cfg translate_addr_direct cs priv tlb tlb'
        s translated rom ram va pa len ai pma_ram_attrs walk translate_trace
        Hlen Hpriv Hsource Htranslate Hsail_pma Hpma eq_refl Hpmp Hlegal Hdenied Hrange
        Hnowrap Hhtif Hclint Hsig) as (reads & expected_trace & _ & _ & Hexpected).
      destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hactual Hexpected) as (Hresult & _ & _).
      discriminate Hresult.
Qed.
