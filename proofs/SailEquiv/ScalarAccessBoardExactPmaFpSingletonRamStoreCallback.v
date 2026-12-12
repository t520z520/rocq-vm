(** * Width-generic source FP stores whose only virtual fragment lands in RAM *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv ScalarAccessExecuteStore ScalarAccessFpStoreExecution
  ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaFpClintSplitStoreExecuteRoute
  ScalarAccessBoardExactPmaFp32VirtualWriteSuccessExecute
  ScalarAccessBoardExactPmaTranslation ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessVirtualEntry
  ScalarAccessSourceTranslation
  ScalarAccessBoardExactPmaTwoFragmentRamStore ScalarAccessSetupPmm
  ScalarAccessStoreMacro
  Sv39EquivWalkBody
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessPointerMask
  PmpEquiv ScalarAccessBoardExactPma ScalarAccessDirectTranslationCache SailMacro FenceEquiv.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamRange.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.

From RocqVMProofs.SailEquiv Require Import ScalarAccessVirtualRamStore
  ScalarAccessAlignedVirtualStore ScalarAccessDirectTranslationAlignmentEquality
  ScalarAccessMisalignedRam ScalarAccessSourceGeometry ScalarAccessAlignedRange.

Import ListNotations.
Open Scope Z_scope.

Local Definition fp_single_ram_board := sail_rva20s64_board_config 0x80000000.
Local Definition fp_single_ram_handle := sail_scalar_physical_effects fp_single_ram_board.


Theorem scalar_exact_board_fp_single_ram_store_callback `{FloatOps}
    h entry rom ram rs (src : freg_id) (imm : bv 12) fmt pa tlb_data walk :
  let board := fp_single_ram_board in
  let cfg := board_to_platform_cfg board 0 in
  let handle := fp_single_ram_handle in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let w := scalar_fp_access_width fmt in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let bytes := word_to_le_bytes w (read_freg h src) in
  let buffer := sbuf_enqueue_bytes_aux pa bytes in
  let final_ram := mem_write_bytes ram pa bytes in
  R_hart h entry ->
  R_scalar_direct_translation_cache (hart_tlb h) entry ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  scalar_pmm_disabled entry eff ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb_data) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa (width_bytes w) pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true ->
  exists translated execute_trace,
    store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes walk
      (StoreOk buffer tlb_data) /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      (scalar_drain_txns buffer) ram final_ram /\
    sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
      (entry, mem) Sail.RETIRE_SUCCESS (translated, mkSailPhysicalMemory rom final_ram)
      execute_trace /\
    R_hart (set_tlb h tlb_data) translated /\
    R_scalar_direct_translation_cache tlb_data translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r entry).
Proof.
  intros board cfg handle mem cs priv eff w va bytes buffer final_ram
    Hentry Hcache Hpaging Hsatp Hstatus Hlegal Hcontrols Hpmm HS
    Hplan Hsource Hwalk Hallow Hrange.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_paging_registers_from_hart h entry eff Hentry Hpaging Hsatp) as Hprofile.
  destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (sail_scalar_access_setup_from_pmm_profile board h entry mem true w rs imm
    Hentry Hstatus Hprofile HS Hpmm) as (t_info & t_addr & t_page & Hinfo & Haddress & Hpage).
  destruct (scalar_source_direct_translation_runs_sail board cfg h entry rom ram AccStore
    va walk pa tlb_data Hentry Hcache Hprofile Sv39PermStore
    (fun _ => Hukte) Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va entry ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 entry Hsize Hpma)
      (R_hart_pmp _ _ Hentry) Hlegal Hhtif) Hsource Hwalk)
    as (translated & t_trans & Htranslate & Htranslated & Hdata_cache & Hframe).
  assert (Htable : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000)
    by (rewrite Hframe by discriminate; exact Hpma).
  assert (Htranslated_htif : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base)
    translated = None) by (rewrite Hframe by discriminate; exact Hhtif).
  assert (Hlen : (1 <= width_bytes w <= 8)%nat).
  { destruct w; cbv [width_bytes]; lia. }
  destruct (scalar_exact_board_ram_range_permissions 0x80000000 translated pa
    (width_bytes w) true Hsize Hlen Hrange Htable)
    as (Hpma_ram & Hsail_pma & Hnowrap & Hclint & Hsig).
  set (payload := scalar_store_payload w (read_freg h src)).
  assert (Hpayload : bv_to_little_endian (Z.of_nat (width_bytes w)) 8 (bv_unsigned payload) = bytes).
  { unfold payload, bytes. exact (scalar_store_payload_agrees w (read_freg h src)). }
  destruct (scalar_virtual_ram_store_range_agrees board cfg translate_addr_direct cs priv
    (hart_tlb h) tlb_data entry translated rom ram va pa w payload ai pma_ram_attrs
    walk t_page t_trans eq_refl Hplan Hpage Hsource Htranslate Hsail_pma Hpma_ram eq_refl
    (R_hart_pmp _ _ Htranslated) Hlegal Hallow Hrange Hnowrap Htranslated_htif Hclint Hsig)
    as (t_priv & t_writes & Hranges & Hdrain & Hwrite).
  rewrite Hpayload in Hranges, Hdrain, Hwrite.
  assert (Hstore : store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h)
      va w bytes walk (StoreOk buffer tlb_data)).
  { destruct (is_aligned va w) eqn:Halign.
    - assert (Hpa : is_aligned pa w = true).
      { rewrite (scalar_direct_translation_alignment_eq _ _ _ _ _ _ _ _ _ w Hsource).
        exact Halign. }
      assert (Hcontains : range_contains (vb_ram_base board) (vb_ram_size board) pa w = true)
        by exact Hrange.
      destruct (store_scalar_aligned_range_ram_effect translate_addr_direct cfg cs priv
        (hart_tlb h) va pa w tlb_data walk ram (vb_ram_base board) (vb_ram_size board)
        pma_ram_attrs (read_freg h src) Halign Hpa Hsource Hpma_ram eq_refl Hallow Hcontains
        Hnowrap) as [Haligned _].
      exact Haligned.
    - exact (proj2 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
        (hart_tlb h) va w bytes walk (StoreOk buffer tlb_data) eq_refl Halign) Hranges). }
  assert (Hno_extra : forall T (error : ST.exception) st,
    handle T (SI.ExtraOutcome error) st = None).
  { intros T error [regs physical]. reflexivity. }
  pose proof (sail_vmem_write_explicit_success handle Hno_extra (ST.Regidx rs)
    (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w) ai (ST.Virtaddr va) payload
    (entry, mem) (entry, mem) (translated, mkSailPhysicalMemory rom final_ram)
    t_addr (t_priv ++ t_page ++ t_trans ++ t_writes) Haddress Hwrite) as Hexplicit.
  assert (Hvirtual : sail_run handle
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w) payload
      (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Ok true) (translated, mkSailPhysicalMemory rom final_ram)
    (t_info ++ t_addr ++ t_priv ++ t_page ++ t_trans ++ t_writes)).
  { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
    cbn beta. exact Hexplicit. }
  destruct fmt.
  - destruct (scalar_exact_board_fp32_execute_from_virtual_write_success
      h entry translated mem (mkSailPhysicalMemory rom final_ram) rs src imm _ Hentry Hvirtual)
      as (texec & Hexecute).
    exists translated, texec.
    exact (conj Hstore (conj Hdrain (conj Hexecute (conj Htranslated (conj Hdata_cache Hframe))))).
  - destruct (fp64_execute_from_virtual_write_success h entry mem translated
      (mkSailPhysicalMemory rom final_ram) rs src imm _ Hentry Hvirtual)
      as (texec & Hexecute).
    exists translated, texec.
    exact (conj Hstore (conj Hdrain (conj Hexecute (conj Htranslated (conj Hdata_cache Hframe))))).
Qed.
