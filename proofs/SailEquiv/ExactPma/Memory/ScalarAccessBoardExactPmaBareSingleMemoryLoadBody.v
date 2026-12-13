(** * Bare singleton data loads from RAM and boot ROM *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv Sv39EquivPmpScan
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation ScalarAccessDirectTranslationCache ScalarAccessBareTranslation
  ScalarAccessBoardExactPma ScalarAccessSetupPmm BoardMmioTrace
  ScalarAccessBoardExactPmaTranslatedMemoryReadRange ScalarAccessVirtualRead
  ScalarAccessSourceGeometry ScalarAccessReadRam RamChunks ScalarAccessAlignedSource
  ScalarAccessAlignedRange ScalarAccessBoardExactPmaBootRomReadPermissions
  ScalarAccessBoardExactPmaBootRomReadProjection ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaRamRange ScalarAccessBoardExactPmaBootRomReadRangeSource
  ScalarAccessBoardExactPmaTranslatedRangePairLoadBody ScalarAccessSourceBoardMacro.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_bare_single_memory_load_body
    from_rom h sys w imm rs :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let ram := sys_ram sys in
  let len := width_bytes w in
  translation_active cs eff = false ->
  scalar_exact_board_memory_read_range from_rom cs eff va len ->
  scalar_source_single_hart sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_translated_range_pair_body sys h w imm rs tlb
    (fun bytes _ devices =>
      bytes = mem_read_bytes (scalar_exact_board_read_image from_rom sys) va len /\ devices = []).
Proof.
  intros va cs priv tlb eff ram len Hactive Hadmitted Hsingle
    Hpaging Hsatp Hstatus Hlegal body Hhart Hcache HS Hpmm Hhartid Hclint
    [Hregions Hhtif Huser Hsse Hpbmt].
  set (mem := mkSailPhysicalMemory (sys_rom sys) ram).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  set (image := scalar_exact_board_read_image from_rom sys).
  set (bytes := mem_read_bytes image va len).
  pose proof (TransDirect_Bare cfg cs tlb priv AccLoad va Hactive) as Hsource.
  pose proof (scalar_paging_registers_from_hart h body eff Hhart Hpaging Hsatp) as Hprofile.
  destruct (sail_scalar_access_setup_from_pmm_profile board h body mem false w rs imm
    Hhart Hstatus Hprofile HS Hpmm) as (ti & ta & tp & Hinfo & Haddress & Hpage).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (body, mem) (translation_active cs eff) (body, mem) tp) in Hpage.
  rewrite Hactive in Hpage.
  destruct (sail_scalar_translate_bare board cs eff va (ST.Load ST.Data) body mem
    Hprofile Hactive eq_refl) as (ttrans & Htranslate).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000).
  { split; [reflexivity | apply Z.le_refl]. }
  assert (Hlen : (1 <= len <= 8)%nat) by (unfold len; destruct w; cbv [width_bytes]; lia).
  destruct (scalar_exact_board_translated_memory_read_range from_rom cs priv tlb tlb
    body body sys va va len ai [] ttrans Hlen eq_refl Hsource Htranslate
    Hregions Hhtif (R_hart_pmp _ _ Hhart) Hlegal Hadmitted Hsingle (BusTxns_Nil _ ram)
    (BusTxns_Nil _ sys))
    as (reads & tread & Hsource_read & Hbus & Hprojection & Hread).
  destruct (sail_scalar_virtual_ranges_agree va false w) as (first & second & Hsplit & _).
  assert (Hone : (false && (second >? 0))%bool = false) by reflexivity.
  set (reg := ST.R_Privilege ST.cur_privilege).
  assert (Hbefore : exists t, sail_run handle (ST.Defs.read_reg reg) (body, mem)
    (ST.register_lookup reg body) (body, mem) t).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hbefore as (tbefore & Hbefore).
  destruct (sail_vmem_read_addr_single_fragment handle ltac:(intros T e [regs physical]; reflexivity)
    (ST.Virtaddr va) w ai (ST.Physaddr va) (scalar_ram_read_payload image va len)
    (body, mem) (body, mem) _ _ false first second tbefore tp tread tbefore Hbefore
    ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl Hsplit Hone Hpage Hread
    Hbefore ltac:(apply MemComposition.memory_trigger_after_disabled)) as (trace & Hvirtual & _).
  assert (Hsource_data : exists suffix,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w suffix (LoadOk bytes tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) suffix sys sys /\
    board_mmio_trace board suffix = []).
  { destruct (is_aligned va w) eqn:Halign.
    - destruct from_rom.
      + change (scalar_first_denied (scalar_physical_checks cs eff AccLoad va len pma_rom_attrs) = None /\
          sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) va len = true) in Hadmitted.
        destruct Hadmitted as [Hallow Hrange].
        destruct (scalar_exact_board_boot_rom_read_permissions va len Hrange) as (Hpma & _ & _).
        destruct (scalar_aligned_range_checks_to_single_access cfg cs eff AccLoad va w pma_rom_attrs
          Halign Hpma Hallow) as [Hpma' Hpmp].
        set (suffix := [(BusLoad va w RData, BusOk (le_bytes_to_word64 bytes))]).
        assert (Hwidth_range : range_contains (vb_rom_base board) (vb_rom_size board) va w = true)
          by exact Hrange.
        assert (Hrom_bus : bus_txns_step (ram_bus_step (vb_rom_base board) (vb_rom_size board))
          suffix (sys_rom sys) (sys_rom sys)).
        { unfold suffix, bytes, image. simpl scalar_exact_board_read_image.
          econstructor; [exact (Ram_Load _ _ va w RData (sys_rom sys) Hwidth_range)|constructor]. }
        exists suffix. split.
        * unfold load_scalar_using. rewrite Halign, andb_false_r.
          rewrite MemComposition.split_access_chunks_aligned by now apply ScalarAccessAlignedSource.scalar_aligned_remainder.
          rewrite <- (app_nil_r suffix), <- (app_nil_r bytes).
          eapply LoadChunks_Step with (txns1 := suffix) (txns2 := [])
            (bs1 := bytes) (tlb1 := tlb) (res2 := LoadOk [] tlb).
          2: constructor.
          replace (LoadOk bytes tlb) with
            (LoadOk (word_to_le_bytes w (le_bytes_to_word64 bytes)) tlb)
            by (rewrite bytes_word_roundtrip; [reflexivity|apply length_mem_read_bytes]).
          exact (LoadChunk_IoOk translate_addr_direct cfg cs priv [] tlb va w [] va tlb
            pma_rom_attrs (le_bytes_to_word64 bytes) Hsource Hpmp Hpma' eq_refl eq_refl).
        * split.
          -- apply ScalarAccessBoardExactPmaBootRomReadRangeSource.scalar_exact_board_rom_reads_route;
               [|exact Hrom_bus].
             constructor; [exists va, w, (le_bytes_to_word64 bytes); split; reflexivity|constructor].
          -- apply (scalar_exact_board_rom_slave_reads_project_empty 0x80000000 suffix
               (sys_rom sys) (sys_rom sys)).
             ++ constructor; [exists va, w, (le_bytes_to_word64 bytes); split; reflexivity|constructor].
             ++ exact Hrom_bus.
      + change (scalar_first_denied (scalar_physical_checks cs eff AccLoad va len pma_ram_attrs) = None /\
          sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) va len = true) in Hadmitted.
        destruct Hadmitted as [Hallow Hrange].
        destruct (ScalarAccessBoardExactPmaRamRange.scalar_exact_board_ram_range_permissions
          0x80000000 body va len false Hsize Hlen Hrange Hregions) as (Hpma & _).
        destruct (load_scalar_aligned_range_ram_source translate_addr_direct cfg cs priv tlb
          va va w tlb [] ram (vb_ram_base board) (vb_ram_size board) pma_ram_attrs
          Halign Halign Hsource Hpma eq_refl Hallow Hrange) as [Hload Hread_bus].
        exists [ram_read_txn ram RData (va, w)].
        split; [exact Hload|].
        assert (Hroutable : scalar_ram_macro_requests board [ram_read_txn ram RData (va, w)]).
        { constructor; [split; [exact Hrange | constructor]|constructor]. }
        split.
        * pose proof (scalar_sail_board_ram_trace_routes 0x80000000 _ sys ram Hsingle
            Hroutable Hread_bus) as Hread_route.
          replace (scalar_source_board_ram sys ram) with sys in Hread_route by (unfold ram; destruct sys; reflexivity).
          exact Hread_route.
        * apply (sail_board_ram_traffic_projects_empty 0x80000000).
          constructor; [exact Hrange | constructor].
    - exists reads. split; [|exact (conj Hbus Hprojection)].
      unfold load_scalar_using. rewrite Halign.
      change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
        (scalar_virtual_ranges (translation_active cs eff) va w) reads
        (LoadOk bytes tlb)).
      rewrite Hactive. exact Hsource_read. }
  destruct Hsource_data as (suffix & Hload & Hroute_data & Hempty_data).
  exists body, bytes, suffix, [], ti, ta, trace.
  split; [exact (conj eq_refl eq_refl)|].
  replace (set_tlb h tlb) with h by (unfold tlb; destruct h; reflexivity).
  exact (conj (length_mem_read_bytes image va len) (conj Hinfo (conj Haddress
    (conj Hvirtual (conj Hload (conj Hroute_data (conj Hempty_data
      (conj Hhart (conj Hcache (fun _ _ => eq_refl)))))))))).
Qed.
