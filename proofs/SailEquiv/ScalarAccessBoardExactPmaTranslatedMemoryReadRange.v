(** * A translated range read from exact-board RAM or boot ROM *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  Sv39EquivPmpScan SailPhysicalBus SailScalarPhysicalBus RamChunks ScalarAccessReadRam
  ScalarAccessBoardExactPma ScalarAccessSourceBoardMacro BoardMmioTrace
  ScalarAccessBoardExactPmaTranslatedMmioProjection
  ScalarAccessBoardExactPmaTranslatedRamReadRange ScalarAccessBoardExactPmaTranslatedBootRomReadRange
  ScalarAccessBoardExactPmaBootRomReadPermissions
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_exact_board_read_image (from_rom : bool) sys :=
  if from_rom then sys_rom sys else sys_ram sys.

Definition scalar_exact_board_memory_read_range (from_rom : bool) cs eff pa len : Prop :=
  if from_rom then
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_rom_attrs) = None /\
    sail_physical_byte_range (vb_rom_base board) (vb_rom_size board) pa len = true
  else
    scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len pma_ram_attrs) = None /\
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true.

Theorem scalar_exact_board_translated_memory_read_range from_rom cs priv tlb tlb' s s' sys
    (va : vaddr) (pa : paddr) len ai walk translate_trace :
  let eff := effective_priv cs priv AccLoad in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := bus_route_step board (MasterHart 0) in
  let image := scalar_exact_board_read_image from_rom sys in
  (1 <= len <= 8)%nat ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s', mem) translate_trace ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s' =
    scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s' = None ->
  R_pmp cs s' ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_memory_read_range from_rom cs eff pa len ->
  scalar_source_single_hart sys ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk ram ram ->
  bus_txns_step bus walk sys sys ->
  exists reads trace,
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, len)] (walk ++ reads)
      (LoadOk (mem_read_bytes image pa len) tlb') /\
    bus_txns_step bus (walk ++ reads) sys sys /\
    board_mmio_trace board (walk ++ reads) = [] /\
    sail_run handle
      (Sail.translate_and_read_value (ST.Virtaddr va) (Z.of_nat len) (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok (ST.Physaddr pa, scalar_ram_read_payload image pa len))
      (s', mem) trace.
Proof.
  intros eff rom ram mem bus image Hlen Hpriv Hsource Htranslate Hregions Hhtif Hpmp Hlegal
    Hadmitted Hsingle Hwalk_ram Hwalk.
  destruct from_rom.
  - destruct Hadmitted as [Hallow Hrange].
    destruct (scalar_exact_board_boot_rom_read_permissions pa len Hrange) as (Hpma & _ & Hnowrap).
    destruct (scalar_exact_board_translated_boot_rom_range_agrees translate_addr_direct cs priv tlb
      tlb' s s' sys va pa len ai walk translate_trace Hlen Hpriv Hsource Htranslate
      Hregions Hpma Hpmp Hlegal Hallow Hrange Hnowrap Hhtif)
      as (reads & trail & Hreads & Hroute & Hempty & Hrun).
    assert (Hrouted : bus_txns_step bus (walk ++ reads) sys sys).
    { eapply bus_txns_step_append; [exact Hwalk | exact Hroute]. }
    assert (Hprojection : board_mmio_trace board (walk ++ reads) = []).
    { transitivity (board_mmio_trace board reads).
      - exact (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb' va pa
          AccLoad walk reads ram Hsource Hwalk_ram).
      - exact Hempty. }
    exists reads, (translate_trace ++ trail).
    exact (conj Hreads (conj Hrouted (conj Hprojection Hrun))).
  - destruct Hadmitted as [Hallow Hrange].
    exact (scalar_exact_board_translated_ram_read_range cs priv tlb tlb' s s' sys
      va pa len ai walk translate_trace Hlen Hpriv Hsource Htranslate Hregions Hhtif
      Hpmp Hlegal Hallow Hrange Hsingle Hwalk_ram).
Qed.

Lemma scalar_exact_board_translated_read_range_sizes va w len second :
  scalar_virtual_ranges true va w = [(va, len); second] ->
  (1 <= len <= 8)%nat /\ (1 <= snd second <= 8)%nat.
Proof.
  intro Hplan.
  destruct (scalar_paged_two_range_split va w len second Hplan)
    as (Hfirst & _ & Hsecond).
  rewrite Hsecond. cbn [snd].
  unfold width_bytes_Z in Hfirst.
  destruct w; cbn [width_bytes] in *; lia.
Qed.
