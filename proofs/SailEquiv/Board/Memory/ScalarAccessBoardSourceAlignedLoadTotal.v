(** * Classify aligned source LOADs on the scalar board *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR FloatOps Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MemComposition RamChunks
  RunnerSailReducedCoverage ScalarAccessAlignedSource ScalarAccessSourceRamTrace
  ScalarAccessSourceTranslationTotal ScalarAccessTranslatedAlignment.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_aligned_load_fault_from_chunk translate cfg cs priv sbuf tlb
    va w walk exc fault_va tlb' :
  is_aligned va w = true ->
  load_chunk_using translate cfg cs priv sbuf tlb va w walk (LoadFault exc fault_va tlb') ->
  load_scalar_using translate cfg cs priv sbuf tlb va w walk (LoadFault exc fault_va tlb').
Proof.
  intros Halign Hchunk. unfold load_scalar_using.
  rewrite Halign, andb_false_r, split_access_chunks_aligned
    by exact (ScalarAccessAlignedSource.scalar_aligned_remainder va w Halign).
  now apply LoadChunks_Fault.
Qed.

(** A direct translation supplies an executable walk, even when it faults.
    A permitted I/O load retains its physical request for the device route. *)
Theorem scalar_sail_board_source_aligned_load_total ram_size hid cs priv tlb va w ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let eff := effective_priv cs priv AccLoad in
  0 < ram_size <= 0x80000000 ->
  is_aligned va w = true ->
  exists walk translated,
    translate_addr_direct cfg cs tlb priv AccLoad va walk translated /\
    bus_txns_step bus walk ram ram /\
    Forall scalar_ram_load_store_success walk /\
    match translated with
    | TransFault exc =>
        load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk
          (LoadFault exc va tlb)
    | TransOk pa tlb' =>
        is_aligned pa w = true /\
        (((pmp_check (csr_pmp cs) eff pa w AccLoad = false \/
           pma_check_access cfg pa w AccLoad false false = None) /\
          load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk
            (LoadFault ExcLoadAccessFault va tlb')) \/
         (pmp_check (csr_pmp cs) eff pa w AccLoad = true /\
          exists attrs, pma_check_access cfg pa w AccLoad false false = Some attrs /\
            ((pma_mem_type attrs = MainMemory /\
              range_contains base size pa w = true /\
              let data := walk ++ [ram_read_txn ram RData (pa, w)] in
              load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data
                (LoadOk (mem_read_bytes ram pa (width_bytes w)) tlb') /\
              bus_txns_step bus data ram ram /\
              Forall scalar_ram_load_store_success data) \/
             pma_mem_type attrs = IOMemory)))
    end.
Proof.
  intros board cfg base size bus eff Hsize Halign.
  destruct (scalar_sail_board_direct_translation_total ram_size hid cs tlb priv
    AccLoad va ram Hsize) as (walk & result & Htrans & Hwalk & Hloads).
  exists walk, result. split; [exact Htrans|]. split; [exact Hwalk|].
  split; [exact Hloads|].
  destruct result as [pa tlb'|exc].
  2: { apply scalar_aligned_load_fault_from_chunk; [exact Halign|].
       exact (LoadChunk_TransFault translate_addr_direct cfg cs priv [] tlb va w walk exc Htrans). }
  split.
  { exact (translate_addr_direct_success_preserves_alignment cfg cs tlb priv AccLoad
      va walk pa tlb' w Htrans Halign). }
  assert (Hfault :
    (pmp_check (csr_pmp cs) eff pa w AccLoad = false \/
     pma_check_access cfg pa w AccLoad false false = None) ->
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk
      (LoadFault ExcLoadAccessFault va tlb')).
  { intro Hdenied. apply scalar_aligned_load_fault_from_chunk; [exact Halign|].
    eapply LoadChunk_PmpPmaFault; [exact Htrans|exact Hdenied]. }
  destruct (pmp_check (csr_pmp cs) eff pa w AccLoad) eqn:Hpmp.
  2: { left. split; [now left|]. apply Hfault. left. first [exact Hpmp|reflexivity]. }
  destruct (pma_check_access cfg pa w AccLoad false false) as [attrs|] eqn:Hpma.
  2: { left. split; [now right|]. apply Hfault. right. first [exact Hpma|reflexivity]. }
  right. split; [reflexivity|]. exists attrs. split; [reflexivity|].
  destruct (pma_mem_type attrs) eqn:Hmem; [left|now right].
  assert (Hrange : range_contains base size pa w = true).
  { change (bool_decide (0x80000000 <= bv_unsigned pa /\
      bv_unsigned pa + width_bytes_Z w <= 0x80000000 + ram_size) = true).
    apply bool_decide_true.
    exact (runner_sail_main_memory_pma_bounds ram_size hid pa (width_bytes_Z w)
      AccLoad false false attrs Hpma Hmem). }
  destruct (load_scalar_aligned_ram_source translate_addr_direct cfg cs priv tlb va pa w tlb'
    walk ram base size attrs Halign Htrans Hpmp Hpma Hmem Hrange) as [Hload Hread].
  split; [reflexivity|]. split; [exact Hrange|].
  cbn beta zeta. split; [exact Hload|]. split.
  - exact (bus_txns_step_append bus walk [ram_read_txn ram RData (pa, w)] ram ram ram Hwalk Hread).
  - apply Forall_app. split; [exact Hloads|].
    constructor; [apply scalar_ram_read_txn_success|constructor].
Qed.

(** A matched fetch and selected data result determine the precise labeled
    source step, including the complete concatenated RAM trace. *)
Theorem scalar_direct_load_step_from_fetch `{FloatOps}
    cfg irqs mtime h fetch data len raw tlb ic w signed rd rs imm result base size ram :
  let va := bv_add (read_xreg h rs) imm in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_direct cfg h fetch (FetchOk len raw (Some (I_Load w signed rd rs imm)) tlb ic) ->
  load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) (hart_sbuf h)
    tlb va w data result ->
  bus_txns_step (ram_bus_step base size) fetch ram ram ->
  bus_txns_step (ram_bus_step base size) data ram ram ->
  bus_txns_step (ram_bus_step base size) (fetch ++ data) ram ram /\
  match result with
  | LoadOk bytes tlb' =>
      let value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
      hart_step_direct_labeled cfg irqs mtime h (HRetired, HBus (fetch ++ data))
        (retire_to (write_xreg (set_icache (set_tlb h tlb') ic) rd value)
          (bv_add_Z (hart_pc h) len))
  | LoadFault exc fault_va tlb' =>
      hart_step_direct_labeled cfg irqs mtime h
        (HTrap false (exception_code exc) fault_va, HBus (fetch ++ data))
        (apply_trap (set_icache (set_tlb h tlb') ic) false (exception_code exc) fault_va)
  end.
Proof.
  intros va Hwait Hnone Hfetch Hload Hfetch_bus Hdata_bus.
  split; [eapply bus_txns_step_append; eassumption|].
  destruct result as [bytes tlb'|exc fault_va tlb']; unfold hart_step_direct_labeled.
  - eapply StepUsing_Load; [exact Hwait|exact Hnone|exact Hfetch|exact Hload].
  - eapply StepUsing_LoadFault; [exact Hwait|exact Hnone|exact Hfetch|exact Hload].
Qed.
