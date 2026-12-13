(** * Adapt raw integer split-store walks to the generated virtual write fault *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv ScalarAccessDirectTranslationCache
  PmpEquiv ScalarAccessBoardExactPmaReachableDataProfile Sv39EquivPmpScan
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessBoardExactPmaTranslation Sv39EquivWalkBody
  FenceEquiv PCBridge ScalarAccessOrdinaryTrapHandler
  ScalarAccessSourceRamTrace ScalarAccessSourceTranslation ScalarAccessBoardExactPmaStoreTranslationContext
  ScalarAccessBoardExactPmaTwoFragmentRamStoreFault ScalarAccessExecuteStore
  ScalarAccessPointerMask ScalarAccessStoreMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Local Definition raw_integer_store_board := sail_rva20s64_board_config 0x80000000.
Local Definition raw_integer_store_handle :=
  sail_scalar_physical_effects raw_integer_store_board.

(** The raw integer version of the FP split-store walk callback. It retains
    the exact generic byte payload, including signed/unsigned source widths,
    and returns the committed low fragment together with the generated
    [vmem_write_addr] translation-fault run. *)
Theorem scalar_exact_board_raw_integer_ram_low_high_translation_fault_from_walks
    h mid_tlb entry rom ram va pa_low w first (source : bv 64) exc
    (walk_low walk_high : list BusTxn) :
  let ram_size := 0x80000000 in
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let base := vb_ram_base board in
  let size := vb_ram_size board in
  let bus := ram_bus_step base size in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let data := scalar_store_payload w source in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let bytes := word_to_le_bytes w source in
  let low_bytes := firstn len_low bytes in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
  let mid_mem := mkSailPhysicalMemory rom mid_ram in
  let txns := List.app (List.app walk_low
    (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes))) walk_high in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  R_hart h entry ->
  R_scalar_direct_translation_cache tlb entry ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_sv39_controls ram_size entry ->
  is_aligned va w = false ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
  bus_txns_step bus walk_low ram ram ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low len_low pma_ram_attrs) = None ->
  sail_physical_byte_range base size pa_low len_low = true ->
  translate_addr_direct cfg cs mid_tlb priv AccStore va_high walk_high (TransFault exc) ->
  bus_txns_step bus walk_high mid_ram mid_ram ->
  exists mid exception trace,
    R_hart (set_tlb h mid_tlb) mid /\
    R_scalar_direct_translation_cache mid_tlb mid /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r mid = ST.register_lookup r entry) /\
    scalar_address_exception exc exception /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes txns
      (StoreFault exc va_high [] mid_tlb) /\
    bus_txns_step bus (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)) ram mid_ram /\
    bus_txns_step bus txns ram mid_ram /\
    Forall scalar_ram_load_store_success txns /\
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width data (ST.Store ST.Data) ai false false false)
      (entry, mem)
      (Values.Err (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg mid,
        scalar_address_exception_context exception va_high, sail_pc mid)))
      (mid, mid_mem) trace.
Proof.
  intros ram_size board cfg handle mem base size bus cs priv tlb eff data width second va_high len_low
    bytes low_bytes mid_ram mid_mem txns ai Hentry Hcache Hpaging Hsatp Hlegal Hcontrols
    Halign Hfirst Hsplit Hactive Hlow Hwalk_low Hallow Hrange Hhigh Hwalk_high.
  assert (Hsize : 0 < ram_size <= 0x80000000) by (unfold ram_size; lia).
  pose proof (scalar_paging_registers_from_hart h entry eff Hentry Hpaging Hsatp) as Hregisters.
  pose proof Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
  destruct (scalar_source_direct_translation_runs_sail_with_trace board cfg h entry rom ram
    AccStore va walk_low pa_low mid_tlb Hentry Hcache Hregisters Sv39PermStore
    (fun _ => Hukte) Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired ram_size 0 cs va entry ram
      (scalar_exact_board_pte_pma_regions ram_size 0 entry Hsize Hpma)
      (R_hart_pmp _ _ Hentry) Hlegal Hhtif) Hlow Hwalk_low)
    as (mid_low & t_low & Hrun_low & _ & Hmid_low & Hmid_low_cache & Hframe_low).
  pose proof (scalar_exact_board_sv39_controls_after_translation ram_size entry mid_low
    Hframe_low Hcontrols) as Hmid_controls.
  destruct (scalar_exact_board_store_translation_fault_context
    (set_tlb h mid_tlb) mid_low rom mid_ram va_high walk_high exc
    Hmid_low Hmid_low_cache Hmid_controls Hpaging Hsatp Hlegal Hhigh Hwalk_high)
    as (exception & t_high & Hkind & Hrun_high & _).
  destruct (sail_scalar_is_vmem_active_board board mem cs eff entry Hregisters) as [t_page Hpage].
  rewrite Hactive in Hpage.
  assert (Hpayload : data = scalar_store_payload w source).
  { reflexivity. }
  assert (Hbytes : bv_to_little_endian width 8 (bv_unsigned data) =
      word_to_le_bytes w source).
  { unfold data, width. apply scalar_store_payload_agrees. }
  unfold mid_ram, low_bytes, bytes in Hwalk_high.
  rewrite <- Hbytes in Hwalk_high.
  unfold mid_mem, mid_ram, low_bytes, bytes in Hrun_high.
  rewrite <- Hbytes in Hrun_high.
  destruct (scalar_exact_board_two_fragment_store_high_translation_fault
    ram_size cs priv tlb mid_tlb entry mid_low mid_low rom ram va pa_low w first ai data exc exception
    walk_low walk_high t_page t_low t_high Hsize Halign Hfirst Hsplit Hactive eq_refl Hpage Hlow
    Hwalk_low Hrun_low (scalar_exact_board_sv39_pma _ _ Hmid_controls)
    (scalar_exact_board_sv39_htif _ _ Hmid_controls) (R_hart_pmp _ _ Hmid_low)
    Hlegal Hallow Hrange Hhigh Hwalk_high Hkind Hrun_high)
    as (trace & Hstore & Hdrain & Hbus & Hsafe & _ & Hrun).
  exists mid_low, exception, trace.
  cbn [handle cfg bus mid_mem bytes txns low_bytes mid_ram va_high width] in *.
  unfold width in Hbytes.
  rewrite Hbytes in Hstore, Hdrain, Hbus, Hsafe, Hrun.
  rewrite app_assoc in Hstore, Hbus, Hsafe.
  split; [exact Hmid_low|].
  split; [exact Hmid_low_cache|].
  split; [intros r Hneq; exact (Hframe_low r Hneq)|].
  split; [exact Hkind|].
  split; [cbn [low_bytes len_low bytes cfg board txns va_high]; exact Hstore|].
  split; [unfold bus, mid_ram; exact Hdrain|].
  split; [unfold bus, txns, mid_ram; exact Hbus|].
  split; [unfold txns; exact Hsafe|].
  unfold handle, mid_mem, mid_ram, width; exact Hrun.
Qed.
