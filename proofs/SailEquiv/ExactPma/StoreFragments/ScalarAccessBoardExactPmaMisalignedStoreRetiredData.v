(** * Reflect successful singleton or split scalar STORE data with its cache effect *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv FenceEquiv ICacheBoundary
  ScalarAccessRamStoreICacheValues ScalarAccessSourceRamTrace
  ScalarAccessDirectTranslationCache ScalarAccessPaging ScalarPagingProfilePreservation
  SatpModePreservation ScalarMstatusModePreservation ScalarAccessPointerMask Sv39EquivPmpScan
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaStoreExecuteReflect
  ScalarAccessBoardExactPmaSplitStoreExecuteReflect ScalarAccessBoardExactPmaSplitStoreWriteReflect
  ScalarAccessBoardExactPmaStoreErrorOrigin ScalarAccessExecuteStore ScalarAccessStoreMacro.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_misaligned_store_retired_data h s rom ram va w bytes ic final : Prop :=
  exists data_tlb buffer data_txns before_drains final_ram body,
    store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] (hart_tlb h)
      va w bytes data_txns (StoreOk buffer data_tlb) /\
    bus_txns_step bus data_txns ram before_drains /\
    bus_txns_step bus (scalar_drain_txns buffer) before_drains final_ram /\
    Forall scalar_ram_load_store_success (data_txns ++ scalar_drain_txns buffer) /\
    final = (body, mkSailPhysicalMemory rom final_ram) /\
    R_hart (set_tlb h data_tlb) body /\
    R_scalar_direct_translation_cache data_tlb body /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r s) /\
    icache_byte_matches_ram final_ram ic.

Definition scalar_exact_board_misaligned_store_ram_cache_policy h ram va bytes ic (split : option Z) : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  match split with
  | None =>
    forall pa walk tlb',
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
      bus_txns_step bus walk ram ram ->
      0x80000000 <= bv_unsigned pa /\
      Forall (scalar_ram_store_txn_icache_compatible ic)
        (scalar_drain_txns (sbuf_enqueue_bytes_aux pa bytes))
  | Some first =>
    scalar_exact_board_split_store_ram_base h ram va first bytes /\
    forall pa_low walk_low mid_tlb,
      let low_bytes := firstn (Z.to_nat first) bytes in
      let mid_ram := mem_write_bytes ram pa_low low_bytes in
      translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
      bus_txns_step bus walk_low ram ram ->
      Forall (scalar_ram_store_txn_icache_compatible ic)
        (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)) /\
      forall pa_high walk_high final_tlb,
        translate_addr_direct cfg cs mid_tlb priv AccStore (@add_vec_int 64 va first) walk_high
          (TransOk pa_high final_tlb) ->
        bus_txns_step bus walk_high mid_ram mid_ram ->
        Forall (scalar_ram_store_txn_icache_compatible ic)
          (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_high (skipn (Z.to_nat first) bytes)))
  end.

Definition scalar_exact_board_misaligned_store_retired_route h ram va w bytes ic (split : option Z) : Prop :=
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  match split with
  | None =>
    scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] /\
    scalar_exact_board_misaligned_store_ram_cache_policy h ram va bytes ic None
  | Some first =>
    0 < first < width_bytes_Z w /\
    @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
      ST.returnM (first, width_bytes_Z w - first) /\
    translation_active cs eff = true /\
    scalar_exact_board_misaligned_store_ram_cache_policy h ram va bytes ic (Some first)
  end.

Theorem scalar_exact_board_misaligned_store_retired_data_from_actual
    h s rom ram w rs1 rs2 (imm : bv 12) ic split final trace :
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled s eff ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = false ->
  icache_byte_matches_ram ram ic ->
  scalar_exact_board_misaligned_store_retired_route h ram va w bytes ic split ->
  sail_run handle (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1) (width_bytes_Z w))
    (s, mem) Sail.RETIRE_SUCCESS final trace ->
  scalar_exact_board_misaligned_store_retired_data h s rom ram va w bytes ic final.
Proof.
  intros va bytes mem cs priv eff Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Hmisaligned Hcoherent Hroute Hrun.
  assert (Hsuccessful : forall error t_virtual,
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (scalar_store_payload w (read_xreg h rs2)) (ST.Store ST.Data) false false false)
      (s, mem) (Values.Err error) final t_virtual ->
    Sail.RETIRE_SUCCESS = error -> False).
  { intros error t_virtual Hbad Hequal.
    destruct (scalar_exact_board_store_virtual_error_is_trap 0x80000000 h s mem rs1 imm w
      (scalar_store_payload w (read_xreg h rs2)) error final t_virtual
      Hhart Hpaging Hsatp Hstatus Hpmm Hbad) as (fault_priv & ctx & fault_pc & Hshape).
    rewrite Hshape in Hequal. discriminate Hequal. }
  destruct split as [first|].
  - destruct Hroute as (Hbounds & Hsplit & Hactive & Hram & Hcompatible).
    destruct (scalar_exact_board_split_store_execute_reflects h s rom ram w rs1 rs2 imm
      first Sail.RETIRE_SUCCESS final trace Hhart Hcache Hpaging Hsatp Hstatus Hpmm
      Hcontrols Hlegal Hbounds Hsplit Hactive Hram Hrun)
      as [(_ & _ & _ & Hreflection) | (error & t_bad & Hbad & Hequal)].
    2: { exact (False_rect _ (Hsuccessful error t_bad Hbad Hequal)). }
    destruct Hreflection as (pa_low & pa_high & mid_regs & body & mid_tlb & data_tlb & walk_low & walk_high
      & Hlow & Hwalk_low & Hdrain_low & Hhigh & Hwalk_high & Hstore & Hdata_bus & Hdrain &
      _ & Hsafe & Hfinal & _ & _ & Hrelated & Hbody_cache & Hframe).
    set (low_bytes := firstn (Z.to_nat first) bytes).
    set (high_bytes := skipn (Z.to_nat first) bytes).
    set (low_drain := scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)).
    set (buffer := sbuf_enqueue_bytes_aux pa_high high_bytes).
    set (before_drains := mem_write_bytes ram pa_low low_bytes).
    set (final_ram := mem_write_bytes before_drains pa_high high_bytes).
    destruct (Hcompatible pa_low walk_low mid_tlb Hlow Hwalk_low)
      as (Hcompatible_low & Hcompatible_high).
    pose proof (scalar_ram_store_txns_preserve_icache_from_values
      (vb_ram_base board) (vb_ram_size board) low_drain ram before_drains ic
      Hdrain_low Hcoherent Hcompatible_low) as Hcoherent_before.
    pose proof (scalar_ram_store_txns_preserve_icache_from_values
      (vb_ram_base board) (vb_ram_size board) (scalar_drain_txns buffer) before_drains final_ram ic
      Hdrain Hcoherent_before (Hcompatible_high pa_high walk_high data_tlb Hhigh Hwalk_high))
      as Hcoherent_final.
    exists data_tlb, buffer, (walk_low ++ low_drain ++ walk_high), before_drains, final_ram, body.
    exact (conj Hstore (conj Hdata_bus (conj Hdrain (conj Hsafe (conj Hfinal
      (conj Hrelated (conj Hbody_cache (conj Hframe Hcoherent_final)))))))).
  - destruct Hroute as (Hranges & Hcompatible).
    destruct (scalar_exact_board_single_fragment_store_execute_reflects h s rom ram w rs1 rs2 imm
      Sail.RETIRE_SUCCESS final trace Hhart Hcache Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal
      Hmisaligned Hranges (fun pa walk tlb Ht Hw => proj1 (Hcompatible pa walk tlb Ht Hw)) Hrun)
      as [(pa & body & data_tlb & walk & Htranslate & Hwalk & Hstore & Hdrain
        & _ & _ & Hfinal & Hrelated & Hbody_cache & Hframe) | (error & t_bad & Hbad & Hequal)].
    2: { exact (False_rect _ (Hsuccessful error t_bad Hbad Hequal)). }
    set (buffer := sbuf_enqueue_bytes_aux pa bytes).
    set (final_ram := mem_write_bytes ram pa bytes).
    pose proof (scalar_ram_store_txns_preserve_icache_from_values
      (vb_ram_base board) (vb_ram_size board) (scalar_drain_txns buffer) ram final_ram ic
      Hdrain Hcoherent (proj2 (Hcompatible pa walk data_tlb Htranslate Hwalk))) as Hcoherent_final.
    assert (Hsafe : Forall scalar_ram_load_store_success (walk ++ scalar_drain_txns buffer)).
    { apply Forall_app. split; [|apply scalar_drain_trace_succeeds].
      exact (scalar_direct_success_translation_load_store_trace cfg cs (hart_tlb h) priv AccStore
        va walk pa data_tlb Htranslate). }
    exists data_tlb, buffer, walk, ram, final_ram, body.
    exact (conj Hstore (conj Hwalk (conj Hdrain (conj Hsafe (conj Hfinal
      (conj Hrelated (conj Hbody_cache (conj Hframe Hcoherent_final)))))))).
Qed.
