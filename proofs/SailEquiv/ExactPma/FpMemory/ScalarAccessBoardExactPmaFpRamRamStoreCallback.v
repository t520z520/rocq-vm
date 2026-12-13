(** * Execute a checked raw FP store after the two RAM fragments are routed *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv ScalarAccessExecuteStore ScalarAccessFpStoreExecution
  ScalarAccessFpLoadExecution ScalarAccessBoardExactPmaFp32VirtualWriteSuccessExecute
  ScalarAccessBoardExactPmaFpClintSplitStoreExecuteRoute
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

Open Scope Z_scope.

Local Definition fp_ramram_board := sail_rva20s64_board_config 0x80000000.
Local Definition fp_ramram_handle := sail_scalar_physical_effects fp_ramram_board.

(** The routing proof supplies the checked source write relation and the
    successful virtual write run.  This adapter connects that exact resulting
    RAM state to the actual generated C.FSD execution. *)
Theorem scalar_exact_board_fp_ram_ram_store_execute_from_virtual_write
    `{FloatOps} h entry written mem mem' fmt (rs : reg_id) (src : freg_id)
    (imm : bv 12) trace :
  R_hart h entry ->
  sail_run fp_ramram_handle
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z (scalar_fp_access_width fmt))
      (ScalarAccessExecuteStore.scalar_store_payload (scalar_fp_access_width fmt) (read_freg h src))
      (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Ok true) (written, mem') trace ->
  exists execute_trace,
    sail_run fp_ramram_handle
      (Sail.execute (scalar_sail_fp_store fmt imm rs src))
      (entry, mem) Sail.RETIRE_SUCCESS (written, mem') execute_trace.
Proof.
  intros Hentry Hwrite.
  destruct fmt.
  - exact (scalar_exact_board_fp32_execute_from_virtual_write_success
      h entry written mem mem' rs src imm trace Hentry Hwrite).
  - exact (fp64_execute_from_virtual_write_success h entry mem written mem'
      rs src imm trace Hentry Hwrite).
Qed.

(** Source checked callback for a raw FSW/FSD whose two pieces both land
    in RAM.  The direct walk hypotheses are the fetched source case.  This
    proof derives both Sail translation runs against the correct RAM versions,
    then uses the generic two-fragment writer and connects its write to the
    generated FP execution. *)
Theorem scalar_exact_board_fp_ram_ram_store_callback `{FloatOps}
    h entry fmt (rs : reg_id) (src : freg_id) (imm : bv 12)
    va first pa_low pa_high mid_tlb tlb_data rom ram walk_low walk_high :
  let board := fp_ramram_board in
  let cfg := board_to_platform_cfg board 0 in
  let handle := fp_ramram_handle in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let w := scalar_fp_access_width fmt in
  let width := width_bytes_Z w in
  let bytes := word_to_le_bytes w (read_freg h src) in
  let second := width - first in
  let high_va := @add_vec_int 64 va first in
  let low_len := Z.to_nat first in
  let high_len := Z.to_nat second in
  let low_bytes := firstn low_len bytes in
  let high_bytes := skipn low_len bytes in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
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
  va = bv_add (read_xreg h rs) (sext64 imm) ->
  is_aligned va w = false ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low ram ram ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low low_len pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low low_len = true ->
  translate_addr_direct cfg cs mid_tlb priv AccStore high_va walk_high
    (TransOk pa_high tlb_data) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk_high mid_ram mid_ram ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high high_len pma_ram_attrs) = None ->
  sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high high_len = true ->
  exists translated data_txns high_buffer final_ram execute_trace,
    data_txns = walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ walk_high /\
    high_buffer = sbuf_enqueue_bytes_aux pa_high high_bytes /\
    store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes data_txns
      (StoreOk high_buffer tlb_data) /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      (scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes)) ram mid_ram /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) data_txns ram mid_ram /\
    final_ram = mem_write_bytes mid_ram pa_high high_bytes /\
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
      (scalar_drain_txns high_buffer) mid_ram final_ram /\
    Forall scalar_ram_load_store_success (data_txns ++ scalar_drain_txns high_buffer) /\
    sail_run handle
      (Sail.execute (scalar_sail_fp_store fmt imm rs src))
      (entry, mem) Sail.RETIRE_SUCCESS (translated, mkSailPhysicalMemory rom final_ram)
      execute_trace /\
    R_hart (set_tlb h tlb_data) translated /\
    R_scalar_direct_translation_cache tlb_data translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r entry).
Proof.
  intros board cfg handle mem cs priv eff w width bytes second high_va low_len high_len
    low_bytes high_bytes mid_ram Hentry Hcache Hpaging Hsatp Hstatus Hlegal
    Hcontrols Hpmm HS Hva Halign Hfirst Hsplit Hactive Hsrc_low Hwalk_low
    Hallow_low Hrange_low Hsrc_high Hwalk_high Hallow_high Hrange_high.
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_paging_registers_from_hart h entry eff Hentry Hpaging Hsatp)
    as Hprofile.
  destruct Hcontrols as [Hpma Hhtif Hukte Hsse Hpbmt].
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (sail_scalar_access_setup_from_pmm_profile board h entry mem true w rs imm
    Hentry Hstatus Hprofile HS Hpmm) as (t_info & t_addr & t_page & Hinfo & Haddress & Hpage).
  set (h_read := h).
  destruct (scalar_source_direct_translation_runs_sail board cfg h_read entry rom ram AccStore
    va walk_low pa_low mid_tlb Hentry Hcache Hprofile Sv39PermStore
    (fun _ => Hukte) Hsse Hpbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs va entry ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 entry Hsize Hpma)
      (R_hart_pmp _ _ Hentry) Hlegal Hhtif) Hsrc_low Hwalk_low)
    as (mid & t_low & Hrun_low & Hmid & Hmid_cache & Hframe_low).
  set (h_mid := set_tlb h mid_tlb).
  change (R_hart h_mid mid) in Hmid.
  pose proof (scalar_paging_registers_from_hart h_mid mid eff Hmid Hpaging Hsatp)
    as Hmid_profile.
  assert (Hmid_controls : scalar_exact_board_sv39_controls 0x80000000 mid).
  { eapply scalar_exact_board_sv39_controls_after_translation; [exact Hframe_low|].
    constructor; assumption. }
  destruct Hmid_controls as [Hmid_pma Hmid_htif Hmid_ukte Hmid_sse Hmid_pbmt].
  destruct (scalar_source_direct_translation_runs_sail board cfg h_mid mid rom mid_ram AccStore
    high_va walk_high pa_high tlb_data Hmid Hmid_cache Hmid_profile Sv39PermStore
    (fun _ => Hmid_ukte) Hmid_sse Hmid_pbmt
    (scalar_exact_board_ram_pte_reads_paired 0x80000000 0 cs high_va mid mid_ram
      (scalar_exact_board_pte_pma_regions 0x80000000 0 mid Hsize Hmid_pma)
      (R_hart_pmp _ _ Hmid) Hlegal Hmid_htif) Hsrc_high Hwalk_high)
    as (translated & t_high & Hrun_high & Htranslated & Hdata_cache & Hframe_high).
  assert (Htranslate_frame : forall r, r <> sail_tlb_reg ->
    ST.register_lookup r translated = ST.register_lookup r entry).
  { intros r Hneq. rewrite Hframe_high by exact Hneq. exact (Hframe_low r Hneq). }
  assert (Rtrans : R_hart h translated).
  { exact (R_hart_frame_tlb _ _ _ Hentry Htranslate_frame). }
  assert (Htable : ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated =
    scalar_exact_board_pma_regions 0x80000000).
  { rewrite Htranslate_frame by discriminate. exact Hpma. }
  assert (Hhtif_final : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None).
  { rewrite Htranslate_frame by discriminate. exact Hhtif. }
  set (payload := scalar_store_payload w (read_freg h src)).
  set (payload_bytes := bv_to_little_endian width 8 (bv_unsigned payload)).
  assert (Hpayload : payload_bytes = bytes).
  { unfold payload_bytes, payload, bytes.
    exact (scalar_store_payload_agrees w (read_freg h src)). }
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (entry, mem) (translation_active cs eff) (entry, mem) t_page) in Hpage.
  rewrite Hactive in Hpage.
  pose proof (scalar_exact_board_two_fragment_misaligned_ram_store
    0x80000000 cs priv (hart_tlb h) mid_tlb tlb_data entry mid translated rom ram va pa_low pa_high w first ai
    payload walk_low walk_high t_page t_low t_high Hsize Halign Hfirst Hsplit Hactive eq_refl Hpage
    Hsrc_low Hwalk_low Hrun_low Hmid_pma Hmid_htif (R_hart_pmp _ _ Hmid) Hlegal
    Hallow_low Hrange_low Hsrc_high) as Hroute.
  set (route_bytes := bv_to_little_endian width 8 (bv_unsigned payload)).
  change (let low := firstn low_len route_bytes in
    let high := skipn low_len route_bytes in
    let before_high := mem_write_bytes ram pa_low low in
    let high_mem := mkSailPhysicalMemory rom before_high in
    let after_high := mem_write_bytes before_high pa_high high in
    let low_sbuf := sbuf_enqueue_bytes_aux pa_low low in
    let high_sbuf := sbuf_enqueue_bytes_aux pa_high high in
    let data_trace := walk_low ++ scalar_drain_txns low_sbuf ++ walk_high in
    bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high before_high before_high ->
    sail_run handle (Sail.translateAddr (ST.Virtaddr high_va) (ST.Store ST.Data) (pmp_sail_priv eff))
      (mid, high_mem) (Values.Ok (ST.Physaddr pa_high, ST.PBMT_PMA, tt)) (translated, high_mem) t_high ->
    ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) translated = scalar_exact_board_pma_regions 0x80000000 ->
    ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) translated = None ->
    R_pmp cs translated ->
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa_high high_len pma_ram_attrs) = None ->
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_high high_len = true ->
    exists twrite,
      store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w route_bytes data_trace (StoreOk high_sbuf tlb_data) /\
      bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) (scalar_drain_txns low_sbuf) ram before_high /\
      bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) data_trace ram before_high /\
      bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) (scalar_drain_txns high_sbuf) before_high after_high /\
      bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) (data_trace ++ scalar_drain_txns high_sbuf) ram after_high /\
      Forall scalar_ram_load_store_success (data_trace ++ scalar_drain_txns high_sbuf) /\
      sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) width payload (ST.Store ST.Data) ai false false false)
        (entry, mem) (Values.Ok true) (translated, mkSailPhysicalMemory rom after_high) twrite)
    in Hroute.
  unfold route_bytes, payload_bytes in Hroute.
  unfold payload_bytes in Hpayload. rewrite Hpayload in Hroute.
  destruct (Hroute Hwalk_high Hrun_high Htable Hhtif_final (R_hart_pmp _ _ Rtrans)
    Hallow_high Hrange_high) as (twrite & Hstore & Hlowdrain & Hdata & Hhighdrain & Hfulldrain & Hsafe & Hwrite).
  unfold handle in Hinfo, Haddress, Hwrite.
  assert (Hno_extra : forall T (error : ST.exception) st,
    handle T (SI.ExtraOutcome error) st = None).
  { intros T error [regs physical]. reflexivity. }
  pose proof Hwrite as Hwrite_address.
  replace va with (bv_add (read_xreg h rs) (sext64 imm)) in Hwrite_address
    by (symmetry; exact Hva).
  pose proof (sail_vmem_write_explicit_success handle Hno_extra (ST.Regidx rs)
    (@Sail.sign_extend' 12 64 imm) width ai
    (ST.Virtaddr (bv_add (read_xreg h rs) (sext64 imm))) payload
    (entry, mem) (entry, mem) (translated, mkSailPhysicalMemory rom (mem_write_bytes mid_ram pa_high high_bytes))
    t_addr twrite Haddress Hwrite_address) as Hexplicit.
  assert (Hvirtual : sail_run handle
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) width payload
      (ST.Store ST.Data) false false false)
    (entry, mem) (Values.Ok true)
    (translated, mkSailPhysicalMemory rom (mem_write_bytes mid_ram pa_high high_bytes))
    (t_info ++ t_addr ++ twrite)).
  { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|]. cbn beta. exact Hexplicit. }
  destruct (scalar_exact_board_fp_ram_ram_store_execute_from_virtual_write
    h entry translated mem (mkSailPhysicalMemory rom (mem_write_bytes mid_ram pa_high high_bytes))
    fmt rs src imm (t_info ++ t_addr ++ twrite) Hentry Hvirtual) as (texec & Hexecute).
  exists translated, (walk_low ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa_low low_bytes) ++ walk_high),
    (sbuf_enqueue_bytes_aux pa_high high_bytes), (mem_write_bytes mid_ram pa_high high_bytes), texec.
  split; [reflexivity|].
  split; [reflexivity|].
  split; [exact Hstore|].
  split; [exact Hlowdrain|].
  split; [exact Hdata|].
  split; [reflexivity|].
  split; [exact Hhighdrain|].
  split; [exact Hsafe|].
  split; [exact Hexecute|].
  split; [change (R_hart (set_tlb h tlb_data) translated); exact Htranslated|].
  split; [exact Hdata_cache|].
  exact Htranslate_frame.
Qed.
