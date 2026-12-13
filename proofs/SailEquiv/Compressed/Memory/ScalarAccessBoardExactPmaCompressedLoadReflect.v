(** * Reflect an actual aligned C.LD data execution on the exact RAM board *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PCBridge ClockBridge FenceEquiv
  PrivEquiv_MretSretMacro JumpAlignment RvcAddiComposition
  ScalarAccessGeometry ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchReplay ScalarAccessBoardExactPmaAlignedLoadExecutionReflect
  ScalarAccessActiveRvcInversion ScalarAccessRvcMemoryDecode.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Lemma scalar_exact_board_compressed_data_entry h fetched tlb ic :
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  R_hart (set_tlb h tlb) fetched ->
  R_scalar_direct_translation_cache tlb fetched ->
  R_hart (set_icache (set_tlb h tlb) ic) entry /\
  R_scalar_direct_translation_cache tlb entry /\
  sail_nextpc entry = bv_add_Z (hart_pc h) 2 /\
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0").
Proof.
  intros entry Hfetched Hcache.
  split.
  - apply R_hart_put_sail_nextpc.
    destruct Hfetched as [Hpc Hx Hpriv Hmc Hsc Hext Hcnt Hinh
      Hf Hfc Hpmp Hw Hb].
    destruct Hb. constructor; try assumption. constructor; assumption.
  - split.
    + apply (scalar_direct_cache_lookup_frame tlb fetched).
      * unfold entry, put_sail_nextpc. apply register_lookup_set_other.
        reflexivity.
      * exact Hcache.
    + split.
      * pose proof (R_hart_pc _ _ Hfetched) as Hpc.
        change (hart_pc h = sail_pc fetched) in Hpc.
        unfold entry. now rewrite sail_nextpc_put_nextpc, sail_scalar_address_offset, <- Hpc.
      * exact (R_hart_no_landing_pad _ _ Hfetched).
Qed.

Theorem scalar_exact_board_aligned_compressed_load_active_reflects
    h sampled fetched rom ram step_no half tlb1 ic1 fetch_txns reentrant
    t_dispatch t_reenter t_fetch observed final trace :
  let mem := mkSailPhysicalMemory rom ram in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let imm := bv_zero_extend 12 (rvc_doubleword_offset half) in
  let rs := rvc_doubleword_base half in
  let rd := rvc_doubleword_operand half in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  bv_extract 0 2 half = Z_to_bv 2 0 ->
  bv_extract 13 3 half = Z_to_bv 3 3 ->
  sail_misa_c_enabled fetched ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) (ST.F_RVC half)
    tlb1 fetched t_fetch ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  hart_scalar_paging_profile h_read ->
  hart_satp_mode_legal h_read ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled entry eff ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va W8 = true ->
  (forall walk pa tlb',
    translate_addr_direct cfg cs tlb1 priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.run_hart_active step_no) (sampled, mem) observed final trace ->
  fetch_instr_direct cfg h fetch_txns
    (FetchOk 2 (zext32 half) (Some (I_Load W8 true rd rs (sext64 imm))) tlb1 ic1) /\
  bus_txns_step bus fetch_txns ram ram /\
  Forall scalar_ram_load_store_success fetch_txns /\
  R_hart h_read entry /\ R_scalar_direct_translation_cache tlb1 entry /\
  sail_nextpc entry = bv_add_Z (hart_pc h) 2 /\
  exists result t_exec,
    sail_run handle (Sail.execute (sail_rvc_doubleword_redirect false half))
      (entry, mem) result final t_exec /\
    observed = ST.Step_Execute
      (result, active_rvc_redirect_info half sampled
        (sail_rvc_doubleword_instruction false half)
        (sail_rvc_doubleword_redirect false half) reentrant) /\
    ((result = Sail.RETIRE_SUCCESS /\
      scalar_exact_board_reflected_aligned_load h_read entry rom ram rs rd imm W8 true final) \/
     (exists error, sail_run handle
        (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z W8)
          (ST.Load ST.Data) false false false)
        (entry, mem) (Values.Err error) final t_exec /\ result = error)).
Proof.
  intros mem entry h_read imm rs rd va cs priv eff Hq Hf Hc Hmatch Hdispatch Hreenter
    Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Haligned Hram Hactive.
  destruct Hmatch as (Hsource & Hfetch_bus & _ & Hfetch & Hfetched & Hfetch_cache & _).
  destruct (scalar_exact_board_compressed_data_entry h fetched tlb1 ic1 Hfetched Hfetch_cache)
    as (Hentry & Hcache & Hnext & Hlanding).
  destruct (rvc_doubleword_decode_execute_agrees reject_effects fetched half false Hc Hq Hf)
    as (Hdecode & t_decode & Hdecode_run & Hredirect).
  rewrite Hdecode in Hsource.
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource Hfetch_bus)
    as Hfetch_safe.
  destruct (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sampled mem fetched half (sail_rvc_doubleword_instruction false half)
    (sail_rvc_doubleword_redirect false half) reentrant t_dispatch t_reenter t_fetch
    observed final trace Hc (ex_intro _ t_decode Hdecode_run) Hredirect Hdispatch
    Hreenter Hfetch Hlanding Hactive) as (result & t_exec & Hexec & Hobs).
  assert (Hbody : sail_run handle
    (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) (negb true) (width_bytes_Z W8))
    (entry, mem) result final t_exec) by exact Hexec.
  pose proof (scalar_exact_board_aligned_execute_load_reflects
    h_read entry rom ram W8 true rs rd imm result final t_exec (fun _ => eq_refl)
    Hentry Hcache Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Haligned Hram Hbody) as Hdata.
  refine (conj Hsource (conj Hfetch_bus (conj Hfetch_safe
    (conj Hentry (conj Hcache (conj Hnext _)))))).
  exists result, t_exec. exact (conj Hexec (conj Hobs Hdata)).
Qed.
