(** * Reflect actual aligned C.SWSP and C.SDSP on the exact RAM board *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PCBridge ClockBridge FenceEquiv
  JumpAlignment RvcAddiComposition
  ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessExecuteStore ScalarAccessStoreMacro ScalarAccessBoardExactPmaAlignedStoreExecuteReflect
  ScalarAccessActiveRvcInversion ScalarAccessRvcStackWordMemoryDecode ScalarAccessRvcStackDoublewordMemoryDecode ScalarAccessBoardExactPmaCompressedLoadReflect.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_aligned_compressed_stack_store_active_reflects
    h sampled fetched rom ram step_no half tlb1 ic1 fetch_txns reentrant
    t_dispatch t_reenter t_fetch observed final trace (wide : bool) :
  let mem := mkSailPhysicalMemory rom ram in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_access := set_icache (set_tlb h tlb1) ic1 in
  let w := if wide then W8 else W4 in
  let imm := if wide then bv_zero_extend 12 (rvc_stack_doubleword_memory_offset true half)
    else bv_zero_extend 12 (rvc_stack_word_memory_offset true half) in
  let rs1 := rvc_x2 in
  let rs2 := bv_extract 2 5 half in
  let instruction := if wide then sail_rvc_stack_doubleword_memory_instruction true half
    else sail_rvc_stack_word_memory_instruction true half in
  let redirected := ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  bv_extract 0 2 half = Z_to_bv 2 2 ->
  bv_extract 13 3 half = Z_to_bv 3 (if wide then 7 else 6) ->
  sail_misa_c_enabled fetched ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) (ST.F_RVC half)
    tlb1 fetched t_fetch ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  hart_scalar_paging_profile h_access ->
  hart_satp_mode_legal h_access ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled entry eff ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = true ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.run_hart_active step_no) (sampled, mem) observed final trace ->
  fetch_instr_direct cfg h fetch_txns
    (FetchOk 2 (zext32 half) (Some (I_Store w rs1 rs2 (sext64 imm))) tlb1 ic1) /\
  bus_txns_step bus fetch_txns ram ram /\
  Forall scalar_ram_load_store_success fetch_txns /\
  R_hart h_access entry /\ R_scalar_direct_translation_cache tlb1 entry /\
  sail_nextpc entry = bv_add_Z (hart_pc h) 2 /\
  exists result t_exec,
    sail_run handle (Sail.execute redirected)
      (entry, mem) result final t_exec /\
    observed = ST.Step_Execute
      (result, active_rvc_redirect_info half sampled
        instruction
        redirected reentrant) /\
    ((exists pa translated tlb2 walk,
      let buffer := sbuf_enqueue_bytes_aux pa bytes in
      let final_ram := mem_write_bytes ram pa bytes in
      translate_addr_direct cfg cs tlb1 priv AccStore va walk (TransOk pa tlb2) /\
      is_aligned pa w = true /\
      bus_txns_step bus walk ram ram /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w bytes walk
        (StoreOk buffer tlb2) /\
      bus_txns_step bus (scalar_drain_txns buffer) ram final_ram /\
      bus_txns_step bus (walk ++ scalar_drain_txns buffer) ram final_ram /\
      result = Sail.RETIRE_SUCCESS /\
      final = (translated, mkSailPhysicalMemory rom final_ram) /\
      R_hart (set_tlb h_access tlb2) translated /\
      R_scalar_direct_translation_cache tlb2 translated /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r entry)) \/
     (exists error t_virtual, sail_run handle
        (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
          (scalar_store_payload w (read_xreg h rs2)) (ST.Store ST.Data) false false false)
        (entry, mem) (Values.Err error) final t_virtual /\ result = error)).
Proof.
  intros mem entry h_access w imm rs1 rs2 instruction redirected va cs priv eff bytes Hq Hf Hc Hmatch Hdispatch Hreenter
    Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Haligned Hram Hactive.
  destruct Hmatch as (Hsource & Hfetch_bus & _ & Hfetch & Hfetched & Hfetch_cache & _).
  destruct (scalar_exact_board_compressed_data_entry h fetched tlb1 ic1 Hfetched Hfetch_cache)
    as (Hentry & Hcache & Hnext & Hlanding).
  assert (Hdecoded :
    decode16 half = Some (I_Store w rs1 rs2 (sext64 imm)) /\
    exists t_decode,
      sail_run (with_registers reject_effects) (Sail.ext_decode_compressed half)
        fetched instruction fetched t_decode /\
      Sail.execute instruction = ST.returnM (ST.ExecuteAs redirected)).
  { destruct wide.
    - exact (rvc_stack_doubleword_memory_decode_execute_agrees reject_effects fetched half true
        Hc Hq Hf ltac:(discriminate)).
    - exact (rvc_stack_word_memory_decode_execute_agrees reject_effects fetched half true
        Hc Hq Hf ltac:(discriminate)). }
  destruct Hdecoded as (Hdecode & t_decode & Hdecode_run & Hredirect).
  rewrite Hdecode in Hsource.
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource Hfetch_bus)
    as Hfetch_safe.
  destruct (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sampled mem fetched half instruction
    redirected reentrant t_dispatch t_reenter t_fetch
    observed final trace Hc (ex_intro _ t_decode Hdecode_run) Hredirect Hdispatch
    Hreenter Hfetch Hlanding Hactive) as (result & t_exec & Hexec & Hobs).
  assert (Hbody : sail_run handle
    (Sail.execute_STORE imm (ST.Regidx rs2) (ST.Regidx rs1) (width_bytes_Z w))
    (entry, mem) result final t_exec) by exact Hexec.
  pose proof (scalar_exact_board_aligned_store_execute_reflects
    h_access entry rom ram w rs1 rs2 imm result final t_exec
    Hentry Hcache Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Haligned Hram Hbody) as Hdata.
  refine (conj Hsource (conj Hfetch_bus (conj Hfetch_safe
    (conj Hentry (conj Hcache (conj Hnext _)))))).
  exists result, t_exec. exact (conj Hexec (conj Hobs Hdata)).
Qed.
