(** * Reflect actual stack-relative compressed LOADs on the exact RAM board *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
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
  ScalarAccessActiveRvcInversion ScalarAccessBoardExactPmaCompressedLoadReflect
  ScalarAccessRvcStackWordMemoryDecode ScalarAccessRvcStackDoublewordMemoryDecode
  XRegBridge RamChunks.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_aligned_compressed_signed_load_redirect_active_reflects
    h sampled fetched rom ram step_no half tlb1 ic1 fetch_txns reentrant
    t_dispatch t_reenter t_fetch observed final trace
    (instruction : ST.instruction) w rs rd (imm : mword 12) :
  let mem := mkSailPhysicalMemory rom ram in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let redirected := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, false, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  sail_misa_c_enabled fetched ->
  decode16 half = Some (I_Load w true rd rs (sext64 imm)) ->
  (exists tr, sail_run (with_registers reject_effects) (Sail.ext_decode_compressed half)
    fetched instruction fetched tr) ->
  Sail.execute instruction = ST.returnM (ST.ExecuteAs redirected) ->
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
  is_aligned va w = true ->
  (forall walk pa tlb',
    translate_addr_direct cfg cs tlb1 priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.run_hart_active step_no) (sampled, mem) observed final trace ->
  fetch_instr_direct cfg h fetch_txns
    (FetchOk 2 (zext32 half) (Some (I_Load w true rd rs (sext64 imm))) tlb1 ic1) /\
  bus_txns_step bus fetch_txns ram ram /\
  Forall scalar_ram_load_store_success fetch_txns /\
  R_hart h_read entry /\ R_scalar_direct_translation_cache tlb1 entry /\
  sail_nextpc entry = bv_add_Z (hart_pc h) 2 /\
  exists result t_exec,
    sail_run handle (Sail.execute redirected)
      (entry, mem) result final t_exec /\
    observed = ST.Step_Execute
      (result, active_rvc_redirect_info half sampled
        instruction
        redirected reentrant) /\
    ((result = Sail.RETIRE_SUCCESS /\
      scalar_exact_board_reflected_aligned_load h_read entry rom ram rs rd imm w true final) \/
     (exists error, sail_run handle
        (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
          (ST.Load ST.Data) false false false)
        (entry, mem) (Values.Err error) final t_exec /\ result = error)).
Proof.
  intros mem entry h_read redirected va cs priv eff Hc Hdecode Hdecode_run Hredirect
    Hmatch Hdispatch Hreenter
    Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Haligned Hram Hactive.
  destruct Hmatch as (Hsource & Hfetch_bus & _ & Hfetch & Hfetched & Hfetch_cache & _).
  destruct (scalar_exact_board_compressed_data_entry h fetched tlb1 ic1 Hfetched Hfetch_cache)
    as (Hentry & Hcache & Hnext & Hlanding).
  rewrite Hdecode in Hsource.
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource Hfetch_bus)
    as Hfetch_safe.
  destruct (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sampled mem fetched half instruction
    redirected reentrant t_dispatch t_reenter t_fetch
    observed final trace Hc Hdecode_run Hredirect Hdispatch
    Hreenter Hfetch Hlanding Hactive) as (result & t_exec & Hexec & Hobs).
  assert (Hbody : sail_run handle
    (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) (negb true) (width_bytes_Z w))
    (entry, mem) result final t_exec) by exact Hexec.
  pose proof (scalar_exact_board_aligned_execute_load_reflects
    h_read entry rom ram w true rs rd imm result final t_exec (fun _ => eq_refl)
    Hentry Hcache Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Haligned Hram Hbody) as Hdata.
  refine (conj Hsource (conj Hfetch_bus (conj Hfetch_safe
    (conj Hentry (conj Hcache (conj Hnext _)))))).
  exists result, t_exec. exact (conj Hexec (conj Hobs Hdata)).
Qed.

Theorem scalar_exact_board_aligned_compressed_stack_load_active_reflects
    h sampled fetched rom ram step_no half tlb1 ic1 fetch_txns reentrant
    t_dispatch t_reenter t_fetch observed final trace
    (wide : bool) :
  let mem := mkSailPhysicalMemory rom ram in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let w := if wide then W8 else W4 in
  let rs := rvc_x2 in
  let rd := bv_extract 7 5 half in
  let imm := if wide then bv_zero_extend 12 (rvc_stack_doubleword_memory_offset false half)
    else bv_zero_extend 12 (rvc_stack_word_memory_offset false half) in
  let instruction := if wide then sail_rvc_stack_doubleword_memory_instruction false half
    else sail_rvc_stack_word_memory_instruction false half in
  let redirected := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, false, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  bv_extract 0 2 half = Z_to_bv 2 2 ->
  bv_extract 13 3 half = Z_to_bv 3 (if wide then 3 else 2) ->
  bv_unsigned rd <> 0 ->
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
  is_aligned va w = true ->
  (forall walk pa tlb',
    translate_addr_direct cfg cs tlb1 priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.run_hart_active step_no) (sampled, mem) observed final trace ->
  fetch_instr_direct cfg h fetch_txns
    (FetchOk 2 (zext32 half) (Some (I_Load w true rd rs (sext64 imm))) tlb1 ic1) /\
  bus_txns_step bus fetch_txns ram ram /\
  Forall scalar_ram_load_store_success fetch_txns /\
  R_hart h_read entry /\ R_scalar_direct_translation_cache tlb1 entry /\
  sail_nextpc entry = bv_add_Z (hart_pc h) 2 /\
  exists result t_exec,
    sail_run handle (Sail.execute redirected)
      (entry, mem) result final t_exec /\
    observed = ST.Step_Execute
      (result, active_rvc_redirect_info half sampled
        instruction
        redirected reentrant) /\
    ((result = Sail.RETIRE_SUCCESS /\
      scalar_exact_board_reflected_aligned_load h_read entry rom ram rs rd imm w true final) \/
     (exists error, sail_run handle
        (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
          (ST.Load ST.Data) false false false)
        (entry, mem) (Values.Err error) final t_exec /\ result = error)).
Proof.
  intros mem entry h_read w rs rd imm instruction redirected va cs priv eff
    Hq Hf Hrd Hc Hmatch Hdispatch Hreenter Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Haligned Hram Hactive.
  assert (Hdecode : decode16 half = Some (I_Load w true rd rs (sext64 imm)) /\
    (exists tr, sail_run (with_registers reject_effects) (Sail.ext_decode_compressed half)
      fetched instruction fetched tr) /\
    Sail.execute instruction = ST.returnM (ST.ExecuteAs redirected)).
  { destruct wide.
    - destruct (rvc_stack_doubleword_memory_decode_execute_agrees reject_effects fetched
        half false Hc Hq Hf (fun _ => Hrd)) as (Hsource & tr & Hdecode & Hredirect).
      exact (conj Hsource (conj (ex_intro _ tr Hdecode) Hredirect)).
    - destruct (rvc_stack_word_memory_decode_execute_agrees reject_effects fetched
        half false Hc Hq Hf (fun _ => Hrd)) as (Hsource & tr & Hdecode & Hredirect).
      exact (conj Hsource (conj (ex_intro _ tr Hdecode) Hredirect)). }
  destruct Hdecode as (Hsource & Hdecode & Hredirect).
  exact (scalar_exact_board_aligned_compressed_signed_load_redirect_active_reflects
    h sampled fetched rom ram step_no half tlb1 ic1 fetch_txns reentrant
    t_dispatch t_reenter t_fetch observed final trace instruction w rs rd imm
    Hc Hsource Hdecode Hredirect Hmatch Hdispatch Hreenter Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Haligned Hram Hactive).
Qed.

Lemma scalar_exact_board_reflected_compressed_signed_load_writeback
    h entry rom ram rs rd imm w final :
  scalar_exact_board_reflected_aligned_load h entry rom ram rs rd imm w true final ->
  exists pa translated,
    final = (sail_xwrite translated rd (le_bytes_to_sext64 w
        (mem_read_bytes ram pa (width_bytes w))),
      mkSailPhysicalMemory rom ram).
Proof.
  intros (pa & tlb & walk & translated & _ & _ & _ & _ & Hfinal & _).
  now exists pa, translated.
Qed.
