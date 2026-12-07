(** * Reflect an actual successful singleton RAM LOAD through the destination write *)
From Stdlib Require Import List ZArith Program.Equality.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv ScalarAccessDirectTranslationCache
  ScalarMstatusModePreservation ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessSourceRamTrace ScalarAccessReadRam
  ScalarAccessExecuteLoadInversion ScalarAccessBoardExactPmaLoadSetupInversion
  ScalarAccessBoardExactPmaVirtualReadReflect ScalarAccessBoardExactPmaExecuteLoadInversion
  ScalarAccessLoadDestination ScalarAccessLoadState ScalarAccessBoardCachePostlude
  ScalarAccessActiveBaseInversion ClockBridge PCBridge ActiveOpImm MemComposition
  FenceEquiv XRegBridge RamChunks.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_reflected_single_fragment_load
    h (initial : ST.regstate) rom ram rs rd (imm : mword 12) w (signed : bool)
    (final : ST.regstate * SailPhysicalMemory) : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let len := width_bytes w in
  exists pa tlb' walk reads translated,
    let bytes := mem_read_bytes ram pa len in
    let value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') /\
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w
      (walk ++ reads) (LoadOk bytes tlb') /\
    bus_txns_step bus (walk ++ reads) ram ram /\
    Forall scalar_ram_load_store_success (walk ++ reads) /\
    final = (sail_xwrite translated rd value, mkSailPhysicalMemory rom ram) /\
    R_hart (write_xreg (set_tlb h tlb') rd value) (fst final) /\
    R_scalar_direct_translation_cache tlb' (fst final) /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r initial).

Theorem scalar_exact_board_single_fragment_execute_load_reflects
    h body rom ram w signed rs rd (imm : mword 12) outcome final trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  (w = W8 -> signed = true) ->
  R_hart h body ->
  R_scalar_direct_translation_cache (hart_tlb h) body ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled body eff ->
  scalar_exact_board_sv39_controls 0x80000000 body ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  (forall walk pa tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) (negb signed) (width_bytes_Z w))
    (body, mem) outcome final trace ->
  (outcome = Sail.RETIRE_SUCCESS /\
    scalar_exact_board_reflected_single_fragment_load h body rom ram rs rd imm w signed final) \/
  (exists error,
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (body, mem) (Values.Err error) final trace /\ outcome = error).
Proof.
  intros cs priv eff va mem Hwidth Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Hmisaligned Hranges Hphysical Hrun.
  destruct (sail_exact_board_execute_load_inversion 0x80000000 h body mem w rs rd imm
    (negb signed) outcome final trace Hhart Hpaging Hsatp Hstatus Hpmm Hrun)
    as [(payload & read_regs & read_mem & t_vmem & t_info & t_addr & t_read & t_write & t_paging
      & _ & _ & _ & _ & Hread & _ & Hfinal & Hsuccess & _ & _) | Herror].
  2: now right.
  left. split; [exact Hsuccess|].
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}) in Hread.
  destruct (scalar_exact_board_single_fragment_misaligned_ram_load_reflects
    h body rom ram va w ai payload (read_regs, read_mem) t_read Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal Hmisaligned Hranges eq_refl Hphysical Hread)
    as (pa & tlb' & walk & reads & translated & t_translation & _ & Htranslation
      & _ & Hframe & Hload & Hbus & Hsuccess_trace
      & Hpayload & Hread_state & Htranslated & Htranslated_cache).
  injection Hread_state as Hread_regs Hread_mem. subst read_regs read_mem.
  set (bytes := mem_read_bytes ram pa (width_bytes w)).
  set (value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes).
  assert (Hvalue : Sail.extend_value (negb signed) payload = value).
  { rewrite Hpayload. unfold scalar_ram_read_payload.
    exact (sail_scalar_load_extension_agrees w signed bytes (length_mem_read_bytes _ _ _) Hwidth). }
  rewrite Hvalue in Hfinal.
  exists pa, tlb', walk, reads, translated. cbn beta zeta.
  refine (conj Htranslation (conj Hload (conj Hbus (conj Hsuccess_trace (conj Hfinal _))))).
  rewrite Hfinal. cbn. split.
  - now apply R_hart_write_xreg.
  - split; [|exact Hframe].
    apply (scalar_direct_cache_lookup_frame tlb' translated).
    + unfold sail_tlb_reg. apply sail_xwrite_lookup_other_bucket. intros; discriminate.
    + exact Htranslated_cache.
Qed.

Theorem scalar_exact_board_single_fragment_active_load_reflects
    h s fetched rom ram step_no w signed rs rd (imm : mword 12) reentrant
    t_irq t_reenter t_fetch observed final trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let raw := encode_load w signed imm rs rd in
  let instruction := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, negb signed, width_bytes_Z w) in
  (w = W8 -> signed = true) ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  R_hart h body ->
  R_scalar_direct_translation_cache (hart_tlb h) body ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled body eff ->
  scalar_exact_board_sv39_controls 0x80000000 body ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  (forall walk pa tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.run_hart_active step_no) (s, mem) observed final trace ->
  (exists t_exec,
    sail_run handle (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) (negb signed) (width_bytes_Z w))
      (body, mem) Sail.RETIRE_SUCCESS final t_exec /\
    observed = ST.Step_Execute
      (ST.Retire_Success tt, active_load_instruction_info s w signed imm rs rd reentrant) /\
    scalar_exact_board_reflected_single_fragment_load h body rom ram rs rd imm w signed final) \/
  (exists error executed t_exec,
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (body, mem) (Values.Err error) executed t_exec /\
    match error with
    | ST.ExecuteAs _ => True
    | _ => observed = ST.Step_Execute
          (error, active_base_instruction_info s raw instruction reentrant) /\ final = executed
    end).
Proof.
  intros cs priv eff va mem body raw instruction Hwidth Hirq Hreenter Hfetch Help Hhart Hcache
    Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Hmisaligned Hranges Hphysical Hrun.
  assert (Hdecode : sail_run handle (Sail.ext_decode raw)
    (fetched, mem) instruction (fetched, mem) []).
  { unfold raw. rewrite (sail_decode_load w signed imm rs rd Hwidth). constructor. }
  destruct (sail_run_hart_active_matched_base_execution_inversion board step_no s mem
    fetched mem fetched mem raw instruction reentrant t_irq t_reenter t_fetch [] observed final trace
    Hirq Hreenter Hfetch Hdecode Help Hrun) as (executed & outcome & t_exec & Hexec & Hexit).
  change (sail_run handle (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) (negb signed) (width_bytes_Z w))
    (body, mem) outcome executed t_exec) in Hexec.
  destruct (scalar_exact_board_single_fragment_execute_load_reflects h body rom ram
    w signed rs rd imm outcome executed t_exec Hwidth Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Hmisaligned Hranges Hphysical Hexec)
    as [(Hsuccess & Hdata) | (error & Herror & Heq)].
  - left. subst outcome.
    change (observed = ST.Step_Execute
      (ST.Retire_Success tt, active_load_instruction_info s w signed imm rs rd reentrant) /\
      final = executed) in Hexit.
    destruct Hexit as (Hobserved & Hfinal). subst executed.
    exists t_exec. exact (conj Hexec (conj Hobserved Hdata)).
  - right. subst outcome. exists error, executed, t_exec. exact (conj Herror Hexit).
Qed.
