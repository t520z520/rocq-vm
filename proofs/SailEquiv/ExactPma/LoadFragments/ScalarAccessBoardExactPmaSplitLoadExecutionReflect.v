(** * Reflect an actual split RAM LOAD through the destination write *)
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
  ScalarAccessBoardExactPmaSplitLoadReadReflect ScalarAccessBoardExactPmaExecuteLoadInversion
  ScalarAccessMisalignedRam
  ScalarAccessLoadDestination ScalarAccessLoadState ScalarAccessBoardCachePostlude
  ScalarAccessActiveBaseInversion ClockBridge PCBridge ActiveOpImm MemComposition
  FenceEquiv XRegBridge RamChunks.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_split_load_ram_permissions
    h body rom ram (va : vaddr) w first : Prop :=
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let mem := mkSailPhysicalMemory rom ram in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let second := width_bytes_Z w - first in
  let va_high := @add_vec_int 64 va first in
  (forall pa data low_end low_trace,
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) first
      (ST.Load ST.Data) ai false false false)
      (body, mem) (Values.Ok (ST.Physaddr pa, data)) low_end low_trace ->
    0x80000000 <= bv_unsigned pa) /\
  (forall mid mid_tlb pa data high_end high_trace,
    R_hart (set_tlb h mid_tlb) mid ->
    R_scalar_direct_translation_cache mid_tlb mid ->
    sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va_high) second
      (ST.Load ST.Data) ai false false false)
      (mid, mem) (Values.Ok (ST.Physaddr pa, data)) high_end high_trace ->
    0x80000000 <= bv_unsigned pa).

Definition scalar_exact_board_reflected_split_load
    h (initial : ST.regstate) rom ram rs rd (imm : mword 12) w (signed : bool) first
    (final : ST.regstate * SailPhysicalMemory) : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat (width_bytes_Z w - first) in
  exists pa_low pa_high mid_tlb final_tlb walk_low reads_low walk_high reads_high mid_regs translated,
    let bytes := mem_read_bytes ram pa_low len_low ++ mem_read_bytes ram pa_high len_high in
    let value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
    let txns := (walk_low ++ reads_low) ++ (walk_high ++ reads_high) in
    translate_addr_direct cfg cs (hart_tlb h) priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
    translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransOk pa_high final_tlb) /\
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w txns (LoadOk bytes final_tlb) /\
    bus_txns_step bus txns ram ram /\
    Forall scalar_ram_load_store_success txns /\
    R_hart (set_tlb h mid_tlb) mid_regs /\
    R_scalar_direct_translation_cache mid_tlb mid_regs /\
    final = (sail_xwrite translated rd value, mkSailPhysicalMemory rom ram) /\
    R_hart (write_xreg (set_tlb h final_tlb) rd value) (fst final) /\
    R_scalar_direct_translation_cache final_tlb (fst final) /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r initial).

Theorem scalar_exact_board_split_execute_load_reflects
    h body rom ram w signed rs rd (imm : mword 12) first outcome final trace :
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
  0 < first < width_bytes_Z w ->
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
    ST.returnM (first, width_bytes_Z w - first) ->
  translation_active cs eff = true ->
  scalar_exact_board_split_load_ram_permissions h body rom ram va w first ->
  sail_run handle (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) (negb signed) (width_bytes_Z w))
    (body, mem) outcome final trace ->
  (outcome = Sail.RETIRE_SUCCESS /\
    scalar_exact_board_reflected_split_load h body rom ram rs rd imm w signed first final) \/
  (exists error,
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (body, mem) (Values.Err error) final trace /\ outcome = error).
Proof.
  intros cs priv eff va mem Hwidth Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Hbounds Hsplit Hactive Hphysical Hrun.
  destruct (sail_exact_board_execute_load_inversion 0x80000000 h body mem w rs rd imm
    (negb signed) outcome final trace Hhart Hpaging Hsatp Hstatus Hpmm Hrun)
    as [(payload & read_regs & read_mem & t_vmem & t_info & t_addr & t_read & t_write & t_paging
      & _ & _ & _ & _ & Hread & _ & Hfinal & Hsuccess & _ & _) | Herror].
  2: now right.
  left. split; [exact Hsuccess|].
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}) in Hread.
  destruct Hphysical as [Hallow_low Hallow_high].
  destruct (scalar_exact_board_split_load_read_reflects h body rom ram va w ai
    first payload (read_regs, read_mem) t_read Hbounds Hsplit Hactive Hhart Hcache Hpaging Hsatp
    Hcontrols Hlegal eq_refl Hallow_low Hallow_high Hread)
    as (pa_low & pa_high & mid_tlb & final_tlb & walk_low & reads_low & walk_high & reads_high
      & mid_regs & translated & Htranslation_low & Htranslation_high & Hload & Hbus & Hsuccess_trace
      & Hpayload & Hread_state & Hmid_rel & Hmid_cache & Htranslated & Htranslated_cache & Hframe).
  injection Hread_state as Hread_regs Hread_mem. subst read_regs read_mem.
  set (bytes := mem_read_bytes ram pa_low (Z.to_nat first) ++
    mem_read_bytes ram pa_high (Z.to_nat (width_bytes_Z w - first))).
  set (value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes).
  assert (Hvalue : Sail.extend_value (negb signed) payload = value).
  { rewrite Hpayload.
    exact (sail_scalar_load_extension_agrees w signed bytes
      (scalar_ram_split_load_bytes_length ram pa_low pa_high w first Hbounds) Hwidth). }
  rewrite Hvalue in Hfinal.
  exists pa_low, pa_high, mid_tlb, final_tlb, walk_low, reads_low, walk_high, reads_high, mid_regs, translated.
  cbn beta zeta. split; [exact Htranslation_low|]. split; [exact Htranslation_high|].
  split; [exact Hload|]. split; [exact Hbus|]. split; [exact Hsuccess_trace|].
  split; [exact Hmid_rel|]. split; [exact Hmid_cache|]. split; [exact Hfinal|].
  rewrite Hfinal. cbn. split.
  - now apply R_hart_write_xreg.
  - split; [|exact Hframe].
    apply (scalar_direct_cache_lookup_frame final_tlb translated).
    + unfold sail_tlb_reg. apply sail_xwrite_lookup_other_bucket. intros; discriminate.
    + exact Htranslated_cache.
Qed.

Theorem scalar_exact_board_split_active_load_reflects
    h s fetched rom ram step_no w signed rs rd (imm : mword 12) first reentrant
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
  0 < first < width_bytes_Z w ->
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
    ST.returnM (first, width_bytes_Z w - first) ->
  translation_active cs eff = true ->
  scalar_exact_board_split_load_ram_permissions h body rom ram va w first ->
  sail_run handle (Sail.run_hart_active step_no) (s, mem) observed final trace ->
  (exists t_exec,
    sail_run handle (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) (negb signed) (width_bytes_Z w))
      (body, mem) Sail.RETIRE_SUCCESS final t_exec /\
    observed = ST.Step_Execute
      (ST.Retire_Success tt, active_load_instruction_info s w signed imm rs rd reentrant) /\
    scalar_exact_board_reflected_split_load h body rom ram rs rd imm w signed first final) \/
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
    Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Hbounds Hsplit Hactive Hphysical Hrun.
  assert (Hdecode : sail_run handle (Sail.ext_decode raw)
    (fetched, mem) instruction (fetched, mem) []).
  { unfold raw. rewrite (sail_decode_load w signed imm rs rd Hwidth). constructor. }
  destruct (sail_run_hart_active_matched_base_execution_inversion board step_no s mem
    fetched mem fetched mem raw instruction reentrant t_irq t_reenter t_fetch [] observed final trace
    Hirq Hreenter Hfetch Hdecode Help Hrun) as (executed & outcome & t_exec & Hexec & Hexit).
  change (sail_run handle (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) (negb signed) (width_bytes_Z w))
    (body, mem) outcome executed t_exec) in Hexec.
  destruct (scalar_exact_board_split_execute_load_reflects h body rom ram
    w signed rs rd imm first outcome executed t_exec Hwidth Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Hbounds Hsplit Hactive Hphysical Hexec)
    as [(Hsuccess & Hdata) | (error & Herror & Heq)].
  - left. subst outcome.
    change (observed = ST.Step_Execute
      (ST.Retire_Success tt, active_load_instruction_info s w signed imm rs rd reentrant) /\
      final = executed) in Hexit.
    destruct Hexit as (Hobserved & Hfinal). subst executed.
    exists t_exec. exact (conj Hexec (conj Hobserved Hdata)).
  - right. subst outcome. exists error, executed, t_exec. exact (conj Herror Hexit).
Qed.
