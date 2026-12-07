(** * Confirm the source retirement represented by an actual split LOAD macro *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SailPhysicalBus SailScalarPhysicalBus
  HartStateEquiv FenceEquiv PCBridge ClockBridge XRegBridge TryStepSuccess MemComposition
  ScalarAccessAlignedLoadFrameMacro ScalarAccessPointerMask ScalarAccessDirectTranslationCache
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaSplitLoadMacroReflect
  ScalarAccessBoardExactPmaSplitLoadExecutionReflect ScalarAccessSourceRamTrace ActiveOpImm
  SeqMacroOutcome ScalarAccessSourceLoadRetirement ScalarAccessLoadRetiredRelation.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_split_load_retirement_reflects_with_frame `{FloatOps}
    h s s_irq fetched rom ram irqs mtime tlb1 ic1 fetch_txns
    step_no exit_wait w signed rs rd (imm : mword 12) first reentrant
    t_update t_irq t_reenter t_fetch waiting final final_mem trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let raw := encode_load w signed imm rs rd in
  let instruction := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, negb signed, width_bytes_Z w) in
  let second := width_bytes_Z w - first in
  let va_high := @add_vec_int 64 va first in
  (w = W8 -> signed = true) ->
  hart_wait h = false ->
  hart_sbuf h = [] ->
  select_pending_interrupt cs priv irqs mtime = None ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk 4 raw (Some (I_Load w signed rd rs (sext64 imm))) tlb1 ic1) ->
  bus_txns_step bus fetch_txns ram ram ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  R_hart h s_irq ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) t_update ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) ->
  R_scalar_direct_translation_cache tlb1 entry ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled entry eff ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  0 < first < width_bytes_Z w ->
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  scalar_exact_board_split_load_ram_permissions (set_tlb h tlb1) entry rom ram va w first ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  sail_macro_step handle step_no exit_wait (fun _ => true) s mem waiting final final_mem trace ->
  (exists pa_low pa_high mid_tlb tlb2 walk_low reads_low walk_high reads_high,
    let bytes := mem_read_bytes ram pa_low (Z.to_nat first) ++ mem_read_bytes ram pa_high (Z.to_nat second) in
    let value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
    let data_txns := (walk_low ++ reads_low) ++ (walk_high ++ reads_high) in
    let h_read := set_icache (set_tlb h tlb2) ic1 in
    let retired := retire_to (write_xreg h_read rd value) (bv_add_Z (hart_pc h) 4) in
    translate_addr_direct cfg cs tlb1 priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
    translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransOk pa_high tlb2) /\
    Forall scalar_ram_load_store_success data_txns /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired ram /\
    R_hart retired final /\
    R_scalar_direct_translation_cache tlb2 final /\
    waiting = false /\ final_mem = mem /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem waiting trace HRetired /\
    exists translated,
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r entry) /\
      final = tick_clock_state (successful_try_step_state (sail_xwrite translated rd value))) \/
  (exists observed body t_active error executed t_exec,
    sail_run handle (Sail.run_hart_active step_no) (sampled, mem) observed body t_active /\
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (entry, mem) (Values.Err error) executed t_exec /\
    match error with
    | ST.ExecuteAs _ => True
    | _ => observed = ST.Step_Execute
          (error, active_base_instruction_info sampled raw instruction reentrant) /\ body = executed
    end).
Proof.
  intros cs priv eff va mem sampled entry raw instruction second va_high Hwidth Hwait Hempty Hpending Hsource_fetch
    Hfetch_bus Hinitial Hirq_rel Hupdate Hirq Hreenter Hfetch Hfetch_frame Hcache
    Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Hbounds Hsplit Hactive_data Hphysical Hcycle Hretire Hmacro.
  set (h_data := set_tlb h tlb1).
  destruct (scalar_fetch_data_hart_frame h s_irq fetched entry tlb1 ic1 Hirq_rel Hfetch_frame
    (fun r _ => eq_refl)) as (Hentry & Hlanding & _).
  assert (Hdata : R_hart h_data entry).
  { destruct Hentry as [Hpc Hx Hpriv Hmc Hsc Hex Hcnt Hinh Hf Hfc Hpmp Hw Hb].
    destruct Hb. constructor; try assumption. constructor; assumption. }
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hirq_active.
  destruct (scalar_exact_board_split_load_macro_reflects h_data s s_irq fetched
    rom ram step_no exit_wait w signed rs rd imm first reentrant t_update t_irq t_reenter t_fetch
    waiting final final_mem trace Hwidth Hwait Hinitial Hirq_active Hupdate Hirq Hreenter
    Hfetch Hlanding Hdata Hcache Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Hbounds Hsplit Hactive_data Hphysical Hmacro)
    as [(body & t_active & Hactive & Hread & Hwaiting & Hfinal & Hfinal_mem
      & Hobserve & Hcache_frame)
      | (observed & (fault_regs, fault_mem) & t_active & error & executed & t_exec
        & Hactive & Herror & Hexit)].
  - left.
    destruct Hread as (pa_low & pa_high & mid_tlb & tlb2 & walk_low & reads_low & walk_high
      & reads_high & mid_regs & translated & Htranslation_low & Htranslation_high & Hload & Hbus
      & Hsuccess & _ & _ & Hbody & _ & Hbody_cache & Htranslation_frame).
    set (bytes := mem_read_bytes ram pa_low (Z.to_nat first) ++ mem_read_bytes ram pa_high (Z.to_nat second)).
    set (value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes).
    set (data_txns := (walk_low ++ reads_low) ++ (walk_high ++ reads_high)).
    pose proof (f_equal fst Hbody) as Hwritten.
    change (body = sail_xwrite translated rd value) in Hwritten. subst body.
    pose proof (scalar_source_load_retirement_from_served_data cfg irqs mtime
      (vb_ram_base board) (vb_ram_size board) h ram w signed rd rs (sext64 imm)
      raw tlb1 ic1 tlb2 bytes fetch_txns data_txns
      Hwait Hpending Hempty Hsource_fetch Hload Hfetch_bus Hbus) as Hsource.
    pose proof (scalar_load_retired_hart_relation h s_irq fetched translated tlb2 ic1 rd value final
      Hirq_rel Hfetch_frame Htranslation_frame Hcycle Hretire Hfinal) as Hrelated.
    exists pa_low, pa_high, mid_tlb, tlb2, walk_low, reads_low, walk_high, reads_high.
    split; [exact Htranslation_low|]. split; [exact Htranslation_high|]. split; [exact Hsuccess|].
    split; [exact Hsource|]. split; [exact Hrelated|].
    split; [exact (Hcache_frame tlb2 Hbody_cache)|].
    split; [exact Hwaiting|]. split; [exact Hfinal_mem|]. split; [exact Hobserve|].
    exists translated. exact (conj Htranslation_frame Hfinal).
  - right. exists observed, (fault_regs, fault_mem), t_active, error, executed, t_exec.
    exact (conj Hactive (conj Herror Hexit)).
Qed.

Theorem scalar_exact_board_split_load_retirement_reflects `{FloatOps}
    h s s_irq fetched rom ram irqs mtime tlb1 ic1 fetch_txns
    step_no exit_wait w signed rs rd (imm : mword 12) first reentrant
    t_update t_irq t_reenter t_fetch waiting final final_mem trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let raw := encode_load w signed imm rs rd in
  let instruction := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, negb signed, width_bytes_Z w) in
  let second := width_bytes_Z w - first in
  let va_high := @add_vec_int 64 va first in
  (w = W8 -> signed = true) ->
  hart_wait h = false ->
  hart_sbuf h = [] ->
  select_pending_interrupt cs priv irqs mtime = None ->
  fetch_instr_using translate_addr_direct cfg h fetch_txns
    (FetchOk 4 raw (Some (I_Load w signed rd rs (sext64 imm))) tlb1 ic1) ->
  bus_txns_step bus fetch_txns ram ram ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  R_hart h s_irq ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) t_update ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled) ->
  R_scalar_direct_translation_cache tlb1 entry ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled entry eff ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  0 < first < width_bytes_Z w ->
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  scalar_exact_board_split_load_ram_permissions (set_tlb h tlb1) entry rom ram va w first ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  Sail.counter_priv_filter_bit (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s_irq)
    (ST.register_lookup sail_priv_reg s_irq) = ('b"0") ->
  sail_macro_step handle step_no exit_wait (fun _ => true) s mem waiting final final_mem trace ->
  (exists pa_low pa_high mid_tlb tlb2 walk_low reads_low walk_high reads_high,
    let bytes := mem_read_bytes ram pa_low (Z.to_nat first) ++ mem_read_bytes ram pa_high (Z.to_nat second) in
    let value := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
    let data_txns := (walk_low ++ reads_low) ++ (walk_high ++ reads_high) in
    let h_read := set_icache (set_tlb h tlb2) ic1 in
    let retired := retire_to (write_xreg h_read rd value) (bv_add_Z (hart_pc h) 4) in
    translate_addr_direct cfg cs tlb1 priv AccLoad va walk_low (TransOk pa_low mid_tlb) /\
    translate_addr_direct cfg cs mid_tlb priv AccLoad va_high walk_high (TransOk pa_high tlb2) /\
    Forall scalar_ram_load_store_success data_txns /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired ram /\
    R_hart retired final /\
    R_scalar_direct_translation_cache tlb2 final /\
    waiting = false /\ final_mem = mem /\
    sail_macro_observes_hart_outcome handle step_no exit_wait s mem waiting trace HRetired) \/
  (exists observed body t_active error executed t_exec,
    sail_run handle (Sail.run_hart_active step_no) (sampled, mem) observed body t_active /\
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (entry, mem) (Values.Err error) executed t_exec /\
    match error with
    | ST.ExecuteAs _ => True
    | _ => observed = ST.Step_Execute
          (error, active_base_instruction_info sampled raw instruction reentrant) /\ body = executed
    end).
Proof.
  intros cs priv eff va mem sampled entry raw instruction second va_high Hwidth Hwait Hempty Hpending Hsource_fetch
    Hfetch_bus Hinitial Hirq_rel Hupdate Hirq Hreenter Hfetch Hfetch_frame Hcache
    Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Hbounds Hsplit Hactive_data Hphysical Hcycle Hretire Hmacro.
  destruct (scalar_exact_board_split_load_retirement_reflects_with_frame
    h s s_irq fetched rom ram irqs mtime tlb1 ic1 fetch_txns step_no exit_wait w signed rs rd imm first reentrant
    t_update t_irq t_reenter t_fetch waiting final final_mem trace Hwidth Hwait Hempty Hpending
    Hsource_fetch Hfetch_bus Hinitial Hirq_rel Hupdate Hirq Hreenter Hfetch Hfetch_frame Hcache
    Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Hbounds Hsplit Hactive_data Hphysical Hcycle Hretire Hmacro)
    as [(pa_low & pa_high & mid_tlb & tlb2 & walk_low & reads_low & walk_high & reads_high
      & Hlow & Hhigh & Hsafe & Hsource & Hrelated & Hcache_out & Hwaiting & Hmem & Hobserve & _) | Herror].
  - left. exists pa_low, pa_high, mid_tlb, tlb2, walk_low, reads_low, walk_high, reads_high.
    exact (conj Hlow (conj Hhigh (conj Hsafe (conj Hsource (conj Hrelated
      (conj Hcache_out (conj Hwaiting (conj Hmem Hobserve)))))))).
  - now right.
Qed.
