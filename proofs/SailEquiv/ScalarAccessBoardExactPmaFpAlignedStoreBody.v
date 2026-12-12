(** * Reconstruct the source RAM store from an actual aligned FSW or FSD *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv FenceEquiv
  ScalarAccessPointerMask ScalarMstatusModePreservation ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslationReflect Sv39EquivPmpScan
  ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad ScalarAccessAlignedRange ScalarAccessTranslatedAlignment
  ScalarAccessBoardExactPmaRamRange MemComposition
  ScalarAccessExecuteStore ScalarAccessStoreMacro ScalarAccessVirtualWriteInversion
  ScalarAccessBoardExactPmaStoreSetupInversion ScalarAccessExecuteStoreInversion
  ScalarAccessFpStoreExecution ScalarAccessFpStoreInversion ScalarAccessFpLoadExecution
  FloatEquiv_Freg SailRunDeterminism ScalarAccessPmaRangeComposition
  ScalarAccessBoardExactPmaStoreFragmentWriteReflect
  ScalarAccessBoardExactPmaStoreFragmentFromRamBase ScalarAccessActiveBaseInversion ActiveOpImm PCBridge ClockBridge.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_exact_board_fp_reflected_aligned_store
    h body rom ram fmt (rs1 : reg_id) (src : freg_id) (imm : mword 12)
    (final : ST.regstate * SailPhysicalMemory) : Prop :=
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let w := scalar_fp_access_width fmt in
  let len := width_bytes w in
  let bytes := word_to_le_bytes w (read_freg h src) in
  exists pa translated tlb' walk,
    let buffer := sbuf_enqueue_bytes_aux pa bytes in
    let final_ram := mem_write_bytes ram pa bytes in
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') /\
    is_aligned pa w = true /\
    bus_txns_step bus walk ram ram /\
    store_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va w bytes walk
      (StoreOk buffer tlb') /\
    bus_txns_step bus (scalar_drain_txns buffer) ram final_ram /\
    bus_txns_step bus (walk ++ scalar_drain_txns buffer) ram final_ram /\
    final = (translated, mkSailPhysicalMemory rom final_ram) /\
    R_hart (set_tlb h tlb') translated /\
    R_scalar_direct_translation_cache tlb' translated /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body).

Theorem scalar_exact_board_fp_aligned_store_execute_reflects
    h body rom ram fmt (rs1 : reg_id) (src : freg_id) (imm : mword 12) outcome final trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let w := scalar_fp_access_width fmt in
  let len := width_bytes w in
  let bytes := word_to_le_bytes w (read_freg h src) in
  R_hart h body ->
  R_scalar_direct_translation_cache (hart_tlb h) body ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled body eff ->
  scalar_exact_board_sv39_controls 0x80000000 body ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = true ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.execute (scalar_sail_fp_store fmt imm rs1 src))
    (body, mem) outcome final trace ->
  (outcome = Sail.RETIRE_SUCCESS /\
    scalar_exact_board_fp_reflected_aligned_store h body rom ram fmt rs1 src imm final) \/
  (exists error t_virtual,
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs1) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
        (scalar_store_payload w (read_freg h src)) (ST.Store ST.Data) false false false)
      (body, mem) (Values.Err error) final t_virtual /\ outcome = error).
Proof.
  intros board cfg handle bus cs priv eff va mem w len bytes Hhart Hcache Hpaging Hsatp Hstatus
    Hpmm Hcontrols Hlegal Haligned Hram_base Hrun.
  assert (Hno_extra : forall T (error : ST.exception) st, handle T (SI.ExtraOutcome error) st = None).
  { intros T error [regs memory]. reflexivity. }
  destruct (scalar_sail_fp_store_run_inversion handle Hno_extra fmt imm rs1 src
    (body, mem) outcome final trace Hrun)
    as (value & read_state & result & t_source & t_virtual & Hfread & Hvirtual & Houtcome & _).
  destruct (fp_rF_bits_runs reject_effects body src) as (t_expected & Hexpected).
  pose proof (R_hart_freg _ _ src Hhart) as Hfreg.
  change (read_freg h src = sail_fread2 body src) in Hfreg.
  rewrite <- Hfreg in Hexpected.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexpected) as Hexpected_board.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hfread Hexpected_board)
    as (-> & -> & _).
  set (data := scalar_store_payload w (read_freg h src)) in *.
  change (sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (Sail.sign_extend' 64 imm) (width_bytes_Z w)
      data (ST.Store ST.Data) false false false)
    (body, mem) result final t_virtual) in Hvirtual.
  destruct result as [stored|error].
  2: right; now exists error, t_virtual.
  left.
  destruct (sail_vmem_write_success_inversion handle Hno_extra
    (ST.Regidx rs1) (Sail.sign_extend' 64 imm) (width_bytes_Z w) data (body, mem) final t_virtual
    stored Hvirtual) as (actual_info & configured & actual_va & addressed & t_info & t_addr
    & t_write & Hinfo & Haddr & Hwrite & _).
  destruct (sail_exact_board_store_setup_inversion 0x80000000 h body mem w rs1 imm
    actual_info (ST.Ext_DataAddr_OK actual_va) configured addressed t_info t_addr
    Hhart Hpaging Hsatp Hstatus Hpmm Hinfo Haddr)
    as (Hai & Hconfigured & Hvalue & Haddressed & t_paging & Hpaging_run).
  subst actual_info configured addressed.
  injection Hvalue as Hva. fold va in Hva. subst actual_va.
  set (info := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}) in *.
  set (paged := translation_active cs eff).
  pose proof (scalar_virtual_ranges_aligned va w paged Haligned) as Hranges.
  destruct (sail_scalar_virtual_ranges_agree va paged w) as (first & second & Hsplit & Hplan).
  assert (Hsingle : (paged && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite Hranges in Hplan.
    destruct (paged && (0 <? second)); [discriminate Hplan|reflexivity]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg body).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg reg) (body, mem) current (body, mem) pre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as [pre Hpre].
  destruct (sail_vmem_write_addr_single_fragment_inversion
    board (ST.Virtaddr va) w info data (Values.Ok stored) (body, mem) final
    current paged first second pre t_paging t_write Hpre
    ltac:(apply MemComposition.memory_trigger_before_disabled)
    eq_refl Hsplit Hsingle Hpaging_run Hwrite) as (fragment_trace & Hfragment & _).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hlen : (1 <= len <= 8)%nat) by (destruct w; cbv [len width_bytes]; lia).
  pose proof (scalar_exact_board_observed_store_fragment_route_from_ram_base
    0x80000000 h body rom ram va len info data stored final fragment_trace
    Hsize Hlen Hhart Hcache Hpaging Hsatp Hcontrols Hlegal eq_refl Hram_base Hfragment)
    as Hroute.
  destruct (scalar_exact_board_observed_store_fragment_write_reflects
    0x80000000 h body rom ram va len info data stored final fragment_trace
    Hsize Hlen Hhart Hcache Hpaging Hsatp Hcontrols Hlegal eq_refl Hroute Hfragment)
    as (pa & translated & tlb' & walk & t_translate & t_value
      & _ & Hsource & _ & Hwalk & _ & Hdrain & Hbus & _ & Hfinal & _
      & Hrelated & Hcache' & Hframe).
  assert (Hbytes : bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned data) = bytes).
  { unfold len, data, bytes. exact (scalar_store_payload_agrees w (read_freg h src)). }
  set (written := bv_to_little_endian (Z.of_nat len) 8 (bv_unsigned data)) in Hbytes.
  change (bus_txns_step bus (scalar_drain_txns (sbuf_enqueue_bytes_aux pa written))
    ram (mem_write_bytes ram pa written)) in Hdrain.
  change (bus_txns_step bus (walk ++ scalar_drain_txns (sbuf_enqueue_bytes_aux pa written))
    ram (mem_write_bytes ram pa written)) in Hbus.
  change (final = (translated, mkSailPhysicalMemory rom (mem_write_bytes ram pa written))) in Hfinal.
  rewrite Hbytes in Hdrain, Hbus, Hfinal.
  pose proof (translate_addr_direct_success_preserves_alignment cfg cs (hart_tlb h)
    priv AccStore va walk pa tlb' w Hsource Haligned) as Hpa.
  destruct (Hroute pa walk tlb' Hsource Hwalk) as [Hchecks Hrange].
  pose proof (scalar_exact_board_sv39_controls_after_translation 0x80000000 body translated
    Hframe Hcontrols) as [Htable _ _ _ _].
  destruct (scalar_exact_board_ram_range_permissions 0x80000000 translated pa len true
    Hsize Hlen Hrange Htable) as (Hpma & _ & Hnowrap & _ & _).
  destruct (store_scalar_aligned_range_ram_effect translate_addr_direct cfg cs priv
    (hart_tlb h) va pa w tlb' walk ram (vb_ram_base board) (vb_ram_size board)
    pma_ram_attrs (read_freg h src) Haligned Hpa Hsource Hpma eq_refl Hchecks Hrange Hnowrap)
    as [Hstore_scalar _].
  split; [exact Houtcome|].
  exists pa, translated, tlb', walk.
  split; [exact Hsource|]. split; [exact Hpa|]. split; [exact Hwalk|].
  split; [exact Hstore_scalar|].
  split; [exact Hdrain|]. split; [exact Hbus|].
  split; [exact Hfinal|]. split; [exact Hrelated|]. exact (conj Hcache' Hframe).
Qed.

Theorem scalar_exact_board_fp_aligned_active_store_reflects
    h s fetched rom ram step_no fmt rs src (imm : bv 12) raw reentrant
    t_irq t_reenter t_fetch t_decode observed final trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  let body := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  let instruction := scalar_sail_fp_store fmt imm rs src in
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg s))
    (s, mem) None (s, mem) t_irq ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg s))
    (s, mem) reentrant (s, mem) t_reenter ->
  sail_run handle (Sail.fetch tt) (s, mem) (ST.F_Base raw) (fetched, mem) t_fetch ->
  sail_run handle (Sail.ext_decode raw) (fetched, mem) instruction (fetched, mem) t_decode ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  R_hart h body ->
  R_scalar_direct_translation_cache (hart_tlb h) body ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled body eff ->
  scalar_exact_board_sv39_controls 0x80000000 body ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  is_aligned va w = true ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs (hart_tlb h) priv AccStore va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    0x80000000 <= bv_unsigned pa) ->
  sail_run handle (Sail.run_hart_active step_no) (s, mem) observed final trace ->
  (exists t_exec,
    sail_run handle (Sail.execute instruction)
      (body, mem) Sail.RETIRE_SUCCESS final t_exec /\
    observed = ST.Step_Execute
      (ST.Retire_Success tt, active_base_instruction_info s raw instruction reentrant) /\
    scalar_exact_board_fp_reflected_aligned_store h body rom ram fmt rs src imm final) \/
  (exists error executed t_exec,
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (scalar_store_payload w (read_freg h src)) (ST.Store ST.Data) false false false)
      (body, mem) (Values.Err error) executed t_exec /\
    match error with
    | ST.ExecuteAs _ => True
    | _ => observed = ST.Step_Execute
          (error, active_base_instruction_info s raw instruction reentrant) /\ final = executed
    end).
Proof.
  intros board cfg handle bus w cs priv eff va mem body instruction Hirq Hreenter Hfetch Hdecode Help Hhart Hcache
    Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Haligned Hram_base Hrun.
  destruct (sail_run_hart_active_matched_base_execution_inversion board step_no s mem
    fetched mem fetched mem raw instruction reentrant t_irq t_reenter t_fetch t_decode observed final trace
    Hirq Hreenter Hfetch Hdecode Help Hrun) as (executed & outcome & t_exec & Hexec & Hexit).
  destruct (scalar_exact_board_fp_aligned_store_execute_reflects h body rom ram
    fmt rs src imm outcome executed t_exec Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Haligned Hram_base Hexec)
    as [(Hsuccess & Hdata) | (error & t_virtual & Herror & Heq)].
  - left. subst outcome.
    change (observed = ST.Step_Execute
      (ST.Retire_Success tt, active_base_instruction_info s raw instruction reentrant) /\
      final = executed) in Hexit.
    destruct Hexit as (Hobserved & Hfinal). subst executed.
    exists t_exec. exact (conj Hexec (conj Hobserved Hdata)).
  - right. subst outcome. eauto.
Qed.
