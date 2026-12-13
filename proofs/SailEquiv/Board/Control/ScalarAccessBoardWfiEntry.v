(** * Concrete-board Bare WFI entry macro after a matching WFI fetch *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 PMP Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailScalarPhysicalBus
  SailPhysicalBus SeqMacroOutcome SeqMacro BoundaryOutcomeAgreement ScalarAccessMacroObservation
  ScalarAccessPmaRangeComposition HartStateEquiv MachineRegisterEquiv IrqEquivActive
  ClockBridge PCBridge SailBoardInputs IrqEquivUpdateFull ScalarAccessBoardBoundary
  ScalarAccessBoardTranslationProfile ScalarAccessBoardCachePostlude ScalarAccessUpdateMip ScalarAccessSampledNoIrq
  ScalarAccessDirectTranslationCache ScalarAccessBoardBareFetch RamChunks BareFetch
  WfiEquiv WfiEquiv_ActiveBody WfiEquiv_EntryMacro ActiveOpImm ScalarAccessActiveLoad
  PrivEquiv_MretSretMacro ScalarPagingProfilePreservation SatpModePreservation
  Sv39EquivPmpScan IrqEquivTimerProfile ScalarAccessBoardWfiEntryFull
  ScalarAccessBoardBoundaryComposition ScalarAccessSourceBoardMacro
  ScalarAccessBoardSoftwareMip FenceEquiv.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Lemma R_hart_wfi_fetch_cache h s tlb ic :
  R_hart h s -> R_hart (set_icache (set_tlb h tlb) ic) s.
Proof.
  intros [Hpc Hx Hpriv Hmc Hsc Hextra Hcount Hinh Hf Hfcsr Hpmp Hwait Hboundary].
  destruct Hboundary. constructor; try assumption. constructor; assumption.
Qed.

(** The fetch is derived from the concrete Bare RAM word. The only instruction
    premise is that the word at PC is WFI. The theorem builds the active Sail
    WFI step, the generated try_step wait transition and clock tick, the source
    labeled WFI step, its outcome observation, and the post-WFI hart relation. *)
Theorem scalar_sail_board_wfi_entry_macro `{FloatOps}
    ram_size sys h s step_no :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let pc := hart_pc h in
  let raw := ram_word32 ram pc in
  let hi := bv_add_Z pc 2 in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let tlb := hart_tlb h in
  let ic := icache_insert_half (icache_insert_half (hart_icache h) pc (ram_half ram pc))
    hi (ram_half ram hi) in
  let txns := [ram_read_txn ram RFetch (pc, W2); ram_read_txn ram RFetch (hi, W2)] in
  let h_body := set_icache (set_tlb h tlb) ic in
  let body := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4) in
  let info := active_base_instruction_info sampled raw (ST.WFI tt) false in
  let waiting := sail_wfi_wait_state body info in
  let h_final := enter_wfi cfg h_body 4 in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys ram) in
  let final := tick_clock_state waiting in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_priv h = PrivM \/ hart_priv h = PrivS ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  translation_active (hart_csr h) (hart_priv h) = false ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  raw = WfiEquiv_ActiveBody.wfi_base_word ->
  range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true ->
  pmp_check (csr_pmp (hart_csr h)) (hart_priv h) pc W4 AccFetch = true ->
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
  cfg_wfi_is_nop cfg = false ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) waiting)
    (ST.register_lookup sail_priv_reg waiting) = ('b"0") ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (ram_bus_step (vb_ram_base board) (vb_ram_size board)) h ram
      (mkHartMacroObservation HWfiEntered txns) h_final ram /\
    sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
      s mem true final mem trace /\
    sail_macro_observes_hart_outcome (sail_scalar_physical_effects board)
      step_no false s mem true trace HWfiEntered /\
    R_hart h_final final /\
    scalar_board_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_board_boundary sys_final h_final final.
Proof.
  intros board cfg irqs mtime rom ram mem pc raw hi s_irq sampled tlb ic txns h_body body info
    waiting h_final sys_final final Hsize Hboundary HS Hwait Hnone Hpriv Hprofile Hsatp Hbare Halign
    Hword Hrange Hpmp Hlegal Hwnop Hfilter.
  destruct Hboundary as [Hsingle Hhart0 Hbuffer Hrel Hdev Hcache Hcontrols Hsoftware].
  destruct (sail_scalar_update_mip_with_board_inputs ram_size sys step_no false h s mem
    Hrel HS Hdev Hsoftware) as (ti & Hirq & Hirq_rel & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s_irq)) ('b"1") = true).
  { unfold s_irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  assert (Hdispatch : exists td, sail_run (sail_scalar_physical_effects board)
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) td).
  { destruct (scalar_sampled_dispatch_none board h s_irq mem irqs mtime
      Hirq_rel HS_irq Hmip Hmask Hnone) as (td & Htd). now exists td. }
  destruct Hdispatch as (td & Hdispatch).
  pose proof (R_hart_sample_retirement h s_irq Hirq_rel) as Hsample.
  assert (Hsample_cache : R_scalar_direct_translation_cache (hart_tlb h) sampled).
  { apply (scalar_direct_cache_lookup_frame (hart_tlb h) s); [|exact Hcache].
    unfold sampled. rewrite sample_retirement_lookup_other by reflexivity.
    unfold s_irq. now apply ScalarAccessUpdateMip.scalar_mip_update_lookup. }
  pose proof (scalar_board_controls_through_irq_sample s) as Hsample_controls.
  assert (Hsample_sv39 : scalar_board_sv39_controls sampled).
  { eapply scalar_board_sv39_controls_frame; eauto. }
  assert (Hsample_misa : ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s).
  { unfold sampled, s_irq. now rewrite sample_retirement_lookup_other,
      ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  destruct Hsample_sv39 as [Hpma Hhtif Hukte Hsse Hpbmte].
  assert (Hlow : bv_extract 0 2 raw = Z_to_bv 2 3).
  { rewrite Hword. apply bv_eq. vm_compute. reflexivity. }
  destruct (scalar_sail_board_bare_fetch32 ram_size 0 h sampled rom ram
    ltac:(lia) Hsample
    (scalar_paging_registers_from_hart h sampled (hart_priv h) Hsample Hprofile Hsatp)
    Hbare Halign Hlow Hrange Hpmp Hlegal Hpma Hhtif)
    as (Hsource_fetch & Hbus & t_fetch & Hfetch).
  change (fetch_instr_direct cfg h txns
    (FetchOk 4 raw (decode32 raw) tlb ic)) in Hsource_fetch.
  change (sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
    (sampled, mem) (ST.F_Base raw) (sampled, mem) t_fetch) in Hfetch.
  assert (Hdecoded : decode32 raw = Some I_WFI).
  { rewrite Hword. vm_compute. reflexivity. }
  rewrite Hdecoded in Hsource_fetch.
  assert (Hbody_rel : R_hart h_body body).
  { unfold h_body, body. apply R_hart_put_sail_nextpc.
    apply R_hart_wfi_fetch_cache. exact Hsample. }
  pose proof (R_hart_active h s_irq Hirq_rel Hwait) as Hactive_irq.
  assert (Hlanding : ST.register_lookup (ST.R_bitvector_1 ST.elp) sampled = ('b"0")).
  { exact (R_hart_no_landing_pad h sampled Hsample). }
  assert (Hreenter : sail_run (sail_scalar_physical_effects board)
    (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) false (sampled, mem) []).
  { rewrite SailIrqUpdate.prevent_reentrance_breakpoint_any. constructor. }
  assert (Hdecode : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
    sampled (ST.WFI tt) sampled []).
  { change (sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      sampled (ST.WFI tt) sampled []).
    rewrite Hword, WfiEquiv_ActiveBody.sail_decode_wfi_base_word. constructor. }
  assert (Hexec_regs : exists te, sail_run (with_registers reject_effects)
    (Sail.execute_WFI tt) body (ST.Enter_Wait ST.WAIT_WFI) body te).
  { pose proof (R_hart_privilege h_body body Hbody_rel) as Hpriv_body.
    change (ST.register_lookup sail_priv_reg body = sail_privilege_of (hart_priv h)) in Hpriv_body.
    destruct Hpriv as [HM|HSup].
    - apply sail_execute_WFI_machine_runs.
      change (ST.register_lookup sail_priv_reg body = ST.Machine).
      now rewrite Hpriv_body, HM.
    - apply sail_execute_WFI_supervisor_runs.
      change (ST.register_lookup sail_priv_reg body = ST.Supervisor).
      now rewrite Hpriv_body, HSup. }
  destruct Hexec_regs as (te & Hexec_regs).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hdecode) as Hdecode_physical.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexec_regs) as Hexec.
  destruct (sail_run_hart_active_scalar_base (sail_scalar_physical_effects board)
    ltac:(intros T e [regs memory]; reflexivity) ltac:(intros; reflexivity)
    ltac:(intros; reflexivity)
    sampled mem sampled mem sampled mem body mem step_no raw (ST.WFI tt) false td [] t_fetch
    [] te (outcome := ST.Enter_Wait ST.WAIT_WFI)
    Hdispatch Hreenter Hfetch Hdecode_physical Hlanding I Hexec)
    as (tb & Hactive).
  assert (Hstart : R_scalar_board_boundary sys h s) by (constructor; assumption).
  assert (Hbody_tlb : ST.register_lookup sail_tlb_reg body = ST.register_lookup sail_tlb_reg s).
  { unfold body, put_sail_nextpc, sampled, s_irq.
    now rewrite register_lookup_set_other, sample_retirement_lookup_other,
      ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  assert (Hsoftware_irq : scalar_mip_software_frame (hart_csr h) s_irq).
  { eapply scalar_software_mip_frame_of_boundary; eassumption. }
  destruct (scalar_sail_board_wfi_entry_macro_full ram_size sys h s step_no
    raw ic s_irq body info ti tb Hsize Hstart Hnone Hwait Hpriv Hwnop Hsource_fetch
    Hbus Hirq Hactive_irq Hactive Hbody_rel Hfilter ltac:(intros; reflexivity)
    Hbody_tlb ltac:(intros; reflexivity) Hsoftware_irq)
    as (trace & Hsource & Hsail & Hobserved & Hrelated & Hboundary_final & Hexecution & _).
  exists trace. split; [exact Hsource|]. split; [exact Hsail|].
  split; [exact Hobserved|]. split; [exact Hrelated|]. now split.
Qed.
