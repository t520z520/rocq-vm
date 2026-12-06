(** * Full boundary composition for a concrete-board WFI entry *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus SailScalarPhysicalBus
  SeqMacroOutcome BoundaryOutcomeAgreement ScalarAccessBoardBoundary
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardWfiBoundary
  ScalarAccessWfiEntryFromRuns ScalarAccessBoardControls ScalarAccessUpdateMip
  ScalarAccessBoardPostlude ScalarAccessBoardSoftwareMip SailBoardInputs
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace RamChunks FenceEquiv
  HartStateEquiv WfiEquiv PCBridge ClockBridge IrqEquivTimerProfile IrqEquivSourceMipBridge IrqEquivUpdateFull
  ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.

(** The board-specific fetch adapter supplies the matched source and generated
    fetch runs. This layer assembles those with the generated WFI body and
    carries the complete one-hart board boundary through the wait clock. *)
Theorem scalar_sail_board_wfi_entry_macro_from_runs `{FloatOps}
    ram_size sys h s step_no txns raw tlb1 ic1 s_irq s_body info ti tb :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let h_body := set_icache (set_tlb h tlb1) ic1 in
  let h' := enter_wfi cfg h_body 4 in
  let final := tick_clock_state (sail_wfi_wait_state s_body info) in
  let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_wait h = false ->
  hart_priv h = PrivM \/ hart_priv h = PrivS ->
  cfg_wfi_is_nop cfg = false ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some I_WFI) tlb1 ic1) ->
  bus_txns_step bus txns (sys_ram sys) (sys_ram sys) ->
  Forall scalar_ram_load_store_success txns ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info)) (s_body, mem) tb ->
  R_hart h_body s_body ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) (sail_wfi_wait_state s_body info))
    (ST.register_lookup sail_priv_reg (sail_wfi_wait_state s_body info)) = ('b"0") ->
  (forall r, r <> sail_tlb_reg ->
    ST.register_lookup r (sample_retirement_state s_irq) =
      ST.register_lookup r (sample_retirement_state (sail_mip_before_callback s))) ->
  R_scalar_direct_translation_cache tlb1 s_body ->
  (forall r, r <> sail_tlb_reg ->
    ST.register_lookup r s_body =
      ST.register_lookup r (put_sail_nextpc (sample_retirement_state s_irq)
        (@add_vec_int 64 (sail_pc (sample_retirement_state s_irq)) 4))) ->
  scalar_mip_software_frame (hart_csr h) s_irq ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HWfiEntered txns) h' (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true) s mem true final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem true trace HWfiEntered /\
    R_hart h' final /\
    R_scalar_board_boundary sys' h' final /\
    scalar_board_macro_execution board step_no sys h s sys' h' final /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
      sys sys'.
Proof.
  intros board cfg irqs mtime mem handle bus h_body h' final sys'
    Hsize Hboundary Hselect Hwait Hpriv Hnop Hfetch Hbus Hsuccess Hirq Hactive Hbody
    Hrel Hfilter Hfetch_frame Hcache_body Hbody_frame Hsoftware_irq.
  assert (Hinitial : ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt).
  { exact (R_hart_active h s (scalar_boundary_hart_related sys h s Hboundary) Hwait). }
  destruct (scalar_sail_wfi_entry_macro_from_runs board step_no irqs mtime bus
    h (sys_ram sys) (sys_ram sys) txns 4 raw tlb1 ic1 s mem s_irq mem s_body mem info ti tb
    (scalar_boundary_sbuf_empty _ _ _ Hboundary) Hwait Hselect Hfetch Hpriv Hnop Hbus
    Hirq Hinitial Hactive Hbody Hrel Hfilter)
    as (trace & Hsource & Hmacro & Hobserved & Hhart).
  assert (Hrequests : scalar_ram_macro_requests board txns).
  { change (scalar_ram_macro_requests board
      (macro_bus_trace (mkHartMacroObservation HWfiEntered txns))).
    eapply scalar_hart_ram_macro_trace_routable; [exact Hsuccess|exact Hsource]. }
  assert (Hschedule : clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after) sys sys').
  { unfold sys'. eapply scalar_sail_board_source_macro_realizes_sys_steps
      with (observation := mkHartMacroObservation HWfiEntered txns).
    - exact (scalar_sail_board_ram_trace_routes ram_size).
    - exact (scalar_boundary_single_hart sys h s Hboundary).
    - exact (scalar_boundary_hart0 sys h s Hboundary).
    - exact Hrequests.
    - exact Hsource. }
  assert (Hdevices_body : R_sail_board_devices sys s_body).
  { eapply scalar_fetch_data_preserves_board_devices with
      (s := s) (fetched := sample_retirement_state s_irq).
    - exact Hfetch_frame.
    - exact Hbody_frame.
    - exact (scalar_boundary_devices_related sys h s Hboundary). }
  assert (Hsource_tlb : hart_tlb h' = tlb1).
  { unfold h', h_body, enter_wfi. rewrite Hnop. destruct h; reflexivity. }
  assert (Hcache : R_scalar_direct_translation_cache (hart_tlb h') final).
  { rewrite Hsource_tlb. now apply scalar_wfi_entry_direct_cache_frame. }
  assert (Hcontrols_body : scalar_board_controls_preserved s s_body).
  { exact (scalar_board_controls_through_translation s
      (sample_retirement_state s_irq) s_body Hfetch_frame Hbody_frame). }
  assert (Hcontrols : scalar_board_controls_preserved s final).
  { exact (scalar_wfi_entry_controls_frame s s_body info Hcontrols_body). }
  assert (Hcsr : hart_csr h' = bump_counters false (hart_csr h)).
  { unfold h'. rewrite (scalar_wfi_entry_csr_frame cfg h_body 4 Hnop).
    unfold h_body. destruct h; reflexivity. }
  assert (Hsoftware_wait : scalar_mip_software_frame
      (bump_counters false (hart_csr h)) final).
  { assert (Hsoftware_body : scalar_mip_software_frame (hart_csr h) s_body).
    { eapply scalar_software_mip_frame_congr with (cs := hart_csr h) (s := s_irq).
      - reflexivity.
      - reflexivity.
      - unfold sail_mip_raw.
        rewrite Hbody_frame by discriminate.
        unfold put_sail_nextpc.
        rewrite register_lookup_set_other by reflexivity.
        now rewrite sample_retirement_lookup_other by reflexivity.
      - exact Hsoftware_irq. }
    exact (scalar_wfi_entry_software_mip_frame (hart_csr h) s_body info Hsoftware_body). }
  assert (Hsoftware : scalar_mip_software_frame (hart_csr h') final).
  { now rewrite Hcsr. }
  assert (Hboundary_final : R_scalar_board_boundary sys' h' final).
  { eapply scalar_board_wfi_boundary_after_postlude.
    - exact Hboundary.
    - reflexivity.
    - exact (R_hart_sbuf_nil _ _ Hhart).
    - exact Hhart.
    - exact Hdevices_body.
    - exact Hcache.
    - exact Hcontrols.
    - exact Hsoftware. }
  assert (Hexecution : scalar_board_macro_execution board step_no sys h s sys' h' final).
  { constructor.
    - exact Hschedule.
    - now exists true, trace.
    - intros _. exact Hboundary_final. }
  exists trace. split; [exact Hsource|]. split; [exact Hmacro|].
  split; [exact Hobserved|]. split; [exact Hhart|].
  split; [exact Hboundary_final|]. now split.
Qed.

(** The Bare instance derives the fetch success and direct-cache premises. *)
Theorem scalar_sail_board_wfi_entry_macro_full `{FloatOps}
    ram_size sys h s step_no raw ic1 s_irq s_body info ti tb :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let handle := sail_scalar_physical_effects board in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let txns := [ram_read_txn (sys_ram sys) RFetch (pc, W2);
               ram_read_txn (sys_ram sys) RFetch (hi, W2)] in
  let tlb1 := hart_tlb h in
  let h_body := set_icache (set_tlb h tlb1) ic1 in
  let h' := enter_wfi cfg h_body 4 in
  let final := tick_clock_state (sail_wfi_wait_state s_body info) in
  let sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)) in
  0 < ram_size <= 0x80000000 ->
  R_scalar_board_boundary sys h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  hart_wait h = false ->
  hart_priv h = PrivM \/ hart_priv h = PrivS ->
  cfg_wfi_is_nop cfg = false ->
  fetch_instr_direct cfg h txns (FetchOk 4 raw (Some I_WFI) tlb1 ic1) ->
  bus_txns_step bus txns (sys_ram sys) (sys_ram sys) ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.run_hart_active step_no)
    (sample_retirement_state s_irq, mem)
    (ST.Step_Execute (ST.Enter_Wait ST.WAIT_WFI, info)) (s_body, mem) tb ->
  R_hart h_body s_body ->
  Sail.counter_priv_filter_bit
    (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) (sail_wfi_wait_state s_body info))
    (ST.register_lookup sail_priv_reg (sail_wfi_wait_state s_body info)) = ('b"0") ->
  (forall r, r <> sail_tlb_reg ->
    ST.register_lookup r (sample_retirement_state s_irq) =
      ST.register_lookup r (sample_retirement_state (sail_mip_before_callback s))) ->
  ST.register_lookup sail_tlb_reg s_body = ST.register_lookup sail_tlb_reg s ->
  (forall r, r <> sail_tlb_reg ->
    ST.register_lookup r s_body =
      ST.register_lookup r (put_sail_nextpc (sample_retirement_state s_irq)
        (@add_vec_int 64 (sail_pc (sample_retirement_state s_irq)) 4))) ->
  scalar_mip_software_frame (hart_csr h) s_irq ->
  exists trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HWfiEntered txns) h' (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true) s mem true final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem true trace HWfiEntered /\
    R_hart h' final /\
    R_scalar_board_boundary sys' h' final /\
    scalar_board_macro_execution board step_no sys h s sys' h' final /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after)
      sys sys'.
Proof.
  intros board cfg irqs mtime mem handle bus pc hi txns tlb1 h_body h' final sys'
    Hsize Hboundary Hselect Hwait Hpriv Hnop Hfetch Hbus Hirq Hactive Hbody
    Hrel Hfilter Hfetch_frame Htlb Hbody_frame Hsoftware_irq.
  assert (Hsuccess : Forall scalar_ram_load_store_success txns).
  { unfold txns. constructor; [apply scalar_ram_read_txn_success|].
    constructor; [apply scalar_ram_read_txn_success|constructor]. }
  assert (Hcache : R_scalar_direct_translation_cache tlb1 s_body).
  { eapply (scalar_direct_cache_lookup_frame tlb1 s);
      [exact Htlb|exact (scalar_boundary_direct_cache sys h s Hboundary)]. }
  exact (scalar_sail_board_wfi_entry_macro_from_runs ram_size sys h s step_no
    txns raw tlb1 ic1 s_irq s_body info ti tb Hsize Hboundary Hselect Hwait Hpriv Hnop
    Hfetch Hbus Hsuccess Hirq Hactive Hbody Hrel Hfilter Hfetch_frame Hcache Hbody_frame Hsoftware_irq).
Qed.
