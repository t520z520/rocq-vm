(** * Finalize a reflected translated floating-point store routed to CLINT

    The device route is allowed to change the CLINT component of the system
    state.  The shared routed-retirement finalizer carries that post-state
    through the board tick and Sail/device boundary. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PCBridge ClockBridge
  IrqEquivUpdateFull ScalarAccessBoardControls ScalarAccessBoardBoundary
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardClockSchedule
  ScalarAccessDirectTranslationCache ScalarAccessBoardSoftwareMip ScalarAccessUpdateMip
  SailBoardInputs
  LrScEquiv
  ClintEquiv_Profile
  IrqEquivTimerProfile
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessPointerMask
  Sv39EquivPmpScan
  Sv39EquivWalkRun
  ScalarAccessFpStoreExecution
  BoardMmioTrace
  ScalarAccessFpLoadExecution ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaFpTranslatedClintStoreRoute
  ScalarAccessBoardExactPmaBareDeviceStoreWidth
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaRoutedRetirementFinish
  ScalarAccessBoardExactPmaTimerOutcome.

Import ListNotations.
Open Scope Z_scope.

Local Definition fp_clint_board := sail_rva20s64_board_config 0x80000000.
Local Definition fp_clint_cfg := board_to_platform_cfg fp_clint_board 0.
Local Definition fp_clint_bus := bus_route_step fp_clint_board (MasterHart 0).
Local Definition fp_clint_handle := sail_scalar_physical_effects fp_clint_board.
Local Definition fp_clint_mem sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

(** The post-state is the one returned by the concrete CLINT route theorem.
    In particular, it need only preserve ROM/RAM/harts; CLINT may differ. *)
Theorem scalar_exact_board_observed_fp_clint_store_routed_finish `{FloatOps}
    sys post h s step_no retire txns final trace :
  let board := fp_clint_board in
  let sys_final := scalar_source_board_tick (scalar_source_board retire post (sys_ram sys)) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  sys_harts post = sys_harts sys ->
  sys_rom post = sys_rom sys ->
  sys_ram post = sys_ram sys ->
  hart_wait retire = false ->
  board_hart_step board 0%nat sys h (HBus txns) retire ->
  bus_txns_step fp_clint_bus txns sys post ->
  R_hart retire final ->
  R_scalar_direct_translation_cache (hart_tlb retire) final ->
  scalar_mip_software_frame (hart_csr retire) final ->
  scalar_board_controls_preserved s final ->
  R_sail_board_devices sys_final final ->
  R_sail_reservation (hart_reservation retire) final ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0 ->
  sail_macro_step fp_clint_handle step_no false (fun _ => true)
    s (fp_clint_mem sys) false final (fp_clint_mem sys) trace ->
  scalar_board_clocked_macro_execution board step_no sys h s sys_final retire final /\
  R_scalar_exact_board_boundary 0x80000000 sys_final retire final.
Proof.
  intros board sys_final Hboundary Hharts Hrom Hram Hwait Hstep Hbus Hrelated
    Hcache Hmip Hcontrols Hdevices Hreservation Hmhartid Hrun.
  eapply scalar_exact_board_routed_retirement_finish; eauto.
Qed.

(** The exact store event carried by the routed finish above.  This helper
    pins the event to the generated FP payload and the accepted CLINT address. *)
Theorem scalar_exact_board_fp_clint_store_event_exact
    pa fmt (source : word64) :
  let w := scalar_fp_access_width fmt in
  scalar_source_device_store_txn pa w source =
    (BusStore pa w (le_bytes_to_word64 (word_to_le_bytes w source)),
      BusOk (Z_to_bv 64 0)).
Proof. unfold scalar_source_device_store_txn. reflexivity. Qed.

(** Project the concrete route theorem's post-state equation into the frame
    facts needed by the generic retirement finalizer. *)
Theorem scalar_exact_board_fp_clint_store_post_frames sys post :
  post = BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (sys_clint post) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys) ->
  sys_harts post = sys_harts sys /\
  sys_rom post = sys_rom sys /\
  sys_ram post = sys_ram sys.
Proof.
  intros Hpost. destruct post as [harts rom ram clint plic uart blk sig].
  cbn in Hpost. inversion Hpost. repeat split; reflexivity.
Qed.

(** Reflect the actual translated FSW/FSD route together with the observed
    macro retirement.  The caller supplies the dispatch-side board step and
    final Sail state; the route itself computes the concrete CLINT post-state
    and the Sail execution from the translated entry state. *)
Theorem scalar_exact_board_observed_translated_fp_clint_store_reflects
    `{FloatOps} sys h s step_no fmt (imm : mword 12) (rs : reg_id)
    (src : freg_id) pa native tlb' walk pre retire final trace :
  let w := scalar_fp_access_width fmt in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let value := read_freg h src in
  let txn := scalar_source_device_store_txn pa w value in
  let mem := fp_clint_mem sys in
  is_aligned va w = true ->
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  translate_addr_direct fp_clint_cfg cs tlb priv AccStore va walk
    (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base fp_clint_board)
    (vb_ram_size fp_clint_board)) walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w = Some native ->
  R_hart h pre ->
  R_clint_hart_zero (sys_clint sys) pre ->
  R_scalar_direct_translation_cache tlb pre ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa pre)) ('b"1") = true ->
  scalar_pmm_disabled pre eff ->
  scalar_exact_board_sv39_controls 0x80000000 pre ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) pre = Z_to_bv 64 0 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait retire = false ->
  board_hart_step fp_clint_board 0%nat sys h (HBus (walk ++ [txn])) retire ->
  R_hart retire final ->
  R_scalar_direct_translation_cache (hart_tlb retire) final ->
  scalar_mip_software_frame (hart_csr retire) final ->
  scalar_board_controls_preserved s final ->
  (forall (post : SysState), R_sail_board_devices
    (scalar_source_board_tick (scalar_source_board retire post (sys_ram sys))) final) ->
  R_sail_reservation (hart_reservation retire) final ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) final = Z_to_bv 64 0 ->
  sail_macro_step fp_clint_handle step_no false (fun _ => true)
    s mem false final mem trace ->
  exists (translated written : ST.regstate) (post : SysState) ttrans execution_trace,
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base fp_clint_board)
      (vb_ram_size fp_clint_board) ttrans = walk /\
    sail_run fp_clint_handle (Sail.execute (scalar_sail_fp_store fmt imm rs src))
      (pre, mem) Sail.RETIRE_SUCCESS (written, mem) execution_trace /\
    R_hart (set_tlb h tlb') written /\
    R_scalar_direct_translation_cache tlb' written /\
    store_scalar_using translate_addr_direct fp_clint_cfg cs priv [] tlb va w
      (word_to_le_bytes w value) (walk ++ [txn]) (StoreOk [] tlb') /\
    bus_txns_step fp_clint_bus (walk ++ [txn]) sys post /\
    scalar_exact_board_timer_effect sys txn post /\
    board_mmio_trace fp_clint_board [txn] = [txn] /\
    R_clint_hart_zero (sys_clint post) written /\
    post = BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
      (sys_clint post) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys) /\
    scalar_board_clocked_macro_execution fp_clint_board step_no sys h s
      (scalar_source_board_tick (scalar_source_board retire post (sys_ram sys))) retire final /\
    R_scalar_exact_board_boundary 0x80000000
      (scalar_source_board_tick (scalar_source_board retire post (sys_ram sys))) retire final.
Proof.
  intros w cs priv tlb eff va value txn mem Halign Hstart Hend
    Htranslation Hram Hsingle Hallow Hnative Hhart Hclint Hcache Hpaging
    Hsatp Hstatus HS Hpmm Hcontrols Hid Hlegal Hboundary Hwait Hstep
    Hrelated Hfinal_cache Hmip Hfinal_controls Hdevices Hreservation
    Hmhartid Hrun.
  unfold fp_clint_cfg,
    ScalarAccessBoardExactPmaFpTranslatedClintStoreRoute.cfg,
    fp_clint_board,
    ScalarAccessBoardExactPmaFpTranslatedClintStoreRoute.board in Htranslation.
  destruct (scalar_exact_board_translated_aligned_fp_clint_store_route
    h sys fmt imm rs src pa native walk tlb' pre Halign Hstart Hend
    Htranslation Hram Hsingle Hallow Hnative Hhart Hclint Hcache Hpaging
    Hsatp Hstatus HS Hpmm Hcontrols Hid Hlegal)
    as (translated & written & post & ttrans & execution_trace & Hptw
      & Hexecute & Hwritten & Hwritten_cache & Hstore & Hroute & Heffect
      & Hproject & Hwritten_clint & Hpost & Hdevice_frame).
  assert (Hharts : sys_harts post = sys_harts sys /\
    sys_rom post = sys_rom sys /\ sys_ram post = sys_ram sys).
  { eapply scalar_exact_board_fp_clint_store_post_frames. exact Hpost. }
  assert (Hbus : bus_txns_step fp_clint_bus (walk ++ [txn]) sys post).
  { exact Hroute. }
  specialize (Hdevices post).
  destruct (scalar_exact_board_observed_fp_clint_store_routed_finish
    sys post h s step_no retire (walk ++ [txn]) final trace Hboundary
    (proj1 Hharts) (proj1 (proj2 Hharts)) (proj2 (proj2 Hharts)) Hwait
    Hstep Hbus Hrelated Hfinal_cache Hmip Hfinal_controls Hdevices
    Hreservation Hmhartid Hrun) as [Hclocked Hboundary_final].
  exists translated, written, post, ttrans, execution_trace.
  split; [exact Hptw|].
  split; [exact Hexecute|].
  split; [exact Hwritten|].
  split; [exact Hwritten_cache|].
  split; [exact Hstore|].
  split; [exact Hroute|].
  split; [exact Heffect|].
  split; [exact Hproject|].
  split; [exact Hwritten_clint|].
  split; [exact Hpost|].
  split; assumption.
Qed.
