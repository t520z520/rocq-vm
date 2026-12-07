(** * Exact-PMA clocked board round for a Bare W8 mtimecmp[0] STORE *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPostlude
  PCBridge ClockBridge FenceEquiv SailIrqUpdate SailBoardInputs HartStateEquiv ClintEquiv_Profile
  SailScalarPhysicalBus SailPhysicalBus SeqMacro SeqMacroOutcome TryStepSuccess XRegBridge
  IrqEquivTimerProfile IrqEquivSourceMipBridge IrqEquivUpdateFull SigEquiv BoundaryOutcomeAgreement
  ScalarAccessSourceBoardMacro ScalarMstatusModePreservation
  ScalarAccessPaging ScalarAccessPointerMask Sv39EquivPmpScan
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessDeviceLoadMacro
  ScalarAccessBoardMtimecmpRead ScalarAccessBoardMtimecmpFromFetch ScalarAccessBoardClintMacroSchedule BoardMmioTrace
  ScalarAccessFetchDataFrame ScalarAccessCounterGates
  ScalarAccessSampledNoIrq ScalarAccessBoardClintCheckedRead ScalarAccessBoardSoftwareMip
  ScalarAccessBoardControls ScalarAccessBoardPostlude ScalarAccessBoardCachePostlude
  ScalarAccessDirectTranslationCache ScalarAccessBoardTranslationProfile
  ScalarAccessUpdateMip ScalarAccessLoadState ScalarAccessBoardScalarSetup MisaPreservation
  MemComposition RamChunks StoreBuffer ScalarPagingProfilePreservation SatpModePreservation LrScEquiv
  PmpEquiv ScalarAccessPmpScan SailScalarPhysicalBusEmbed ScalarAccessPmaRangeComposition ScalarAccessSetupPmm
  ScalarAccessBareTranslation ScalarAccessVirtualRead ScalarAccessBoardBareMtimeReadable
  ScalarAccessBoardBareMtimeLoadMacro WfiBoundary ICacheBoundary ScalarAccessLoadRawDecode
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardSourceFetchTotal ScalarAccessSourceRamTrace ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile ScalarAccessBoardInitialBare
  MacroSchedule ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaTimerStore ScalarAccessBoardMtimecmpRoute ScalarAccessBoardMtimecmpWrite
  ScalarAccessBoardExactPmaRoutedDeviceStoreRound
  ScalarAccessExecuteStore ScalarAccessActiveStore ScalarAccessVirtualEntry
  ScalarAccessRetiredMacro ScalarAccessRetiredState ScalarAccessMacroObservation
  ScalarAccessStoreRawDecode EcallEbreakEquiv MachineRegisterEquiv.

Import ListNotations.
Open Scope Z_scope.


Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition pa := scalar_board_mtimecmp0_write_pa.

Theorem scalar_exact_board_mtimecmp0_store_from_matched_fetch_with_controls `{FloatOps}
    sys h s step_no (imm : mword 12) (rs1 rs2 : reg_id) tlb ic fetch_bus fetched tf :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let raw := encode_store W8 imm rs1 rs2 in
  let h_read := set_icache (set_tlb h tlb) ic in
  let value := read_xreg h rs2 in
  let sys_written := scalar_source_write_mtimecmp0 sys value in
  let h_body := set_sbuf h_read [] in
  let h_final := retire_to h_body (bv_add_Z (hart_pc h) 4) in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys_written ram) in
  let txn := scalar_source_mtimecmp0_store_txn value in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) ram fetch_bus
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched tf ->
  icache_byte_matches_ram ram (hart_icache h) ->
  bv_add (read_xreg h rs1) (sext64 imm) = pa ->
  eff = PrivM ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W8 AccStore = true ->
  exists final trace,
    board_mmio_trace board (fetch_bus ++ [txn]) = [txn] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (bus_route_step board (MasterHart 0)) h sys
      (mkHartMacroObservation HRetired (fetch_bus ++ [txn])) h_final sys_written /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final) /\
    scalar_board_controls_preserved s final.
Proof.
  intros irqs mtime ram mem s_irq sampled cs eff raw h_read value sys_written h_body
    h_final sys_final txn Hboundary Hwait Hnone Hmatch Hcoherent Hva Hmachine Hstatus Hprofile
    Hsatp Hpmm0 Hlegal Hallow.
  apply (scalar_exact_board_clint_w8_store_from_matched_fetch sys h s step_no imm rs1 rs2
    tlb ic fetch_bus fetched tf pa
    (fun data state => ST.register_set r_mtimecmp data state)
    (fun data st => mkClintState (clint_msip_map st) (<[0%nat := data]> (clint_mtimecmp_map st)) (clint_mtime st))
    Hboundary Hwait Hnone Hmatch Hcoherent Hva Hmachine Hstatus Hprofile Hsatp Hpmm0 Hlegal Hallow
    eq_refl eq_refl eq_refl eq_refl).
  - intros state Hhartid.
    exact (scalar_sail_board_mtimecmp0_within_mmio_writable board state mem Hhartid).
  - exact (fun state Hhartid Hclint =>
      scalar_sail_board_mtimecmp0_w8_write_round 0x80000000 sys state value Hhartid Hclint).
  - intros state q Htime Hcmp Hip.
    now apply register_lookup_set_other, register_beq_false_of_neq.
Qed.

Theorem scalar_exact_board_mtimecmp0_store_from_matched_fetch `{FloatOps}
    sys h s step_no (imm : mword 12) (rs1 rs2 : reg_id) tlb ic fetch_bus fetched tf :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let raw := encode_store W8 imm rs1 rs2 in
  let h_read := set_icache (set_tlb h tlb) ic in
  let value := read_xreg h rs2 in
  let sys_written := scalar_source_write_mtimecmp0 sys value in
  let h_body := set_sbuf h_read [] in
  let h_final := retire_to h_body (bv_add_Z (hart_pc h) 4) in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys_written ram) in
  let txn := scalar_source_mtimecmp0_store_txn value in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) ram fetch_bus
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched tf ->
  icache_byte_matches_ram ram (hart_icache h) ->
  bv_add (read_xreg h rs1) (sext64 imm) = pa ->
  eff = PrivM ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W8 AccStore = true ->
  exists final trace,
    board_mmio_trace board (fetch_bus ++ [txn]) = [txn] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime
      (bus_route_step board (MasterHart 0)) h sys
      (mkHartMacroObservation HRetired (fetch_bus ++ [txn])) h_final sys_written /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final).
Proof.
  intros irqs mtime ram mem s_irq sampled cs eff raw h_read value sys_written h_body
    h_final sys_final txn Hboundary Hwait Hnone Hmatch Hcoherent Hva Hmachine Hstatus Hprofile
    Hsatp Hpmm0 Hlegal Hallow.
  destruct (scalar_exact_board_mtimecmp0_store_from_matched_fetch_with_controls sys h s step_no
    imm rs1 rs2 tlb ic fetch_bus fetched tf Hboundary Hwait Hnone Hmatch Hcoherent Hva Hmachine
    Hstatus Hprofile Hsatp Hpmm0 Hlegal Hallow)
    as (final & trace & Hprojection & Hmain & Hrun & Houtcome & Hclocked & Hexact & Hicache & _).
  exists final, trace.
  exact (conj Hprojection (conj Hmain (conj Hrun (conj Houtcome
    (conj Hclocked (conj Hexact Hicache)))))).
Qed.

(** Reflect a raw sampled STORE and retain the clocked CLINT update. *)
Theorem scalar_exact_board_mtimecmp0_store_actual_sampled_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no raw rs1 rs2 delta fetched tf :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let value := read_xreg h rs2 in
  let sys_written := scalar_source_write_mtimecmp0 sys value in
  let txn := scalar_source_mtimecmp0_store_txn value in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
  decode32 raw = Some (I_Store W8 rs1 rs2 delta) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) tf ->
  bv_add (read_xreg h rs1) delta = pa ->
  eff = PrivM ->
  scalar_pmm_disabled s PrivM ->
  pmp_check (csr_pmp cs) eff pa W8 AccStore = true ->
  exists txns tlb ic final trace,
    let h_read := set_icache (set_tlb h tlb) ic in
    let h_final := retire_to (set_sbuf h_read []) (bv_add_Z (hart_pc h) 4) in
    let sys_final := scalar_source_board_tick (scalar_source_board h_final sys_written ram) in
    board_mmio_trace board (txns ++ [txn]) = [txn] /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime (bus_route_step board (MasterHart 0))
      h sys (mkHartMacroObservation HRetired (txns ++ [txn])) h_final sys_written /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final).
Proof.
  intros irqs mtime ram mem sampled cs eff value sys_written txn
    Hreach Hboundary Hwait Hnone Hop Hdecode Hcoherent Hactual Hva Hmachine Hpmm_m Hallow.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & _).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched tf
    Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (txns & tlb & ic & Hmatch & _).
  destruct (scalar_store_raw_decode raw W8 rs1 rs2 delta Hop Hdecode) as (imm & Hraw & Hdelta).
  subst raw delta.
  assert (Hpmm : scalar_pmm_disabled s eff) by now rewrite Hmachine.
  destruct (scalar_exact_board_mtimecmp0_store_from_matched_fetch sys h s step_no imm rs1 rs2
    tlb ic txns fetched tf Hboundary Hwait Hnone Hmatch Hcoherent Hva Hmachine Hstatus Hpaging Hsatp
    Hpmm Hlegal Hallow)
    as (final & trace & Hprojection & Hmain & Hrun & Houtcome & Hclocked & Hexact & Hicache).
  exists txns, tlb, ic, final, trace.
  exact (conj Hprojection (conj Hmain (conj Hrun (conj Houtcome
    (conj Hclocked (conj Hexact Hicache)))))).
Qed.

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_mtimecmp0_store_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  exists raw fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h,
      related sys h s ->
      mem = board_memory sys ->
      exists rs1 rs2 delta,
        let cs := hart_csr h in
        let eff := effective_priv cs (hart_priv h) AccStore in
        bv_extract 0 7 raw = Z_to_bv 7 0x23 /\
        decode32 raw = Some (I_Store W8 rs1 rs2 delta) /\
        bv_add (read_xreg h rs1) delta = pa /\
        eff = PrivM /\
        scalar_pmm_disabled s PrivM /\
        pmp_check (csr_pmp cs) eff pa W8 AccStore = true.

Theorem scalar_exact_board_mtimecmp0_store_round i sys h s :
  related sys h s ->
  scalar_exact_board_mtimecmp0_store_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated (_ & _ & Hactive & Hdispatch & raw & fetched & tf & Hfetch & Hpolicy).
  destruct (Hpolicy sys h Hrelated eq_refl) as (rs1 & rs2 & delta & Hop & Hdecode
    & Hva & Hmachine & Hpmm & Hallow).
  destruct Hrelated as (Hreach & Hcoherent & Hboundary).
  assert (Hwait : hart_wait h = false)
    by exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_mtimecmp0_store_actual_sampled_fetch initial_ram disk sectors
    sys h s (input_step_no i) raw rs1 rs2 delta fetched tf
    Hreach Hboundary Hwait Hnone Hop Hdecode Hcoherent Hfetch Hva Hmachine Hpmm Hallow)
    as (txns & tlb & ic & final & trace & _ & _ & Hrun & _ & [[Hsource _ _] _] & Hnext & Hcache).
  eexists _, _, final, trace. split; [exact Hsource|]. split; [exact Hrun|].
  split; [|exact (conj Hcache Hnext)].
  eapply rt_trans; [exact Hreach|].
  now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
Qed.

End Replay.
