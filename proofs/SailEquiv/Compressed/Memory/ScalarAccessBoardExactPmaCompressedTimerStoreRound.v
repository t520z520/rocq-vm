(** * Exact-PMA clocked round for a routed aligned Bare CLINT register store *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPostlude
  ClockBridge PCBridge HartStateEquiv MachineRegisterEquiv JumpAlignment ScalarAccessActiveRvc
  SailScalarPhysicalBus SailPhysicalBus ScalarAccessBoardExactPmaFetchTotal
  SeqMacroOutcome ScalarAccessSourceBoardMacro ScalarMstatusModePreservation
  ScalarAccessPaging ScalarAccessPointerMask Sv39EquivPmpScan BoardMmioTrace
  ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessBoardControls ScalarAccessBoardExactPmaBoundary ScalarAccessBoardClockSchedule
  ScalarAccessBoardClockMisaProfile ScalarAccessUpdateMip ClintEquiv_Profile
  ICacheBoundary SailIrqUpdate IrqEquivUpdateFull BoundaryOutcomeAgreement EcallEbreakEquiv
  ScalarAccessBoardExactPmaRoutedDeviceStoreWidthRound ScalarAccessBoardExactPmaBareDeviceStore
  ScalarAccessBoardExactPmaBareDeviceStoreWidth ScalarAccessExecuteStore
  ScalarAccessRvcOrdinaryStoreDecode ScalarAccessBoardExactPmaTimerLoad
  ScalarAccessBoardExactPmaTimerStore ScalarAccessBoardExactPmaMtimeStore
  ScalarAccessBoardMtimeRoute ScalarAccessBoardMtimecmpRoute ScalarAccessBoardMtimecmpWrite.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_compressed_clint_store_from_matched_fetch `{FloatOps}
    sys h s step_no (half : word16) tlb ic fetch_bus fetched tf (pa : paddr)
    (write_device_register : word64 -> ST.regstate -> ST.regstate)
    (write_clint : word64 -> ClintState -> ClintState) :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let encoding := rvc_ordinary_store_encoding half in
  let w := rvc_store_width encoding in
  let rs1 := rvc_store_base encoding in
  let rs2 := rvc_store_data_register encoding in
  let imm := rvc_store_offset encoding in
  let raw := zext32 half in
  let h_read := set_icache (set_tlb h tlb) ic in
  let value := read_xreg h rs2 in
  let sys_written := scalar_source_clint_update sys (write_clint value (sys_clint sys)) in
  let h_body := set_sbuf h_read [] in
  let h_final := retire_to h_body (bv_add_Z (hart_pc h) 2) in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys_written ram) in
  let txn := scalar_source_device_store_txn pa w value in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  rvc_ordinary_store_bits half ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) ram fetch_bus
    (FetchOk 2 raw (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched tf ->
  icache_byte_matches_ram ram (hart_icache h) ->
  bv_add (read_xreg h rs1) (sext64 imm) = pa ->
  eff = PrivM ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_pmm_disabled s eff ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa w AccStore = true ->
  is_aligned pa w = true ->
  split_access_chunks pa w = [(pa, w)] ->
  pma_check_range cfg pa (width_bytes_Z w) AccStore false false = Some pma_mmio_attrs ->
  Sail.is_aligned_paddr (ST.Physaddr pa) (width_bytes_Z w) = true ->
  (forall state, ST.register_lookup (ST.R_bitvector_64 ST.mhartid) state = Z_to_bv 64 0 ->
    exists tr, sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) (width_bytes_Z w))
      (state, mem) true (state, mem) tr) ->
  (forall state, ST.register_lookup (ST.R_bitvector_64 ST.mhartid) state = Z_to_bv 64 0 ->
    R_clint_hart_zero (sys_clint sys) state ->
    exists tr,
      sail_run handle (Sail.mmio_write (ST.Physaddr pa) (width_bytes_Z w)
        (scalar_store_payload w value)) (state, mem) (Values.Ok true)
        (write_device_register value state, mem) tr /\
      bus_route_step board (MasterHart 0) (fst txn) sys (snd txn) sys_written /\
      R_clint_hart_zero (sys_clint sys_written) (write_device_register value state) /\
      board_mmio_trace board [txn] = [txn]) ->
  (forall state r, r <> r_mtime -> r <> r_mtimecmp -> r <> r_msip ->
      ST.register_lookup r (write_device_register value state) = ST.register_lookup r state) ->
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
  intros irqs mtime ram mem s_irq sampled cs eff encoding w rs1 rs2 imm raw h_read value sys_written h_body
    h_final sys_final txn Hboundary Hwait Hnone Hform Hmatch Hcoherent Hva Hmachine Hstatus Hprofile
    Hsatp Hpmm0 Hlegal Hallow Halign Hsplit Hpma Haligned Hwithin Hwrite_device
    Hregister_frame.

  pose proof Hmatch as (_ & _ & _ & Hfetch & Hfetched & _).
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa_reg.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (HC : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg fetched) =
      Z_to_bv 1 1).
    change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa) in Hmisa_reg.
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hfetched)).
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hhart)) in Hmisa_reg.
    change (Sail._get_Misa_C (csr_misa (hart_csr h)) = Z_to_bv 1 1).
    rewrite Hmisa_reg. apply bv_eq. reflexivity. }
  destruct (rvc_ordinary_store_decode_execute_agrees reject_effects fetched half Hform HC)
    as (Hdecode & Hdecode_run & Hredirect).
  eapply (scalar_exact_board_clint_store_from_fetch_dispatch sys h s step_no imm rs1 rs2
    2 raw (decode16 half) (ST.F_RVC half) tlb ic fetch_bus fetched tf pa w
    write_device_register write_clint Hboundary Hwait Hnone Hmatch Hdecode Hcoherent
    Hva Hmachine Hstatus Hprofile Hsatp Hpmm0 Hlegal Hallow Halign Hsplit Hpma Haligned
    Hwithin Hwrite_device Hregister_frame).
  intros body_out td tre texec Hdispatch Hreenter Hlanding Hexec.
  destruct (sail_scalar_run_hart_active_rvc_redirect board mem sampled fetched step_no half
    (rvc_store_instruction encoding) (ST.STORE (imm, ST.Regidx rs2, ST.Regidx rs1, width_bytes_Z w))
    (ST.Retire_Success tt) body_out false td tre tf texec
    HC Hdecode_run Hredirect Hdispatch Hreenter Hfetch Hlanding Hexec)
    as (tbody & Hactive).
  eexists _, tbody. exact Hactive.
Qed.

Definition scalar_source_write_clint_timer timer sys value :=
  match timer with
  | ScalarClintMtime => scalar_source_write_mtime sys value
  | ScalarClintMtimecmp0 => scalar_source_write_mtimecmp0 sys value
  end.

Definition scalar_source_clint_timer_store_txn timer value :=
  match timer with
  | ScalarClintMtime => scalar_source_mtime_store_txn value
  | ScalarClintMtimecmp0 => scalar_source_mtimecmp0_store_txn value
  end.

Theorem scalar_exact_board_compressed_w8_timer_store_from_matched_fetch `{FloatOps}
    timer sys h s step_no half tlb ic fetch_bus fetched tf :
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccStore in
  let encoding := rvc_ordinary_store_encoding half in
  let pa := scalar_board_clint_timer_address timer in
  let rs1 := rvc_store_base encoding in
  let rs2 := rvc_store_data_register encoding in
  let imm := rvc_store_offset encoding in
  let value := read_xreg h rs2 in
  let sys_written := scalar_source_write_clint_timer timer sys value in
  let h_final := retire_to (set_sbuf (set_icache (set_tlb h tlb) ic) [])
    (bv_add_Z (hart_pc h) 2) in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys_written ram) in
  let txn := scalar_source_clint_timer_store_txn timer value in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs (hart_priv h) irqs mtime = None ->
  rvc_ordinary_store_bits half ->
  rvc_store_width encoding = W8 ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) ram fetch_bus
    (FetchOk 2 (zext32 half) (decode16 half) tlb ic) (ST.F_RVC half) tlb fetched tf ->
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
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache h_final) /\
    scalar_board_controls_preserved s final.
Proof.
  intros irqs mtime ram mem sampled cs eff encoding pa rs1 rs2 imm value sys_written
    h_final sys_final txn Hboundary Hwait Hnone Hform Hwidth Hmatch Hcoherent
    Hva Hmachine Hstatus Hprofile Hsatp Hpmm Hlegal Hallow.
  set (write_register := fun data state =>
    match timer with
    | ScalarClintMtime => ST.register_set r_mtime data state
    | ScalarClintMtimecmp0 => ST.register_set r_mtimecmp data state
    end).
  set (write_clint := fun data st =>
    match timer with
    | ScalarClintMtime => mkClintState (clint_msip_map st) (clint_mtimecmp_map st) data
    | ScalarClintMtimecmp0 =>
        mkClintState (clint_msip_map st) (<[0%nat := data]> (clint_mtimecmp_map st)) (clint_mtime st)
    end).
  pose proof (scalar_exact_board_compressed_clint_store_from_matched_fetch
    sys h s step_no half tlb ic fetch_bus fetched tf pa write_register write_clint
    Hboundary Hwait Hnone Hform Hmatch Hcoherent Hva Hmachine Hstatus Hprofile Hsatp Hpmm Hlegal)
    as Hround.
  cbv beta zeta in Hround.
  change (rvc_store_width (rvc_ordinary_store_encoding half) = W8) in Hwidth.
  rewrite Hwidth, !scalar_source_device_w8_store_txn_agrees in Hround.
  assert (Haligned : is_aligned pa W8 = true) by (destruct timer; reflexivity).
  assert (Hsplit : split_access_chunks pa W8 = [(pa, W8)]) by (destruct timer; reflexivity).
  assert (Hpma : pma_check_range cfg pa 8 AccStore false false = Some pma_mmio_attrs)
    by (destruct timer; reflexivity).
  assert (Hsail_aligned : Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true)
    by (destruct timer; reflexivity).
  specialize (Hround Hallow Haligned Hsplit Hpma Hsail_aligned).
  assert (Hwithin : forall state,
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) state = Z_to_bv 64 0 ->
    exists tr, sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 8)
      (state, mem) true (state, mem) tr).
  { intros state Hhartid. destruct timer.
    - exact (scalar_sail_board_mtime_within_mmio_writable board state mem Hhartid).
    - exact (scalar_sail_board_mtimecmp0_within_mmio_writable board state mem Hhartid). }
  assert (Hframe : forall state r, r <> r_mtime -> r <> r_mtimecmp -> r <> r_msip ->
      ST.register_lookup r (write_register value state) = ST.register_lookup r state).
  { intros state r Htime Hcmp Hip. destruct timer;
      now apply register_lookup_set_other, register_beq_false_of_neq. }
  destruct (Hround Hwithin ltac:(
    intros state Hhartid Hclint; rewrite scalar_device_store_payload_w8;
    destruct timer;
      [exact (scalar_sail_board_mtime_w8_write_round 0x80000000 sys state value Hhartid Hclint)
      |exact (scalar_sail_board_mtimecmp0_w8_write_round 0x80000000 sys state value Hhartid Hclint)])
    Hframe) as (final & trace & Hprojection & Hsource & Hrun & _ &
      Hclock & Hnext & Hicache & Hcontrols).
  exists final, trace. destruct timer;
    exact (conj Hprojection (conj Hsource (conj Hrun
      (conj Hclock (conj Hnext (conj Hicache Hcontrols)))))).
Qed.
