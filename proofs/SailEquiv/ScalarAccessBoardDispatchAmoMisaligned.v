(** * Reachable raw dispatch for misaligned AMO.W and AMO.D *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun IrqEquivTimerProfile
  LrScEquiv WfiBoundary ActualResetRHart BoardEnvcfgPmmPreservation
  BoardCurrentPcAlignment BoardTrapVectorModes BoardMstatusGvaPreservation
  BoardMstatusSdPreservation ScalarMstatusModePreservation
  ScalarAccessBoardInitialBare ScalarAccessBoardBoundary ScalarAccessBoardReachableProfile
  ScalarAccessBoardReservationProfile ScalarAccessBoardMisaProfile ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardBoundaryComposition
  ScalarAccessSourceBoardMacro ScalarAccessBoardFetchReplay ScalarAccessPointerMask
  ClockBridge PCBridge
  HartStateEquiv MachineRegisterEquiv FenceEquiv PmpEquiv SailPhysicalBus SailScalarPhysicalBus ScalarAccessDirectTranslationCache
  ScalarAccessBoardTranslationProfile ScalarAccessBoardControls ScalarPagingProfilePreservation
  ScalarAccessOrdinaryTrapHandler ScalarAccessAmoMisaligned ScalarAccessBoardAmoMisaligned
  ScalarAccessBoardPagedAmoExecute AmoEquivRam ScalarAccessAmoEncoding ScalarAccessAmoSailDecode
  ScalarAccessBoardPagedAmoMisalignedEncoded.

Import ListNotations.
Open Scope Z_scope.

Inductive scalar_base_misaligned_amo_encoding h s raw : Prop :=
| ScalarBaseMisalignedAmo aw op aq rl rd rs1 rs2 :
    raw = scalar_amo_word aw op aq rl rs1 rs2 rd ->
    decode32 raw = Some (I_AMO aw op aq rl rd rs1 rs2) ->
    is_aligned (read_xreg h rs1) (atomic_width_to_access aw) = false ->
    (effective_priv (hart_csr h) (hart_priv h) AccAMO = PrivM ->
      scalar_pmm_disabled s PrivM) ->
    scalar_base_misaligned_amo_encoding h s raw.

Theorem scalar_sail_board_dispatch_reachable_misaligned_amo `{FloatOps}
    initial_ram disk sectors sys h s step_no txns raw tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  scalar_base_misaligned_amo_encoding h s raw ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic)
    (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\
    R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board Hreach [[[Hboundary Hzero] Hmisa] Hreservation] Hwait Hnone Hencoding Hreplay.
  pose proof (scalar_boundary_hart0 _ _ _ Hboundary) as Hlookup.
  unfold scalar_board_reset_sys in Hreach.
  destruct (reachable_scalar_board_hart_profile 0x80000000 ActualResetRHart.reset_pc
    [] initial_ram disk sectors sys h Hreach Hlookup) as (_ & Hpaging & Hsatp & Hstatus & _).
  pose proof (reachable_board_hart_envcfg_pmm_clear board ActualResetRHart.reset_pc []
    initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Henvcfg.
  destruct (sail_envcfg_pmm_disabled_from_hart h s
    (scalar_boundary_hart_related _ _ _ Hboundary) Henvcfg) as [Hpmm_s Hpmm_u].
  assert (Hpmm : forall eff, (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
      scalar_pmm_disabled s eff).
  { intros [] Hmachine; [exact Hpmm_u | exact Hpmm_s | exact (Hmachine eq_refl)]. }
  pose proof (reachable_board_current_pc_legal board ActualResetRHart.reset_pc []
    initial_ram disk sectors sys 0%nat h eq_refl Hreach Hlookup) as Hepc.
  pose proof (reachable_system_mstatus_sd_synced board ActualResetRHart.reset_pc []
    initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hsd.
  pose proof (reachable_board_hart_gva_clear board ActualResetRHart.reset_pc []
    initial_ram disk sectors sys Hreach 0%nat h Hlookup) as Hgva.
  destruct (reachable_system_trap_vector_modes_supported board ActualResetRHart.reset_pc []
    initial_ram disk sectors sys Hreach 0%nat h Hlookup) as [HMvec HSvec].
  assert (Hmachine : forall (delegated : bool), delegated = false ->
      bv_bit (csr_mstatus (hart_csr h)) 39 = false /\
      bv_bit (csr_mstatus (hart_csr h)) 38 = false).
  { intros. exact (conj (proj1 Hstatus) Hgva). }
  assert (Hvec : forall (delegated : bool),
      let vec := if delegated then csr_stvec (hart_csr h) else csr_mtvec (hart_csr h) in
      bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1).
  { intros []; [now apply stvec_mode_supported_values | now apply mtvec_mode_supported_values]. }
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true).
  { rewrite (scalar_board_misa_matches_platform sys h s Hboundary Hmisa). reflexivity. }
  destruct Hencoding as [aw op aq rl rd rs1 rs2 Hraw Hdecode Halign Hpmm_machine].
  set (cs := hart_csr h).
  set (priv := hart_priv h).
  set (eff := effective_priv cs priv AccAMO).
  assert (Hpmm_initial : scalar_pmm_disabled s eff).
  { exact (Hpmm eff Hpmm_machine). }
  set (fva := read_xreg h rs1).
  set (raw_source := I_AMO aw op aq rl rd rs1 rs2).
  set (sail_insn := ST.AMO (sail_amoop_of_vm op, aq, rl, ST.Regidx rs2, ST.Regidx rs1,
    width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd)).
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (htrap := apply_trap h_read false (exception_code ExcStoreAccessFault) fva).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  assert (Hfetch_base := scalar_board_fetch_replay_base_run sys h txns raw tlb ic Hreplay).
  destruct Hreplay as [Htrace _].
  assert (Hfetch : forall sampled, R_hart h sampled ->
      R_scalar_direct_translation_cache (hart_tlb h) sampled ->
      scalar_board_sv39_controls sampled ->
      ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
      fetch_instr_direct (board_to_platform_cfg board 0) h txns
        (FetchOk 4 raw (Some raw_source) tlb ic) /\
      bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) txns
        (sys_ram sys) (sys_ram sys) /\
      exists fetched t_fetch t_decode,
        sail_run (sail_scalar_physical_effects board) (Sail.fetch tt)
          (sampled, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
          (ST.F_Base raw) (fetched, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) t_fetch /\
        sail_run (with_registers reject_effects) (Sail.ext_decode raw)
          fetched sail_insn fetched t_decode /\
        R_scalar_direct_translation_cache tlb fetched /\
        (forall r, r <> sail_tlb_reg -> ST.register_lookup r fetched = ST.register_lookup r sampled)).
  { intros sampled Hhart Hcache Hcontrols _.
    destruct (Hfetch_base sampled Hhart Hcache Hcontrols)
      as (Hsource & Hbus & fetched & t_fetch & Hrun & Htlb & Hframe).
    rewrite Hdecode in Hsource.
    split; [exact Hsource|]. split; [exact Hbus|].
    exists fetched, t_fetch, []. split; [exact Hrun|]. split.
    - unfold sail_insn. rewrite Hraw, sail_decode_amo_symbolic. destruct aw; constructor.
    - split; [exact Htlb|exact Hframe]. }
  assert (Hexec : forall body, R_hart h_read body ->
      scalar_board_controls_preserved s body ->
      @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body)) ('b"1") = true ->
      exists execute_trace,
        sail_run (sail_scalar_physical_effects board) (Sail.execute sail_insn)
          (body, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
          (ST.Trap (ST.register_lookup sail_priv_reg body,
            scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fva, sail_pc body))
          (body, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) execute_trace).
  { intros body Hbody Hcontrols HS_body.
    assert (Hpmm_body : scalar_pmm_disabled body eff).
    { exact (scalar_board_controls_frame_pmm s body eff Hcontrols Hpmm_initial). }
    pose proof (scalar_paging_registers_from_hart h_read body eff Hbody Hpaging Hsatp) as Hprofile.
    destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
    set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
    destruct (sail_board_amo_setup_from_profile board h_read body
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) (sail_amoop_of_vm op) aq rl rs1 aw
      (rh_xregs _ _ Hbody) (R_mc_mstatus _ _ (rh_machine_csrs _ _ Hbody))
      (rh_privilege _ _ Hbody) Hmpv Hmpp HS_body Hpmm_body Hprofile)
      as (tinfo & taddr & tpriv & Hinfo & Haddr & Hpriv_read).
    assert (Hnoguest : Sail.access_is_gva ai = false).
    { unfold ai, Sail.access_is_gva. cbn beta iota zeta. destruct eff; reflexivity. }
    destruct (scalar_sail_board_execute_amo_misaligned board body
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) op aq rl rs1 rs2 rd aw ai fva
      tinfo taddr Halign Hnoguest Hinfo Haddr) as (tp & tfault & Hexecute).
    eexists. exact Hexecute. }
  pose proof (scalar_source_amo_misaligned_direct (board_to_platform_cfg board 0)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) h txns 4 raw tlb ic
    aw op aq rl rd rs1 rs2 Hwait Hnone) as Hsource.
  destruct (scalar_sail_board_address_trap_macro_from_fetch 0x80000000 sys h s step_no
    raw txns tlb ic raw_source sail_insn fva ExcStoreAccessFault (ST.E_SAMO_Access_Fault tt)
    Hboundary HS Hwait Hnone Hfetch Htrace ScalarAccessStore Hexec
    (fun Hfetch_source => Hsource Hfetch_source Halign)
    Hepc Hsd (Hmachine _) (Hvec _) (proj1 (scalar_board_clock_filter_bits_clear s _ Hzero)))
    as (final & trace & Hstep & Hsail & Hobs & Hexecution & Hfinal & Hcontrols_final & Hreserve_eq).
  assert (Hclocked : scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final).
  { now apply scalar_board_clocked_macro_from_controls. }
  assert (Htrap_reservation : hart_reservation htrap = hart_reservation h).
  { unfold htrap, h_read, apply_trap. destruct (take_trap _ _ _ _ _ _) as [[? ?] ?]. reflexivity. }
  assert (Hreservation_final : R_sail_reservation (hart_reservation htrap) final).
  { unfold R_sail_reservation in Hreservation |- *. rewrite Hreserve_eq, Htrap_reservation.
    exact Hreservation. }
  assert (Hactive_trap : hart_wait htrap = false).
  { unfold htrap, apply_trap. destruct (take_trap _ _ _ _ _ _) as [[? ?] ?]. reflexivity. }
  exists sys_final, htrap, final. split; [exact Hclocked|]. split.
  - apply R_wfi_boundary_active. exact Hactive_trap.
  - exact Hreservation_final.
Qed.
