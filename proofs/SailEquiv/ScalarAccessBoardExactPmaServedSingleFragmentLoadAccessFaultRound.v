(** * Replay a sampled misaligned singleton LOAD from a served source access fault *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart FloatOps Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement PCBridge ClockBridge
  HartStateEquiv RamChunks XRegBridge IrqEquivTimerProfile PmpEquiv Sv39EquivPmpScan
  MemComposition ScalarAccessPointerMask ScalarAccessPaging ScalarMstatusModePreservation
  ScalarAccessBoardScalarSetup ScalarAccessAlignedRange
  ScalarAccessUpdateMip SailBoardInputs IrqEquivUpdateFull IrqEquivSourceMipBridge
  FenceEquiv ICacheBoundary ScalarAccessTranslatedAlignment ScalarAccessSourceTranslation
  ScalarAccessBoardSourceWalk ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardCachePostlude ScalarAccessDirectTranslationCache
  ScalarAccessBoardControls ScalarAccessBoardSoftwareMip ScalarAccessBoardTranslationProfile
  ScalarAccessBoardBoundary ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardMisaProfile ScalarAccessBoardClockMisaProfile ScalarAccessBoardReservationProfile
  ScalarAccessBoardPostlude ScalarAccessLoadState TryStepSuccess PrivEquiv_MretSretMacro
  LrScEquiv WfiBoundary ScalarPagingProfilePreservation SatpModePreservation Sv39EquivWalkBody
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaTwoFragmentRamLoadMacro
  ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetchCoherence.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveLoad
  ScalarAccessOrdinaryTrapHandler ScalarAccessLoadTrapMacro ScalarAccessSetupPmm
  ScalarAccessAlignedLoadFrameMacro ScalarAccessSampledNoIrq
  ScalarAccessBoardExactPmaLoadTranslationContext
  ScalarAccessVirtualTranslationFault ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize
  ScalarAccessBoardExactPmaMisalignedRamLoadRound ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessLoadRawDecode ScalarAccessDecodedDataOpcode
  ScalarAccessGeometry MacroSchedule
  ScalarAccessBoardExactPmaSingleFragmentRamLoadTranslationFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmaFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowPmpFaultRound
  ScalarAccessServedReadRangeAccessFault ScalarAccessBoardMainMemoryReadFault
  ScalarAccessBoardExactPmaRamRange ScalarAccessMisalignedRam.
From RocqVMProofs.SailEquiv Require SailIrqUpdate SailPostlude.

Import ListNotations.
Open Scope Z_scope.

(** A served physical chunk fault is replayed only when its positive source
    PMA permits MainMemory. Translation and PMA denials do not supply a
    successful PMA response and need no such condition. *)
Definition scalar_single_load_access_fault_main_memory
    cfg cs priv tlb va len data_bus final_tlb : Prop :=
  forall pa attrs walk reads fault,
    data_bus = walk ++ reads ->
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa final_tlb) ->
    pma_check_range cfg pa (Z.of_nat len) AccLoad false false = Some attrs ->
    scalar_read_chunks [] (scalar_physical_checks cs (effective_priv cs priv AccLoad)
      AccLoad pa len attrs) reads (inr fault) ->
    pma_mem_type attrs = MainMemory.

Theorem scalar_exact_board_served_single_fragment_load_access_fault_from_fetch `{FloatOps}
    sys h s step_no w (signed : bool) (imm : bv 12) (rs rd : reg_id)
    tlb ic fetch_bus data_bus fault_va final_tlb fetched t_fetch :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let raw := encode_load w signed imm rs rd in
  let code := exception_code ExcLoadAccessFault in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let htrap := apply_trap (set_icache (set_tlb h final_tlb) ic) false code fault_va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  (w = W8 -> signed = true) ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  Forall scalar_ram_load_store_success fetch_bus ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  translation_active cs eff = true ->
  load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_bus
    (LoadFault ExcLoadAccessFault fault_va final_tlb) ->
  bus_txns_step bus data_bus ram ram ->
  scalar_single_load_access_fault_main_memory cfg cs priv tlb va (width_bytes w) data_bus final_tlb ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code fault_va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw code delegated vec
    htrap sys_final Hwidth Hboundary Hwait Hnone Hfetch_ok Hreplay
    Hpaging Hsatp Hstatus Hlegal Hpmm Hmisaligned Hsingle Hactive Hsource Hbus Hmain_policy
    Hepc Hsd Hmachine Hvec.
  pose proof (proj1 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
    tlb va w data_bus (LoadFault ExcLoadAccessFault fault_va final_tlb) eq_refl Hmisaligned)
    Hsource) as Hread.
  change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w) data_bus
    (LoadFault ExcLoadAccessFault fault_va final_tlb)) in Hread.
  rewrite Hsingle in Hread.
  destruct (scalar_served_read_ranges_access_fault_head (vb_ram_base board) (vb_ram_size board)
    cfg cs priv tlb va (width_bytes w) [] data_bus fault_va final_tlb ram Hread Hbus)
    as [(Htranslate & Hfault & Htlb) |
       [(pa & Htranslate & Hpma & Hfault) |
       [(pa & attrs & walk & reads & fault & Htrace & Htranslate & Hpma & Hchunks & _ &
         Hwalk & Hreads & Hfault) |
        (pa & attrs & mid & walk & reads & loaded & tail & _ & _ & _ & _ & _ & _ & _ & Htail)]]].
  - subst fault_va final_tlb.
    destruct (scalar_exact_board_single_fragment_load_translation_fault_from_fetch
      sys h s step_no w signed imm rs rd tlb ic ExcLoadAccessFault fetch_bus data_bus fetched t_fetch
      Hwidth Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
      Hmisaligned Hsingle Hactive Htranslate Hbus Hepc Hsd Hmachine Hvec)
      as (final & trace & _ & _ & Hrun & Hlabel & Hclock & Hfinal).
    exists final, trace. exact (conj Hrun (conj Hlabel (conj Hclock Hfinal))).
  - subst fault_va.
    assert (Hsingle_active : scalar_virtual_ranges true va w = [(va, width_bytes w)])
      by now rewrite <- Hactive.
    destruct (scalar_exact_board_paged_load_pma_fault_from_fetch
      sys h s step_no w signed imm rs rd tlb ic pa final_tlb (width_bytes_Z w) fetch_bus data_bus fetched t_fetch
      Hwidth Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
      (or_intror (conj eq_refl (conj Hmisaligned Hsingle_active))) Hactive Htranslate Hpma Hbus
      Hepc Hsd Hmachine Hvec)
      as (final & trace & _ & _ & Hrun & Hlabel & Hclock & Hfinal).
    exists final, trace. exact (conj Hrun (conj Hlabel (conj Hclock Hfinal))).
  - subst fault_va.
    assert (Hmain : pma_mem_type attrs = MainMemory).
    { exact (Hmain_policy pa attrs walk reads fault Htrace Htranslate Hpma Hchunks). }
    assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
    destruct (scalar_exact_board_served_main_memory_load_chunk_fault 0x80000000 cs eff pa
      (width_bytes w) attrs reads fault ram Hsize Hpma Hmain Hchunks Hreads)
      as (Hrange & Hdeny).
    assert (Hlen : (1 <= width_bytes w <= 8)%nat) by (destruct w; cbv [width_bytes]; lia).
    pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hcontrols.
    destruct (scalar_exact_board_ram_range_permissions 0x80000000 s pa (width_bytes w) false
      Hsize Hlen Hrange (scalar_exact_board_sv39_pma _ _ Hcontrols)) as (Hpa & _).
    change (pma_check_range cfg pa (Z.of_nat (width_bytes w)) AccLoad false false = Some pma_ram_attrs)
      in Hpa.
    rewrite Hpma in Hpa. injection Hpa as ->.
    assert (Hsingle_active : scalar_virtual_ranges true va w = [(va, width_bytes w)])
      by now rewrite <- Hactive.
    assert (Hnat : Z.to_nat (width_bytes_Z w) = width_bytes w) by apply Nat2Z.id.
    rewrite <- Hnat in Hrange, Hdeny.
    destruct (scalar_exact_board_paged_load_pmp_fault_from_fetch
      sys h s step_no w signed imm rs rd tlb ic pa fault final_tlb (width_bytes_Z w) fetch_bus walk
      fetched t_fetch Hwidth Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm
      (or_intror (conj eq_refl (conj Hmisaligned Hsingle_active))) Hactive Htranslate Hrange Hdeny Hwalk
      Hepc Hsd Hmachine Hvec)
      as (prefix & n & final & trace & _ & _ & _ & _ & Hrun & Hlabel & Hclock & Hfinal).
    exists final, trace. exact (conj Hrun (conj Hlabel (conj Hclock Hfinal))).
  - inversion Htail; discriminate.
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_served_single_fragment_load_access_fault_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  exists raw w signed rd rs delta fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    decode32 raw = Some (I_Load w signed rd rs delta) /\
    forall sys h txns tlb ic,
      related sys h s ->
      mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      bus_txns_step bus txns (sys_ram sys) (sys_ram sys) ->
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccLoad in
      let va := bv_add (read_xreg h rs) delta in
      is_aligned va w = false /\
      scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] /\
      translation_active cs eff = true /\
      exists data_bus fault_va final_tlb,
        load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_bus
          (LoadFault ExcLoadAccessFault fault_va final_tlb) /\
        bus_txns_step bus data_bus (sys_ram sys) (sys_ram sys) /\
        scalar_single_load_access_fault_main_memory cfg cs priv tlb va (width_bytes w)
          data_bus final_tlb.

Theorem scalar_exact_board_served_single_fragment_load_access_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_served_single_fragment_load_access_fault_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated (_ & _ & Hactive & Hdispatch & raw & w & signed & rd & rs & delta &
    fetched & t_fetch & Hfetch & Hdecode & Hpolicy).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_prepare_sampled_base_load initial_ram disk sectors sys h s
    raw fetched t_fetch Hrelated Hactive Hdispatch Hfetch)
    as (txns & tlb & ic & Hwait & Hnone & Hpaging & Hsatp & Hstatus & Hlegal & Hpmm & Hmatch & Htrace).
  destruct (Hpolicy sys h txns tlb ic Hrelated eq_refl (proj1 Hmatch) (proj1 (proj2 Hmatch)))
    as (Hmisaligned & Hsingle & Hpaged & data_bus & fault_va & final_tlb & Hsource & Hbus & Hmain).
  pose proof (scalar_decoded_load_opcode raw w signed rd rs delta Hdecode) as Hopcode.
  destruct (scalar_load_raw_decode raw w signed rd rs delta Hopcode Hdecode)
    as (imm & Hraw & Hdelta & Hwidth_valid).
  subst raw delta.
  set (cs := hart_csr h).
  set (eff := effective_priv cs (hart_priv h) AccLoad).
  set (va := bv_add (read_xreg h rs) (sext64 imm)).
  assert (Hpmm_effective : scalar_pmm_disabled s eff).
  { apply Hpmm. intro Hmachine.
    change (translation_active cs eff = true) in Hpaged.
    rewrite Hmachine in Hpaged. discriminate. }
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (_ & _ & _ & _ & _ & Hepc & Hsd & Hnonguest & Hvec & _).
  destruct (scalar_exact_board_served_single_fragment_load_access_fault_from_fetch
    sys h s (input_step_no i) w signed imm rs rd tlb ic txns data_bus fault_va final_tlb
    fetched t_fetch Hwidth_valid Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
    Hpmm_effective Hmisaligned Hsingle Hpaged Hsource Hbus Hmain Hepc Hsd (fun _ => Hnonguest)
    (Hvec (exception_code ExcLoadAccessFault)))
    as (final & trace & Hrun & _ & [[Hschedule _ _] _] & Hexact).
  set (h' := apply_trap (set_icache (set_tlb h final_tlb) ic) false (exception_code ExcLoadAccessFault) fault_va).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache
      0x80000000 h (sys_ram sys) txns 4 (encode_load w signed imm rs rd)
      (decode32 (encode_load w signed imm rs rd)) tlb ic (sys_ram sys)
      ltac:(lia) Hcoherent (proj1 Hmatch) (proj1 (proj2 Hmatch)))) as Hcache.
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', apply_trap, take_trap. cbn beta zeta.
    destruct (_ && _); exact Hcache.
Qed.

End Replay.
