(** * Replay a served initial access fault of a misaligned STORE *)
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
  ScalarAccessStoreMacro ScalarAccessStoreTrapMacro ScalarAccessExecuteStore StoreBuffer IrqEquivActive
  ScalarAccessBoardExactPmaTranslation
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetchCoherence.

From RocqVMProofs.SailEquiv Require Import ScalarAccessActiveStore
  ScalarAccessOrdinaryTrapHandler ScalarAccessTrapHandler ScalarAccessSetupPmm
  ScalarAccessAlignedLoadFrameMacro ScalarAccessSampledNoIrq
  ScalarAccessBoardExactPmaMisalignedRamStoreEarlyFaultReplay
  ScalarAccessBoardExactPmaMisalignedRamStorePmaFaultReplay
  ScalarAccessBoardExactPmaMisalignedRamStorePmpFaultReplay
  ScalarAccessWriteRangeAccessFaultTrace RunnerSailReducedCoverage ScalarAccessBoardExactPmaRamRange
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaMisalignedRamLoadRound
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessStoreRawDecode
  ScalarAccessDecodedDataOpcode ScalarAccessGeometry MacroSchedule.
From RocqVMProofs.SailEquiv Require SailIrqUpdate SailPostlude.

Import ListNotations.
Open Scope Z_scope.

(** A STORE I/O bus fault necessarily has a failed response in its trace. *)
Lemma scalar_store_io_access_fault_not_successful checks bytes writes fault :
  scalar_write_io_chunks checks bytes writes (Some fault) ->
  Forall scalar_ram_load_store_success writes ->
  False.
Proof.
  intro Hio. remember (Some fault) as result eqn:Hresult in Hio.
  revert Hresult.
  induction Hio; intros Hresult Hserved; try discriminate.
  - inversion Hserved as [|txn tail Htxn Htail]; subst.
    destruct Htxn as [_ [value Hvalue]]. discriminate.
  - inversion Hserved as [|txn tail Htxn Htail]; subst. eauto.
Qed.

(** A physically denied first fragment is supported only in MainMemory.
    The trace descriptor identifies the precise source translation and PMP check. *)
Definition scalar_store_initial_access_fault_main_memory cfg cs priv tlb va len trace final_tlb : Prop :=
  forall pa attrs fault,
    translate_addr_direct cfg cs tlb priv AccStore va trace (TransOk pa final_tlb) ->
    pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
    scalar_first_denied
      (scalar_physical_checks cs (effective_priv cs priv AccStore) AccStore pa len attrs) = Some fault ->
    pma_mem_type attrs = MainMemory.

Theorem scalar_exact_board_served_store_initial_access_fault_from_fetch `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id)
    tlb ic fault_va final_tlb first fetch_bus data_bus fetched t_fetch :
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
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let raw := encode_store w imm rs1 rs2 in
  let width := width_bytes_Z w in
  let second := width - first in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let exc := ExcStoreAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_data := set_icache (set_tlb h final_tlb) ic in
  let htrap := apply_trap h_data false code fault_va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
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
  ((translation_active cs eff = true /\ 0 < first < width /\
      @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second)) \/
   (first = width /\ scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)])) ->
  scalar_store_range_access_fault cfg cs priv [] tlb va (Z.to_nat first) bytes
    data_bus fault_va [] final_tlb ->
  bus_txns_step bus data_bus ram ram ->
  Forall scalar_ram_load_store_success data_bus ->
  scalar_store_initial_access_fault_main_memory cfg cs priv tlb va (Z.to_nat first) data_bus final_tlb ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    Forall scalar_ram_load_store_success data_bus /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code fault_va) (fetch_bus ++ data_bus)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code fault_va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw width second bytes exc code
    delegated vec h_data htrap sys_final Hboundary Hwait Hnone Hfetch_ok Hreplay
    Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign Hplan Hsource Hbus Hdata_ok Hmain_policy Hepc Hsd Hmachine Hvec.
  inversion Hsource as
    [walk Htranslate
    | walk pa data_tlb Htranslate Hpma
    | walk pa data_tlb attrs fault Htranslate Hpma Hdenied
    | walk pa data_tlb attrs fault writes Htranslate Hpma Hio Hallow Hwrite]; subst.
  - assert (Hactive : translation_active cs eff = true) by (inversion Htranslate; assumption).
    assert (Hplan' :
      ((0 < first < width /\ @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second)) \/
       scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)])).
    { destruct Hplan as [(Hactive' & Hfirst & Hsplit) | (_ & Hsingle)]; auto. }
    exact (scalar_exact_board_misaligned_store_initial_translation_fault_from_fetch
      sys h s step_no w imm rs1 rs2 _ ic first ExcStoreAccessFault fetch_bus _ fetched t_fetch
      Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm Hplan'
      Hactive Htranslate Hbus Hepc Hsd Hmachine Hvec).
  - assert (Hlength : Z.of_nat (Z.to_nat first) = first).
    { apply Z2Nat.id. destruct Hplan as [(_ & Hfirst & _)|[-> _]];
        [lia | destruct w; cbv [width width_bytes_Z width_bytes]; lia]. }
    rewrite Hlength in Hpma.
    exact (scalar_exact_board_misaligned_store_initial_pma_fault_from_fetch
      sys h s step_no w imm rs1 rs2 _ ic pa _ first fetch_bus _ fetched t_fetch
      Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign Hplan
      Hpma Htranslate Hbus Hepc Hsd Hmachine Hvec).
  - assert (Hmain : pma_mem_type attrs = MainMemory) by exact (Hmain_policy pa attrs fault Htranslate Hpma Hdenied).
    assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
    assert (Hwidth : 0 < width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
    assert (Hfirst_width : 0 < first <= 8).
    { destruct Hplan as [(_ & Hfirst & _)|[-> _]]; lia. }
    assert (Hlen_int : Z.of_nat (Z.to_nat first) = first) by (apply Z2Nat.id; lia).
    assert (Hlen : (1 <= Z.to_nat first <= 8)%nat).
    { split; apply Nat2Z.inj_le; rewrite Hlen_int; lia. }
    destruct (runner_sail_main_memory_pma_bounds 0x80000000 0 pa (Z.of_nat (Z.to_nat first))
      AccStore false false attrs Hpma Hmain) as [Hlo Hhi].
    assert (Hrange : sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (Z.to_nat first) = true).
    { unfold sail_physical_byte_range. apply bool_decide_true. now split. }
    pose proof (scalar_exact_boundary_controls _ _ _ _ Hboundary) as Hcontrols.
    destruct (scalar_exact_board_ram_range_permissions 0x80000000 s pa (Z.to_nat first) true
      Hsize Hlen Hrange (scalar_exact_board_sv39_pma _ _ Hcontrols)) as (Hram & _).
    change (pma_check_range cfg pa (Z.of_nat (Z.to_nat first)) AccStore false false = Some pma_ram_attrs)
      in Hram.
    rewrite Hpma in Hram. injection Hram as ->.
    exact (scalar_exact_board_misaligned_store_initial_pmp_fault_from_fetch
      sys h s step_no w imm rs1 rs2 _ ic pa fault _ first fetch_bus _ fetched t_fetch
      Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign Hplan
      Hrange Hdenied Htranslate Hbus Hepc Hsd Hmachine Hvec).
  - exfalso. eapply scalar_store_io_access_fault_not_successful; [exact Hwrite|].
    repeat rewrite Forall_app in Hdata_ok. tauto.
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

Definition scalar_exact_board_served_store_initial_access_fault_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  exists raw w rs1 rs2 delta fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    decode32 raw = Some (I_Store w rs1 rs2 delta) /\
    forall sys h txns tlb ic,
      related sys h s ->
      mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      bus_txns_step bus txns (sys_ram sys) (sys_ram sys) ->
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccStore in
      let va := bv_add (read_xreg h rs1) delta in
      let width := width_bytes_Z w in
      let room := 4096 - bv_unsigned va mod 4096 in
      (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
      is_aligned va w = false /\
      exists first data_bus fault_va final_tlb,
        ((translation_active cs eff = true /\ first = room /\ room < width) \/
         (first = width /\ scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)])) /\
        scalar_store_range_access_fault cfg cs priv [] tlb va (Z.to_nat first)
          (word_to_le_bytes w (read_xreg h rs2)) data_bus fault_va [] final_tlb /\
        bus_txns_step bus data_bus (sys_ram sys) (sys_ram sys) /\
        Forall scalar_ram_load_store_success data_bus /\
        scalar_store_initial_access_fault_main_memory cfg cs priv tlb va
          (Z.to_nat first) data_bus final_tlb.

Theorem scalar_exact_board_served_store_initial_access_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_served_store_initial_access_fault_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated (_ & _ & Hactive & Hdispatch & raw & w & rs1 & rs2 & delta &
    fetched & t_fetch & Hfetch & Hdecode & Hpolicy).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_prepare_sampled_base_load initial_ram disk sectors sys h s
    raw fetched t_fetch Hrelated Hactive Hdispatch Hfetch)
    as (txns & tlb & ic & Hwait & Hnone & Hpaging & Hsatp & Hstatus & Hlegal & Hpmm & Hmatch & Htrace).
  destruct (Hpolicy sys h txns tlb ic Hrelated eq_refl (proj1 Hmatch) (proj1 (proj2 Hmatch)))
    as (Hpmm_machine & Hmisalign & first & data_bus & fault_va & final_tlb & Hplan & Hsource & Hbus & Hdata_ok & Hmain).
  pose proof (scalar_decoded_store_opcode raw w rs1 rs2 delta Hdecode) as Hopcode.
  destruct (scalar_store_raw_decode raw w rs1 rs2 delta Hopcode Hdecode)
    as (imm & Hraw & Hdelta).
  subst raw delta.
  set (cs := hart_csr h).
  set (eff := effective_priv cs (hart_priv h) AccStore).
  set (va := bv_add (read_xreg h rs1) (sext64 imm)).
  set (width := width_bytes_Z w).
  set (room := 4096 - bv_unsigned va mod 4096).
  assert (Hbytes_width : 1 <= width <= 8).
  { destruct w; cbv [width width_bytes_Z width_bytes]; lia. }
  assert (Hgeometry :
    ((translation_active cs eff = true /\ 0 < first < width /\
        @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first)) \/
     (first = width /\ scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]))).
  { destruct Hplan as [(Hactive_data & Heq_first & Hcross) | Hsingle]; [left|now right].
    change (first = room) in Heq_first. subst first.
    change (room < width) in Hcross.
    assert (Hroom : 0 < room).
    { unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
    split; [exact Hactive_data|]. split; [lia|].
    pose proof (sail_scalar_page_split va width Hbytes_width) as Hsplit.
    unfold scalar_first_page_bytes in Hsplit. fold room in Hsplit.
    now rewrite Z.min_r in Hsplit by lia. }
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (_ & _ & _ & _ & _ & Hepc & Hsd & Hnonguest & Hvec & _).
  destruct (scalar_exact_board_served_store_initial_access_fault_from_fetch sys h s (input_step_no i)
    w imm rs1 rs2 tlb ic fault_va final_tlb first txns data_bus
    fetched t_fetch Hboundary Hwait Hnone Htrace Hmatch Hpaging Hsatp Hstatus Hlegal
    (Hpmm eff Hpmm_machine) Hmisalign Hgeometry Hsource Hbus Hdata_ok Hmain
    Hepc Hsd (fun _ => Hnonguest) (Hvec (exception_code ExcStoreAccessFault)))
    as (final & trace & _ & _ & Hrun & _ & [[Hschedule _ _] _] & Hexact).
  set (h' := apply_trap (set_icache (set_tlb h final_tlb) ic) false (exception_code ExcStoreAccessFault) fault_va).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  exists sys', h', final, trace. split; [exact Hschedule|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache
      0x80000000 h (sys_ram sys) txns 4 (encode_store w imm rs1 rs2)
      (decode32 (encode_store w imm rs1 rs2)) tlb ic (sys_ram sys)
      ltac:(lia) Hcoherent (proj1 Hmatch) (proj1 (proj2 Hmatch)))) as Hcache.
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', apply_trap, take_trap. cbn beta zeta.
    destruct (_ && _); exact Hcache.
Qed.

End Replay.
