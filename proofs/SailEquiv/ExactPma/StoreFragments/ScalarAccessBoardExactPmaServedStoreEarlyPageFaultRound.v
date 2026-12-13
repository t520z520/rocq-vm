(** * Replay a sampled misaligned STORE from a served first-page fault *)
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
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowFault
  ScalarAccessBoardExactPmaTrapExcinstOffsetFinalize
  ScalarAccessBoardExactPmaMisalignedRamLoadRound ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessLoadRawDecode ScalarAccessDecodedDataOpcode
  ScalarAccessGeometry MacroSchedule ScalarAccessStoreRawDecode
  ScalarAccessBoardExactPmaMisalignedRamStoreEarlyFaultRound
  ScalarAccessBoardExactPmaServedTwoFragmentLoad ScalarAccessWriteRangePageFaultTrace
  ScalarAccessMisalignedRam WfiEquiv.
From RocqVMProofs.SailEquiv Require SailIrqUpdate SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_served_misaligned_store_initial_page_fault_admissible i s mem : Prop :=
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
      translation_active cs eff = true /\
      is_aligned va w = false /\
      (room < width \/ scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]) /\
      exists data_bus,
        store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
          (word_to_le_bytes w (read_xreg h rs2)) data_bus (StoreFault ExcStorePageFault va [] tlb) /\
        bus_txns_step bus data_bus (sys_ram sys) (sys_ram sys).

Lemma scalar_exact_board_served_misaligned_store_initial_page_fault_has_route i s mem :
  scalar_exact_board_served_misaligned_store_initial_page_fault_admissible i s mem ->
  scalar_exact_board_misaligned_store_initial_translation_fault_admissible initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hactive & Hdispatch & raw & w & rs1 & rs2 & delta &
    fetched & trace & Hfetch & Hdecode & Hserved).
  refine (conj Hexit (conj Htick (conj Hactive (conj Hdispatch _)))).
  exists raw, w, rs1, rs2, delta, fetched, trace.
  split; [exact Hfetch|]. split; [exact Hdecode|].
  intros sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus cs priv eff va width room.
  destruct (Hserved sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus)
    as (Hpaged & Hodd & Hplan & data_bus & Hstore & Hdata).
  refine (conj Hpaged (conj Hodd (conj Hplan _))).
  set (bytes := word_to_le_bytes w (read_xreg h rs2)).
  pose proof (proj1 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv [] tlb va w
    bytes data_bus (StoreFault ExcStorePageFault va [] tlb) eq_refl Hodd) Hstore) as Hwrite.
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w) bytes data_bus
    (StoreFault ExcStorePageFault va [] tlb)) in Hwrite.
  exists ExcStorePageFault, data_bus. split; [|exact Hdata].
  destruct Hplan as [Hcross|Hsingle].
  - change (room < width) in Hcross.
    destruct (scalar_paged_cross_page_load_plan (translation_active cs eff) va w Hpaged Hcross)
      as (_ & Hsplit & _ & _).
    rewrite Hsplit in Hwrite.
    destruct (scalar_two_write_ranges_page_fault_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hwrite)
      as [(walk & <- & Hwalk & _) | (pa & attrs & mid_tlb & walk & writes & sbuf & high &
           _ & _ & _ & _ & _ & _ & Hwrong & _)]; [exact Hwalk|].
    exfalso.
    apply (bv_add_Z_neq_self va room).
    + unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia.
    + unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)).
      change (4096 - bv_unsigned va mod 4096 < 18446744073709551616). lia.
    + rewrite <- sail_scalar_address_offset. now symmetry.
  - change (scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]) in Hsingle.
    rewrite Hsingle in Hwrite.
    exact (proj1 (scalar_single_write_range_page_fault _ _ _ _ _ _ _ _ _ _ _ _ Hwrite)).
Qed.

Theorem scalar_exact_board_served_misaligned_store_initial_page_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_served_misaligned_store_initial_page_fault_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated Hserved.
  apply (scalar_exact_board_misaligned_store_initial_translation_fault_round initial_ram disk sectors
    i sys h s Hrelated).
  now apply scalar_exact_board_served_misaligned_store_initial_page_fault_has_route.
Qed.

End Replay.
