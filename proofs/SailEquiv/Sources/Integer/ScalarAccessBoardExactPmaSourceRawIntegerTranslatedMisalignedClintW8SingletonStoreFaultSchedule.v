(** * Raw integer source replay for a translated singleton W8 CLINT store fault *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs ClintEquiv_Profile ClockBridge PCBridge
  ScalarAccessSourceBoardMacro
  HartStateEquiv SigEquiv ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaSourceLabelledMatcherReplay ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaReachableDataProfile ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchCoherence
  ICacheBoundary
  ScalarAccessUpdateMip IrqEquivUpdateFull ScalarAccessPointerMask
  ScalarAccessRawFpMemoryEncoding ScalarAccessFpStoreExecution
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessSetupPmm ScalarAccessPaging ScalarAccessVirtualEntry ScalarAccessExecuteStore
  ScalarAccessFpStoreExecution ScalarAccessBoardExactPmaFp64VirtualWriteFaultExecute
  ScalarAccessOrdinaryTrapHandler SailEarlyReturn MacroSchedule ScalarAccessBoardCachePostlude
  BoundaryOutcomeAgreement ScalarAccessBoardMisaProfile SeqMacroOutcome FenceEquiv SailIrqUpdate ScalarPagingProfilePreservation PmpEquiv.
From RocqVMProofs.SailEquiv Require ScalarAccessBoardExactPmaRawIntegerRoutedWrittenDevicesFault.
From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import MemComposition ScalarAccessExecuteStore XRegBridge ScalarAccessPmaRangeComposition.

From Stdlib Require Import Lia.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardExactPmaClintTranslatedMisalignedSingletonStoreBody
  ScalarAccessFaultAddress SatpModePreservation Sv39EquivPmpScan ScalarAccessBoardExactPma.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_integer_translated_misaligned_clint_w8_singleton_store_fault_case sys h : Prop :=
    hart_wait h = false /\
    select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None /\
    exists raw fetch_txns tlb ic pa walk tlb_data,
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
      let rs := bv_extract 15 5 raw in
      let src := bv_extract 20 5 raw in
      let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
      raw = encode_store W8 imm rs src /\
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccStore in
      is_aligned va W8 = false /\
      translation_active cs eff = true /\
      scalar_virtual_ranges true va W8 = [(va, 8%nat)] /\
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) /\
      bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
      scalar_clint_window pa 8.

Definition scalar_exact_board_source_raw_integer_translated_misaligned_clint_w8_singleton_store_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_translated_misaligned_clint_w8_singleton_store_fault_case sys h.

Theorem scalar_exact_board_source_raw_integer_translated_misaligned_clint_w8_singleton_store_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_translated_misaligned_clint_w8_singleton_store_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick
    (Hwait & Hnone & raw & txns & tlb & ic & pa & walk & tlb_data
      & Hfetch & Hbus & Hencoding & Halign & Hactive & Hplan & Hwalk & Hwalk_bus & Hwindow) Hrun.
  destruct Hmachine as [(Hreach & Hcoherent & Hboundary) HpmmM].
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  set (rs := bv_extract 15 5 raw).
  set (src := bv_extract 20 5 raw).
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)).
  set (postfetch := set_icache (set_tlb h tlb) ic).
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (value := read_xreg h src).
  set (eff := effective_priv (hart_csr h) (hart_priv h) AccStore).
  destruct (scalar_exact_board_clint_translated_misaligned_singleton_store_body
    va pa value postfetch tlb_data walk sys Hwindow Halign Hactive Hplan Hwalk Hwalk_bus
    Hsingle Hpaging Hsatp Hpmp) as (fault & written & Hwritten & Haddressed).
  assert (Hsig_written : sys_sig written = sys_sig sys).
  { rewrite Hwritten at 1. reflexivity. }
  assert (Hwritten' : written = BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (sys_clint written) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig written)).
  { rewrite Hsig_written. exact Hwritten. }
  pose proof (Hpmm eff (fun _ => HpmmM)) as Heffective_pmm.
  set (data_shape := fun (_ : list BusTxn) => True).
  assert (Hcallback : forall entry,
    let postfetch := set_icache (set_tlb h tlb) ic in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    scalar_pmm_disabled entry eff ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry))
      (MachineWord.N_to_word 1 1) = true ->
    R_clint_hart_zero (sys_clint sys) entry ->
    R_sail_sig (sys_sig sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tlb2 exception data_txns t_read,
      data_shape data_txns /\
      scalar_address_exception ExcStoreAccessFault exception /\
      store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] tlb va W8
        (word_to_le_bytes W8 value) data_txns
        (StoreFault ExcStoreAccessFault fault [] tlb2) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_txns sys written /\
      R_hart (set_tlb postfetch tlb2) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      R_clint_hart_zero (sys_clint written) body /\
      R_sail_sig (sys_sig written) body /\
      (forall r, r <> sail_tlb_reg -> r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
        r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
        r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
        ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.execute (ST.STORE (imm, ST.Regidx src, ST.Regidx rs, width_bytes_Z W8)))
        (entry, board_memory sys)
        (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception fault, sail_pc body)) (ST.Virtaddr va))
        (body, board_memory sys) t_read).
  { intros entry hentry Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hsig Hhartid.
    destruct (Haddressed entry Hentry Hclint Hcache Hentrycontrols Hhartid)
      as (body & t_store & suffix & _ & Hrelated & Hcache' & Hclint'
        & Hframe & Hstore & Hroute & Hwrite).
    set (mem := board_memory sys).
    pose proof (scalar_paging_registers_from_hart hentry entry eff Hentry Hpaging Hsatp) as Hregisters.
    destruct (sail_scalar_access_setup_from_pmm_profile board hentry entry mem true W8 rs imm
      Hentry Hstatus Hregisters HS Hpmm') as (t_info & t_addr & _ & Hinfo & Haddr & _).
    set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
    destruct (sail_rX_bits_runs reject_effects entry src) as (t_read & Hread0).
    rewrite <- (R_hart_xregs hentry entry Hentry src) in Hread0.
    pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ Hread0) as Hread.
    destruct (sail_execute_store_trap_from_virtual handle
      ltac:(intros T error [regs memory]; reflexivity) imm (ST.Regidx rs) (ST.Regidx src) W8 value ai
      (ST.Virtaddr va) (ST.register_lookup sail_priv_reg body)
      (scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault) (sail_pc body)
      (entry, mem) (entry, mem) (entry, mem) (body, mem) t_read t_info t_addr t_store
      Hread Hinfo Haddr Hwrite) as (reported & Hexec & _ & Hoffset).
    rewrite Hoffset in Hexec.
    exists body, tlb_data, (ST.E_SAMO_Access_Fault tt), (walk ++ suffix), (t_read ++ t_info ++ t_addr ++ t_store).
    split; [exact I|]. split; [constructor|].
    split; [exact Hstore|]. split; [exact Hroute|].
    split; [exact Hrelated|].
    split; [exact Hcache'|]. split; [exact Hclint'|].
    split.
    - rewrite Hsig_written. unfold R_sail_sig in *. now rewrite !Hframe by discriminate.
    - split; [intros; apply Hframe; assumption | exact Hexec]. }
  destruct (@ScalarAccessBoardExactPmaRawIntegerRoutedWrittenDevicesFault.scalar_exact_board_raw_integer_store_from_routed_written_devices_fault SailFloatOps
    sys h s (input_step_no i) raw W8 ExcStoreAccessFault fault
    (sys_clint written) (sys_sig written) data_shape tlb ic txns fetched t_fetch
    waiting final final_mem trace
    Hencoding Hboundary Hwait Hnone Hmatch Heffective_pmm
    ltac:(intros entry hentry Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hsig Hhartid;
      destruct (Hcallback entry Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hsig Hhartid)
        as (body & tlb2 & exception & data_txns & tr & Hproof);
      exists body, tlb2, exception, data_txns, tr; rewrite <- Hwritten'; exact Hproof)
    Hepc Hsd (fun _ => conj (fun _ => Hgva) (Hvec (exception_code ExcStoreAccessFault))) Hfixed)
    as (trapped & data_txns & Hobserved & Hdata & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped
    (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint written)
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig written)) (sys_ram sys))).
  set (obs := mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault)
    (txns ++ data_txns)).
  exists sys_final, trapped, obs.
  split; [exact Hmem|].
  split.
  - split.
    + split.
      * destruct Hclocked as [[Hpath _ _] _].
        eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact].
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
        rewrite Hic.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent (proj1 Hmatch) Hbus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * right. exists written. now rewrite <- Hwritten' in Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_integer_translated_misaligned_clint_w8_singleton_store_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_translated_misaligned_clint_w8_singleton_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_translated_misaligned_clint_w8_singleton_store_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.
