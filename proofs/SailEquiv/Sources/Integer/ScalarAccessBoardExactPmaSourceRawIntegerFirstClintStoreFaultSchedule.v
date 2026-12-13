(** * Raw integer STORE with a CLINT fault in the first translated fragment *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv FenceEquiv
  IrqEquivUpdateFull MacroSchedule ICacheBoundary SeqMacroOutcome BoundaryOutcomeAgreement
  ClintEquiv_Profile PmpEquiv PCBridge XRegBridge MemComposition ScalarAccessDirectTranslationCache
  ScalarAccessExecuteStore ScalarAccessFaultAddress ScalarAccessOrdinaryTrapHandler
  ScalarAccessPointerMask ScalarAccessSetupPmm ScalarAccessSourceBoardMacro
  ScalarAccessPmaRangeComposition ScalarPagingProfilePreservation
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaKnownSourceFetchMatch
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaReachableDataProfile
  ScalarAccessBoardExactPmaRawIntegerRoutedWrittenRamFault
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaSourceLabelledProjection ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeClassifiedFromWalk
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreRangeNonstandardFromWalk ScalarAccessGeometry
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadVirtual.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

#[local] Existing Instance SailFloatOps.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_source_raw_integer_first_clint_store_fault_case sys h : Prop :=
    hart_wait h = false /\
    select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None /\
    exists raw fetch_txns tlb ic w len second pa walk final_tlb,
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
      let rs := bv_extract 15 5 raw in
      let src := bv_extract 20 5 raw in
      let imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw) in
      raw = encode_store w imm rs src /\
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccStore in
      is_aligned va w = false /\
      translation_active cs eff = true /\
      scalar_virtual_ranges true va w = [(va, len); second] /\
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa final_tlb) /\
      bus_txns_step ram_bus walk (sys_ram sys) (sys_ram sys) /\
      scalar_clint_window pa (Z.of_nat len) /\
      let chunk := scalar_uniform_width pa len in
      let permit j := pmp_check (csr_pmp cs) eff
        (bv_add_Z pa (Z.of_nat j * width_bytes_Z chunk)) chunk AccStore in
      (scalar_aligned_odd_range pa len = true \/
       (scalar_aligned_odd_range pa len = false /\ exists denied : option nat,
        match denied with
        | Some i => (i < len / width_bytes chunk)%nat /\
            (forall j, (j < i)%nat -> permit j = true) /\ permit i = false
        | None => (width_bytes chunk <= len)%nat /\
            scalar_clint_native_register_rejected pa chunk /\
            forall j, (j < len / width_bytes chunk)%nat -> permit j = true
        end)).

Definition scalar_exact_board_source_raw_integer_first_clint_store_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_source_raw_integer_first_clint_store_fault_case sys h.

Theorem scalar_exact_board_source_raw_integer_first_clint_store_fault_step
    initial_ram disk sectors i sys h s waiting final final_mem trace :
  @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys h s ->
  input_exit_wait i = false ->
  macro_ticks_once i ->
  scalar_exact_board_source_raw_integer_first_clint_store_fault_case sys h ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s (board_memory sys) waiting final final_mem trace ->
  exists sys' h' obs,
    final_mem = board_memory sys' /\
    @scalar_exact_board_machine_pmm_boundary SailFloatOps initial_ram disk sectors sys' h' final /\
    @scalar_exact_board_source_labelled_round SailFloatOps sys h obs sys' h' /\
    sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
      s (board_memory sys) waiting trace (macro_boundary_outcome obs).
Proof.
  intros Hmachine Hexit Htick Hcase Hrun.
  destruct Hmachine as [(Hreach & Hcoherent & Hboundary) HpmmM].
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hpmp & Haligned & Hepc & Hsd & Hgva & Hvec & Hpmm).
  destruct Hcase
    as (Hwait & Hnone & raw & txns & tlb & ic & w & len & second & pa & walk & final_tlb
      & Hfetch & Hbus & Hopcode & Hmisaligned & Hactive
      & Hplan & Htranslation & Hwalk & Hwindow & Hbranch).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule
    sys h s txns raw tlb ic (sys_ram sys)
    Hboundary Hpaging Hsatp Hpmp Hcoherent Haligned Hfetch Hbus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  set (rs := bv_extract 15 5 raw) in *.
  set (src := bv_extract 20 5 raw) in *.
  set (imm := bv_concat 12 (bv_extract 25 7 raw) (bv_extract 7 5 raw)) in *.
  set (va := bv_add (read_xreg h rs) (sext64 imm)) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (eff := effective_priv cs (hart_priv h) AccStore) in *.
  set (value := read_xreg h src).
  set (postfetch := set_icache (set_tlb h tlb) ic).
  set (mem := board_memory sys).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hsame : scalar_source_board_ram sys (sys_ram sys) = sys)
    by (destruct sys; reflexivity).
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  destruct (scalar_paged_two_range_split va w len second Hplan) as (Hlength & Hsplit & _).
  assert (Haddressed : exists fault_va data, forall entry,
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tr,
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      R_hart (set_tlb postfetch final_tlb) body /\
      R_scalar_direct_translation_cache final_tlb body /\
      store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] tlb va w
        (word_to_le_bytes w value) data (StoreFault ExcStoreAccessFault fault_va [] final_tlb) /\
      bus_txns_step bus data sys sys /\
      sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) (width_bytes_Z w)
        (scalar_store_payload w value) (ST.Store ST.Data) ai false false false)
        (entry, mem)
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc body)))
        (body, mem) tr).
  { destruct Hbranch as [Hodd | (Hnative & denied & Hdenied)].
    - exists va, walk. intros entry Hentry Hcache Hcontrols Hid.
      destruct (scalar_exact_board_clint_translated_first_store_range_nonstandard_from_walk
        va pa w len [second] value postfetch entry final_tlb walk sys
        Hlength Hsplit Hplan Hwindow Hodd Hmisaligned Hactive Htranslation Hwalk Hsingle
        Hentry Hcache Hpaging Hsatp Hcontrols Hid Hpmp)
        as (body & t_walk & tr & _ & Hframe & Hrelated & Hcache' & _ & Hstore & Hroute & _ & Hwrite).
      exists body, tr. exact (conj Hframe (conj Hrelated (conj Hcache' (conj Hstore (conj Hroute Hwrite))))).
    - set (chunk := scalar_uniform_width pa len).
      set (target := match denied with
        | Some j => scalar_fault_address va pa (bv_add_Z pa (Z.of_nat j * width_bytes_Z chunk))
        | None => va
        end).
      set (suffix := match denied with
        | Some _ => []
        | None => [(BusStore pa chunk
            (le_bytes_to_word64 (firstn (width_bytes chunk) (firstn len (word_to_le_bytes w value)))),
            BusFault)]
        end).
      exists target, (walk ++ suffix). intros entry Hentry Hcache Hcontrols Hid.
      destruct (scalar_exact_board_clint_translated_first_store_range_fault_from_walk
        va pa w len [second] value denied postfetch entry final_tlb walk sys
        Hlength Hsplit Hplan Hwindow Hnative Hmisaligned Hactive Htranslation Hwalk Hsingle
        Hdenied Hentry Hcache Hpaging Hsatp Hcontrols Hid Hpmp)
        as (body & t_walk & tr & _ & Hframe & Hrelated & Hcache' & _ & Hstore & Hroute & _ & Hwrite).
      exists body, tr. exact (conj Hframe (conj Hrelated (conj Hcache' (conj Hstore (conj Hroute Hwrite))))). }
  destruct Haddressed as (fault_va & data_trace & Haddressed).
  pose proof (Hpmm eff (fun _ => HpmmM)) as Heffective_pmm.
  assert (Hcallback : forall entry,
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    scalar_pmm_disabled entry eff ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry)) (MachineWord.N_to_word 1 1) = true ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tr,
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
        (word_to_le_bytes w value) data_trace (StoreFault ExcStoreAccessFault fault_va [] final_tlb) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys
        (scalar_source_board_ram sys (sys_ram sys)) /\
      R_hart (set_tlb postfetch final_tlb) body /\
      R_scalar_direct_translation_cache final_tlb body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle (Sail.execute (ST.STORE (imm, ST.Regidx src, ST.Regidx rs, width_bytes_Z w)))
        (entry, board_memory sys)
        (Sail.with_excinst_offset (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va, sail_pc body)) (ST.Virtaddr va))
        (body, mem) tr).
  { intros entry Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid.
    destruct (Haddressed entry Hentry Hcache Hentrycontrols Hhartid)
      as (body & t_store & Hframe & Hrelated & Hcache' & Hstore & Hbusroute & Hwrite).
    rewrite Hsame.
    pose proof (scalar_paging_registers_from_hart postfetch entry eff Hentry Hpaging Hsatp) as Hregisters.
    destruct (sail_scalar_access_setup_from_pmm_profile board postfetch entry mem true w rs imm
      Hentry Hstatus Hregisters HS Hpmm') as (t_info & t_addr & _ & Hinfo & Haddr & _).
    destruct (sail_rX_bits_runs reject_effects entry src) as (t_read & Hread_reg).
    rewrite <- (R_hart_xregs postfetch entry Hentry src) in Hread_reg.
    pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
      board mem _ _ _ _ _ _ Hread_reg) as Hread.
    destruct (sail_execute_store_trap_from_virtual handle
      ltac:(intros T e [regs physical]; reflexivity)
      imm (ST.Regidx rs) (ST.Regidx src) w value ai
      (ST.Virtaddr va) (ST.register_lookup sail_priv_reg body)
      (scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) fault_va)
      (sail_pc body) (entry, mem) (entry, mem)
      (entry, mem) (body, mem) t_read t_info t_addr t_store
      Hread Hinfo Haddr Hwrite)
      as (reported & Hexec & _ & Hoffset).
    rewrite Hoffset in Hexec.
    eexists body, _. exact (conj Hstore (conj Hbusroute (conj Hrelated (conj Hcache' (conj Hframe Hexec))))). }
  destruct (@scalar_exact_board_raw_integer_store_from_routed_written_ram_fault SailFloatOps
    sys h s (input_step_no i) raw w ExcStoreAccessFault fault_va
    (sys_ram sys) (fun txns => txns = data_trace)
    tlb ic txns fetched t_fetch waiting final final_mem trace
    Hopcode Hboundary Hwait Hnone Hmatch Heffective_pmm
    ltac:(intros entry fetched_hart Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid;
      destruct (Hcallback entry Hentry Hcache Hentrycontrols Hpmm' HS Hclint Hhartid)
        as (body & tr & Hproof);
      exists body, final_tlb, (ST.E_SAMO_Access_Fault tt), data_trace, tr;
      split; [reflexivity|]; split; [constructor|]; exact Hproof)
    Hepc Hsd (fun _ => conj (fun _ => Hgva) (Hvec (exception_code ExcStoreAccessFault))) Hfixed)
    as (trapped & data & Hobserved & Hdata & Hlabel & _ & Hmem & Hclocked & Hexact & Hcontrols & Hic).
  set (sys_final := scalar_source_board_tick (scalar_source_board trapped sys (sys_ram sys))).
  set (obs := mkHartMacroObservation (HTrap false (exception_code ExcStoreAccessFault) fault_va)
    (txns ++ data)).
  exists sys_final, trapped, obs.
  split; [exact Hmem|].
  split.
  - split.
    + split.
      * destruct Hclocked as [[Hpath _ _] _].
        eapply rt_trans; [exact Hreach|].
        exact (@scalar_exact_board_silent_steps_reachable SailFloatOps _ _ Hpath).
      * split; [|exact Hexact].
        destruct Hmatch as (Hsource & Hsource_fetch_bus & _).
        change (icache_byte_matches_ram (sys_ram sys) (hart_icache trapped)).
        rewrite Hic.
        exact (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h
          (sys_ram sys) txns 4 raw (decode32 raw) tlb ic (sys_ram sys) ltac:(lia)
          Hcoherent Hsource Hsource_fetch_bus)).
    + exact (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols HpmmM).
  - split.
    + split.
      * right. exists (scalar_source_board_ram sys (sys_ram sys)). exact Hlabel.
      * destruct Hclocked as [[Hsilent _ _] _]. exact Hsilent.
    + now rewrite Hexit.
Qed.

Theorem scalar_exact_board_source_raw_integer_first_clint_store_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_source_raw_integer_first_clint_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  exact (scalar_exact_board_source_raw_integer_first_clint_store_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick (Hadmit sys h (proj2 (proj2 (proj1 Hmachine))) eq_refl) Hrun).
Qed.

