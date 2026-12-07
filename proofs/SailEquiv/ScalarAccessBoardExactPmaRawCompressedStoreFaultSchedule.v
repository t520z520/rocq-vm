(** * Select the actual singleton or split route for compressed STORE faults *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Operators_mwords.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart PMP Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ClockBridge PCBridge ScalarAccessBoardClockSchedule ScalarAccessBoardControls
  ScalarAccessRvcOrdinaryStoreDecode ScalarAccessRvcOrdinaryStoreDecodeInverse
  ScalarAccessBoardExactPmaObservedCompressedTrapFetch
  ScalarAccessBoardExactPmaCompressedStoreFaultFromData
  ScalarAccessAlignedVirtualLoad ScalarAccessBoardExactPmaSingletonStoreFaultDataFromActual
  ScalarAccessBoardExactPmaSplitStoreFaultDataFromActual
  ScalarAccessBoardExactPmaCompressedSplitStoreLowTranslationTrap
  ScalarAccessBoardExactPmaRawCompressedSplitStorePageFaultFromActualSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ObservedCompressedStoreFault.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.


Definition scalar_exact_board_compressed_store_fault_ram_route sys h (half : word16) tlb ic : Prop :=
  let encoding := rvc_ordinary_store_encoding half in
  let w := rvc_store_width encoding in
  let va := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding)) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let ram := sys_ram sys in
  match scalar_compressed_store_split_start h va w with
  | Some _ => scalar_exact_board_compressed_split_store_page_fault_ram_geometry sys h half tlb ic
  | None =>
    (exists width rs1 rs2 offset, decode16 half = Some (I_Store width rs1 rs2 offset)) /\
    forall pa walk tlb',
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
      bus_txns_step bus walk ram ram ->
      pma_check_range cfg pa (width_bytes_Z w) AccStore false false = None \/
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true
  end.

Local Lemma scalar_compressed_store_singleton_geometry h va w :
  scalar_compressed_store_split_start h va w = None ->
  scalar_virtual_ranges (translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccStore)) va w = [(va, width_bytes w)].
Proof.
  unfold scalar_compressed_store_split_start. cbn beta zeta.
  destruct (is_aligned va w) eqn:Halign.
  - intros _. now apply scalar_virtual_ranges_aligned.
  - unfold scalar_virtual_ranges, width_bytes_Z. cbn beta zeta.
    destruct (translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccStore) &&
      (4096 - bv_unsigned va mod 4096 <? Z.of_nat (width_bytes w)))%bool;
      [discriminate|reflexivity].
Qed.

Definition scalar_exact_board_observed_compressed_store_fault_input i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists cause address execution info,
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address) /\
      sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
        (observe_sail_macro_outcome initial (input_exit_wait i) waiting (ST.Step_Execute (execution, info))) /\
      ST.instr_info_compressed info = true /\
      forall half fetch_txns tlb ic,
        ST.instr_info_instbits info = bv_zero_extend 32 half ->
        fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
        bus_txns_step bus fetch_txns (sys_ram sys) (sys_ram sys) ->
        scalar_exact_board_compressed_store_fault_ram_route sys h half tlb ic.

Theorem scalar_exact_board_observed_compressed_store_fault_is_framed i s mem :
  scalar_exact_board_observed_compressed_store_fault_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit) sys h waiting final final_mem trace Hmem Hinvariant Hpmm Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (cause & address & execution & info & Hobserve & Htyped & Hcompressed & Hroute).
  subst mem.
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  pose proof Hobserve as Hobserve_fixed.
  rewrite Hexit in Hobserve_fixed, Htyped.
  destruct (scalar_exact_board_reachable_observed_compressed_trap_fetch_matches
    initial_ram disk sectors sys h s (input_step_no i) waiting final final_mem trace
    cause address execution info Hinvariant Hfixed Hobserve_fixed Htyped Hcompressed)
    as (_ & half & fetch_txns & tlb & ic & fetched & t_fetch & Hbits & Hmatch & _).
  pose proof Hmatch as (Hfetch & Hbus & _).
  set (encoding := rvc_ordinary_store_encoding half).
  set (w := rvc_store_width encoding).
  set (va := bv_add (read_xreg h (rvc_store_base encoding)) (sext64 (rvc_store_offset encoding))).
  pose proof (Hroute half fetch_txns tlb ic Hbits Hfetch Hbus) as Hpolicy.
  unfold scalar_exact_board_compressed_store_fault_ram_route in Hpolicy. cbn beta zeta in Hpolicy.
  fold encoding w va in Hpolicy.
  assert (Hdecode : exists width rs1 rs2 offset, decode16 half = Some (I_Store width rs1 rs2 offset)).
  { destruct (scalar_compressed_store_split_start h va w); exact (proj1 Hpolicy). }
  destruct Hdecode as (width & rs1 & rs2 & offset & Hdecode).
  pose proof (rvc_ordinary_store_bits_from_source_decode half width rs1 rs2 offset Hdecode) as Hform.
  destruct (scalar_exact_board_observed_compressed_store_fault_from_data
    initial_ram disk sectors sys h s (input_step_no i) half tlb ic fetch_txns fetched t_fetch
    waiting final final_mem trace cause address Hinvariant Hform
    (fun _ => Hpmm) Hmatch
    ltac:(intros outcome executed t_write Hentry Hcache Hpaging Hsatp Hcontrols Hlegal Hstatus Hpmm_entry
      Hcoherent Hwrite;
      destruct (scalar_compressed_store_split_start h va w) eqn:Hselected;
      [ destruct Hpolicy as (_ & first & Hgeometry & Hram_low & Hram_high & Hdisjoint);
        destruct (scalar_compressed_store_split_geometry h va w first Hgeometry)
          as (Hpaged & Hwidth & Hsplit);
        exact (scalar_exact_board_split_store_fault_data_from_actual (set_icache (set_tlb h tlb) ic)
          (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)) (sys_rom sys) (sys_ram sys)
          (rvc_store_base encoding) (rvc_store_data_register encoding) (rvc_store_offset encoding)
          w first outcome executed t_write ic Hwidth Hsplit Hpaged Hentry Hcache
          Hpaging Hsatp Hcontrols Hlegal Hstatus Hpmm_entry Hram_low Hram_high Hcoherent
          (fun pa walk data_tlb => Hdisjoint pa data_tlb walk) Hwrite)
      | destruct Hpolicy as (_ & Hram);
        pose proof (scalar_compressed_store_singleton_geometry h va w Hselected) as Hshape;
        destruct (scalar_exact_board_singleton_store_fault_data_from_actual (set_icache (set_tlb h tlb) ic)
          (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2)) (sys_rom sys) (sys_ram sys)
          (rvc_store_base encoding) (rvc_store_data_register encoding) (rvc_store_offset encoding)
          w outcome executed t_write Hshape Hentry Hcache Hpaging Hsatp Hcontrols Hlegal Hstatus
          Hpmm_entry Hram Hwrite)
          as (exc & exception & target & data_tlb & walk & body & Hkind & Hoffset & Hstore & Hwalk &
            Hsafe & Hend & Hrelated & Hbody_cache & Hframe);
        exists exc, exception, target, data_tlb, walk, (sys_ram sys), body;
        exact (conj Hkind (conj Hoffset (conj Hstore (conj Hwalk (conj Hsafe
          (conj Hend (conj Hrelated (conj Hbody_cache (conj Hframe Hcoherent))))))))) ])
    Hfixed Hobserve_fixed)
    as (exc & target & data_tlb & data_txns & data_ram & Hlabel & _ & _ & _ & _ &
      Hsource & _ & Hmemory & Hclock & Hnext & Hcontrols).
  set (htrap := apply_trap (set_icache (set_tlb h data_tlb) ic) false (exception_code exc) target).
  set (sys' := scalar_source_board_tick (scalar_source_board htrap sys data_ram)).
  exists sys', htrap, cause, address, (fetch_txns ++ data_txns).
  split; [exact Hmemory|].
  constructor; [rewrite Hlabel; exact Hsource|assumption..].
Qed.

Theorem scalar_exact_board_observed_compressed_store_fault_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_compressed_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun.
  destruct (scalar_exact_board_observed_compressed_store_fault_is_framed
    i s (board_memory sys) Hadmit sys h waiting final final_mem trace eq_refl Hinvariant Hpmm Hrun)
    as (sys' & h' & cause & address & txns & Hmem & Hround).
  exists sys', h', (mkHartMacroObservation (HTrap false cause address) txns).
  exact (conj Hmem Hround).
Qed.

End ObservedCompressedStoreFault.
