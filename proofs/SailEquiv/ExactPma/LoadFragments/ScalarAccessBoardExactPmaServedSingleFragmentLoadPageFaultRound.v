(** * Replay a sampled singleton LOAD from a served source page fault *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull MacroSchedule
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessMisalignedRam
  ScalarAccessReadRangePageFaultTrace ScalarAccessBoardExactPmaSingleFragmentRamLoadTranslationFaultRound.
From RocqVMProofs.SailEquiv Require SailPostlude.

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

Definition scalar_exact_board_served_single_fragment_load_page_fault_admissible i s mem : Prop :=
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
          (LoadFault ExcLoadPageFault fault_va final_tlb) /\
        bus_txns_step bus data_bus (sys_ram sys) (sys_ram sys).

Lemma scalar_exact_board_served_single_fragment_load_page_fault_has_route i s mem :
  scalar_exact_board_served_single_fragment_load_page_fault_admissible i s mem ->
  scalar_exact_board_single_fragment_load_translation_fault_admissible initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hactive & Hdispatch & raw & w & signed & rd & rs & delta &
    fetched & trace & Hfetch & Hdecode & Hserved).
  refine (conj Hexit (conj Htick (conj Hactive (conj Hdispatch _)))).
  exists raw, w, signed, rd, rs, delta, fetched, trace.
  split; [exact Hfetch|]. split; [exact Hdecode|].
  intros sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus cs priv eff va.
  destruct (Hserved sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus)
    as (Hmisalign & Hsingle & Hpaged & data_bus & fault_va & final_tlb & Hload & Hdata).
  refine (conj Hmisalign (conj Hsingle (conj Hpaged _))).
  pose proof (proj1 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
    tlb va w data_bus (LoadFault ExcLoadPageFault fault_va final_tlb) eq_refl Hmisalign)
    Hload) as Hread.
  change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w) data_bus
    (LoadFault ExcLoadPageFault fault_va final_tlb)) in Hread.
  change (scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]) in Hsingle.
  rewrite Hsingle in Hread.
  destruct (scalar_single_read_range_page_fault cfg cs priv tlb va (width_bytes w)
    data_bus fault_va final_tlb Hread) as (Hwalk & _ & _).
  exists ExcLoadPageFault, data_bus. exact (conj Hwalk Hdata).
Qed.

Theorem scalar_exact_board_served_single_fragment_load_page_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_served_single_fragment_load_page_fault_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated Hserved.
  apply (scalar_exact_board_single_fragment_load_translation_fault_round initial_ram disk sectors
    i sys h s Hrelated).
  now apply scalar_exact_board_served_single_fragment_load_page_fault_has_route.
Qed.

End Replay.
