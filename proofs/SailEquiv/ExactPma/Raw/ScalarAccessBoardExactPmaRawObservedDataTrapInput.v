(** * Admit observed data traps directly from the served raw instruction *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus SailScalarPhysicalBus
  SeqMacroOutcome BoundaryOutcomeAgreement MemComposition MacroSchedule ICacheBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardTraceRegisterFrame
  ScalarAccessBoardExactPmaRawRamOutcomeSchedule ScalarAccessRawLoadStoreEncoding
  ScalarAccessBoardExactPmaRawPagedLoadTrapOutcomeSchedule
  ScalarAccessBoardExactPmaRawSingletonStoreRouteTrapOutcomeSchedule
  ScalarAccessBoardExactPmaRawAdmissibleSplitStoreTrapSchedule
  ScalarAccessBoardExactPmaReachableSplitStoreAdmissibleTrap.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section RawObservedDataTrapInput.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_raw_paged_load_trap_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists raw tlb ic fetch_txns cause address,
      let imm := bv_extract 20 12 raw in
      let rs := bv_extract 15 5 raw in
      let rd := bv_extract 7 5 raw in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      let ram := sys_ram sys in
      hart_wait h = false /\
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step bus fetch_txns ram ram /\
      bv_extract 0 7 raw = Z_to_bv 7 0x03 /\ bv_unsigned (bv_extract 12 3 raw) <> 7 /\
      translation_active cs (effective_priv cs priv AccLoad) = true /\
      Forall (sail_event_preserves_register (ST.R_bitvector_64 ST.mseccfg)) trace /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address) /\
      forall w signed,
        decode32 raw = Some (I_Load w signed rd rs (sext64 imm)) ->
        let width := width_bytes_Z w in
        (((is_aligned va w = true \/
            (is_aligned va w = false /\ scalar_virtual_ranges true va w = [(va, width_bytes w)])) /\
          scalar_exact_board_served_load_fragment_route cs priv ram tlb va width) \/
         exists first,
          let second := width - first in
          let va_high := @add_vec_int 64 va first in
          let lo := Z.to_nat first in
          0 < first < width /\
          @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) /\
          scalar_exact_board_served_load_fragment_route cs priv ram tlb va first /\
          (forall pa_low mid_tlb walk_low reads_low,
            translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low mid_tlb) ->
            scalar_read_ranges translate_addr_direct cfg cs priv [] tlb [(va, lo)]
              (walk_low ++ reads_low) (LoadOk (mem_read_bytes ram pa_low lo) mid_tlb) ->
            bus_txns_step bus (walk_low ++ reads_low) ram ram ->
            scalar_exact_board_served_load_fragment_route cs priv ram mid_tlb va_high second)).

Theorem scalar_exact_board_observed_raw_paged_load_trap_is_framed i s mem :
  scalar_exact_board_observed_raw_paged_load_trap_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  apply scalar_exact_board_observed_paged_load_trap_from_fragment_routes_is_framed.
  split; [exact Hexit|]. split; [exact Htick|].
  intros sys h waiting final final_mem trace Hmem Hinvariant Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (raw & tlb & ic & fetch_txns & cause & address & Hwait & Hfetch & Hbus & Hop & Hsupported &
      Hactive & Hframe & Hobserve & Hshape).
  destruct (scalar_raw_load_candidate raw Hop Hsupported) as (w & signed & Hwidth & Hraw & Hdecode).
  exists w, signed, (bv_extract 20 12 raw), (bv_extract 15 5 raw), (bv_extract 7 5 raw),
    tlb, ic, fetch_txns, cause, address.
  split; [exact Hwait|]. split; [exact Hwidth|]. split.
  - cbn beta zeta. now rewrite <- Hraw.
  - exact (conj Hbus (conj Hactive (conj Hframe (conj Hobserve (Hshape w signed Hdecode))))).
Qed.
Definition scalar_exact_board_observed_raw_singleton_store_trap_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists raw tlb ic fetch_txns cause address,
      let imm := scalar_raw_store_immediate raw in
      let rs1 := bv_extract 15 5 raw in
      let rs2 := bv_extract 20 5 raw in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let va := bv_add (read_xreg h rs1) (sext64 imm) in
      let ram := sys_ram sys in
      hart_wait h = false /\
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step bus fetch_txns ram ram /\
      bv_extract 0 7 raw = Z_to_bv 7 0x23 /\ bv_unsigned (bv_extract 12 3 raw) < 4 /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address) /\
      forall w,
        decode32 raw = Some (I_Store w rs1 rs2 (sext64 imm)) ->
        scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccStore)) va w =
          [(va, width_bytes w)] /\
        (forall pa walk retained_tlb,
          translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa retained_tlb) ->
          bus_txns_step bus walk ram ram ->
          pma_check_range cfg pa (width_bytes_Z w) AccStore false false = None \/
          sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true).

Definition scalar_exact_board_observed_raw_split_store_trap_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists raw tlb ic fetch_txns cause address,
      let imm := scalar_raw_store_immediate raw in
      let rs1 := bv_extract 15 5 raw in
      let rs2 := bv_extract 20 5 raw in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let va := bv_add (read_xreg h rs1) (sext64 imm) in
      let ram := sys_ram sys in
      hart_wait h = false /\
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step bus fetch_txns ram ram /\
      bv_extract 0 7 raw = Z_to_bv 7 0x23 /\ bv_unsigned (bv_extract 12 3 raw) < 4 /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address) /\
      forall w,
        decode32 raw = Some (I_Store w rs1 rs2 (sext64 imm)) ->
        let width := width_bytes_Z w in
        let bytes := word_to_le_bytes w (read_xreg h rs2) in
        exists first,
          0 < first < width /\
          @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first) /\
          translation_active cs (effective_priv cs priv AccStore) = true /\
          (forall pa walk tlb',
            translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
            bus_txns_step bus walk ram ram ->
            0x80000000 <= bv_unsigned pa) /\
          scalar_exact_board_split_store_accepted_routes_are_ram sys h tlb va first width bytes /\
          (forall data_txns trapped final_ram,
            hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
              (clint_mtime (sys_clint sys)) bus h ram
              (mkHartMacroObservation (HTrap false cause address) (fetch_txns ++ data_txns))
              trapped final_ram ->
            bus_txns_step bus data_txns ram final_ram ->
            icache_byte_matches_ram ram ic ->
            icache_byte_matches_ram final_ram ic).

Theorem scalar_exact_board_observed_raw_singleton_store_trap_is_framed i s mem :
  scalar_exact_board_observed_raw_singleton_store_trap_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  apply scalar_exact_board_observed_singleton_store_route_trap_is_framed.
  split; [exact Hexit|]. split; [exact Htick|].
  intros sys h waiting final final_mem trace Hmem Hinvariant Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (raw & tlb & ic & fetch_txns & cause & address & Hwait & Hfetch & Hbus & Hop & Hsupported &
      Hobserve & Hshape).
  destruct (scalar_raw_store_candidate raw Hop Hsupported) as (w & Hraw & Hdecode).
  destruct (Hshape w Hdecode) as (Hplan & Hroute).
  exists w, (scalar_raw_store_immediate raw), (bv_extract 15 5 raw), (bv_extract 20 5 raw),
    tlb, ic, fetch_txns, cause, address.
  split; [exact Hwait|]. split.
  - cbn beta zeta. now rewrite <- Hraw.
  - exact (conj Hbus (conj Hplan (conj Hroute Hobserve))).
Qed.

Theorem scalar_exact_board_observed_raw_split_store_trap_is_framed i s mem :
  scalar_exact_board_observed_raw_split_store_trap_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  apply scalar_exact_board_observed_split_store_admissible_trap_is_framed.
  split; [exact Hexit|]. split; [exact Htick|].
  intros sys h waiting final final_mem trace Hmem Hinvariant Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (raw & tlb & ic & fetch_txns & cause & address & Hwait & Hfetch & Hbus & Hop & Hsupported &
      Hobserve & Hshape).
  destruct (scalar_raw_store_candidate raw Hop Hsupported) as (w & Hraw & Hdecode).
  destruct (Hshape w Hdecode) as (first & Hbounds & Hsplit & Hactive & Hbase & Hram & Hcache).
  exists w, (scalar_raw_store_immediate raw), (bv_extract 15 5 raw), (bv_extract 20 5 raw),
    first, tlb, ic, fetch_txns, cause, address.
  split; [exact Hwait|]. split.
  - cbn beta zeta. now rewrite <- Hraw.
  - exact (conj Hbus (conj Hbounds (conj Hsplit (conj Hactive (conj Hbase (conj Hram (conj Hcache Hobserve))))))).
Qed.
End RawObservedDataTrapInput.
