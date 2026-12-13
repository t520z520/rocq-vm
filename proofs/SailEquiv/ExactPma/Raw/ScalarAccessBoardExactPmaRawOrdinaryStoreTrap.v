(** * Choose the ordinary STORE trap route from the raw instruction *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MemComposition MacroSchedule
  ScalarAccessGeometry ScalarAccessRawLoadStoreEncoding ScalarAccessBoardExactPmaObservedActive
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessBoardExactPmaReachableSingletonStoreRouteTrap
  ScalarAccessBoardExactPmaReachableSplitStoreAdmissibleTrap
  ScalarAccessBoardExactPmaReachableSplitStoreTrapWithLowBytes.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_served_ordinary_store_trap_routes sys h tlb va w bytes ic : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let ram := sys_ram sys in
  let paged := translation_active cs (effective_priv cs priv AccStore) in
  let width := width_bytes_Z w in
  let room := 4096 - bv_unsigned va mod 4096 in
  if paged && (room <? width) then
    scalar_exact_board_split_store_accepted_routes_are_ram sys h tlb va room width bytes /\
    scalar_exact_board_split_store_low_byte_cache sys h tlb va room bytes ic
  else
    forall pa walk retained_tlb,
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa retained_tlb) ->
      bus_txns_step bus walk ram ram ->
      pma_check_range cfg pa width AccStore false false = None \/
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true.

Section OrdinaryStoreTrap.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_observed_raw_ordinary_store_trap_input i s mem : Prop :=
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
      let va := bv_add (read_xreg h rs1) (sext64 imm) in
      let ram := sys_ram sys in
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step bus fetch_txns ram ram /\
      bv_extract 0 7 raw = Z_to_bv 7 0x23 /\ bv_unsigned (bv_extract 12 3 raw) < 4 /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false cause address) /\
      forall w,
        decode32 raw = Some (I_Store w rs1 rs2 (sext64 imm)) ->
        scalar_exact_board_served_ordinary_store_trap_routes sys h tlb va w
          (word_to_le_bytes w (read_xreg h rs2)) ic.

Theorem scalar_exact_board_observed_raw_ordinary_store_trap_is_framed i s mem :
  scalar_exact_board_observed_raw_ordinary_store_trap_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hadmit) sys h waiting final final_mem trace Hmem Hinvariant Hpmm Hrun.
  destruct (Hadmit sys h waiting final final_mem trace Hmem Hinvariant Hrun)
    as (raw & tlb & ic & fetch_txns & cause & address & Hfetch & Hbus & Hop & Hsupported
      & Hobserve & Hroutes).
  destruct (scalar_raw_store_candidate raw Hop Hsupported) as (w & Hraw & Hdecode).
  pose proof (Hroutes w Hdecode) as Hroute.
  set (imm := scalar_raw_store_immediate raw).
  set (rs1 := bv_extract 15 5 raw).
  set (rs2 := bv_extract 20 5 raw).
  set (va := bv_add (read_xreg h rs1) (sext64 imm)).
  set (width := width_bytes_Z w).
  set (room := 4096 - bv_unsigned va mod 4096).
  set (paged := translation_active (hart_csr h) (effective_priv (hart_csr h) (hart_priv h) AccStore)).
  set (encoded := encode_store w imm rs1 rs2).
  assert (Hfetch_encoded :
    fetch_instr_direct cfg h fetch_txns (FetchOk 4 encoded (decode32 encoded) tlb ic)).
  { unfold encoded, imm, rs1, rs2. now rewrite <- Hraw. }
  subst mem. rewrite Hexit, Htick in Hrun.
  pose proof Hobserve as Hobserve_exact. rewrite Hexit in Hobserve_exact.
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (scalar_exact_board_synchronous_trap_starts_active 0x80000000 sys h s
    (input_step_no i) waiting final final_mem trace cause address Hboundary Hrun Hobserve_exact) as Hwait.
  change (if paged && (room <? width) then
    scalar_exact_board_split_store_accepted_routes_are_ram sys h tlb va room width
      (word_to_le_bytes w (read_xreg h rs2)) /\
    scalar_exact_board_split_store_low_byte_cache sys h tlb va room
      (word_to_le_bytes w (read_xreg h rs2)) ic
  else
    forall pa walk retained_tlb,
      translate_addr_direct cfg (hart_csr h) tlb (hart_priv h) AccStore va walk (TransOk pa retained_tlb) ->
      bus_txns_step bus walk (sys_ram sys) (sys_ram sys) ->
      pma_check_range cfg pa width AccStore false false = None \/
      sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true) in Hroute.
  destruct (paged && (room <? width))%bool eqn:Hsplit_route.
  - destruct Hroute as [Hram Hcache].
    apply andb_true_iff in Hsplit_route as [Hpaged Hcross].
    apply Z.ltb_lt in Hcross.
    assert (Hroom : 0 < room).
    { unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
    assert (Hwidth : 1 <= width <= 8) by (destruct w; cbv [width width_bytes_Z width_bytes]; lia).
    pose proof (sail_scalar_page_split va width Hwidth) as Hgenerated.
    change (@Sail.split_on_page_boundary 64 va width =
      ST.returnM (Z.min width room, width - Z.min width room)) in Hgenerated.
    rewrite Z.min_r in Hgenerated by lia.
    destruct (scalar_exact_board_reachable_split_store_trap_from_accepted_ram_routes_with_low_byte_cache
      initial_ram disk sectors sys h s (input_step_no i) w imm rs1 rs2 room fetch_txns tlb ic
      waiting final final_mem trace cause address Hinvariant Hwait Hpmm Hfetch_encoded Hbus
      (conj Hroom Hcross) Hgenerated Hpaged Hram Hcache Hrun Hobserve_exact)
      as (fetched & t_fetch & fault_priv & context & fault_pc & executed & t_virtual & _ & _ & _ &
        exc & retained_tlb & data_txns & final_ram & trapped & sys' & _ & _ & _ & _ & Hmemory &
        Hram' & _ & _ & Hsource & Hclock & Hnext & Hcontrols).
    exists sys', trapped, cause, address, (fetch_txns ++ data_txns).
    split; [exact Hmemory|]. constructor; try assumption.
    rewrite Hram'. exact Hsource.
  - assert (Hplan : scalar_virtual_ranges paged va w = [(va, width_bytes w)]).
    { change ((if paged && (room <? width) then
        [(va, Z.to_nat room); (bv_add_Z va room, width_bytes w - Z.to_nat room)%nat]
      else [(va, width_bytes w)]) = [(va, width_bytes w)]).
      now rewrite Hsplit_route. }
    destruct (scalar_exact_board_reachable_singleton_store_route_trap initial_ram disk sectors
      sys h s (input_step_no i) w imm rs1 rs2 fetch_txns tlb ic waiting final final_mem trace
      cause address Hinvariant Hwait Hpmm Hfetch_encoded Hbus Hplan Hrun Hobserve_exact)
      as (fetched & t_fetch & fault_priv & context & fault_pc & executed & t_virtual & _ & _ & _ &
        [(exc & retained_tlb & data_txns & trapped & sys' & _ & _ & _ & _ & _ & Hmemory &
          _ & _ & _ & Hsource & Hclock & Hnext & Hcontrols) |
         (pa & tlb' & routed & translated & t_translate & attrs & Hsuccess & Hserved &
          Haccepted & Houtside & _)]).
    + exists sys', trapped, cause, address, (fetch_txns ++ data_txns).
      split; [exact Hmemory|].
      constructor; [exact Hsource | exact Hobserve | exact Hclock | exact Hnext | exact Hcontrols].
    + destruct (Hroute pa routed tlb' Hsuccess Hserved) as [Hdenied|Hcontained].
      * pose proof (eq_trans (eq_sym Hdenied) Haccepted) as Himpossible. discriminate Himpossible.
      * pose proof (eq_trans (eq_sym Hcontained) Houtside) as Himpossible. discriminate Himpossible.
Qed.
End OrdinaryStoreTrap.
