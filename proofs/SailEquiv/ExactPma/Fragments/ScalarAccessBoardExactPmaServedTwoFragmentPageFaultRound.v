(** * Replay a sampled split LOAD from its served source page fault *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull MacroSchedule WfiEquiv
  ScalarAccessGeometry ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaServedTwoFragmentPageFault
  ScalarAccessBoardExactPmaTwoFragmentRamLoadLowFaultRound
  ScalarAccessBoardExactPmaTwoFragmentRamLoadFaultRound.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Local Lemma scalar_split_load_fragment_addresses_differ va :
  @add_vec_int 64 va (4096 - bv_unsigned va mod 4096) <> va.
Proof.
  pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)) as Hoffset.
  rewrite sail_scalar_address_offset. apply bv_add_Z_neq_self.
  - lia.
  - change (4096 - bv_unsigned va mod 4096 < 18446744073709551616). lia.
Qed.

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_served_two_fragment_load_page_fault_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  exists (high : bool) raw w signed rd rs delta fetched trace,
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
      let room := 4096 - bv_unsigned va mod 4096 in
      let va_high := @add_vec_int 64 va room in
      let fault_va := if high then va_high else va in
      translation_active cs eff = true /\
      room < width_bytes_Z w /\
      exists data_bus final_tlb,
        load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_bus
          (LoadFault ExcLoadPageFault fault_va final_tlb) /\
        bus_txns_step bus data_bus (sys_ram sys) (sys_ram sys).

Lemma scalar_exact_board_served_two_fragment_page_fault_has_route i s mem :
  scalar_exact_board_served_two_fragment_load_page_fault_admissible i s mem ->
  scalar_exact_board_two_fragment_load_low_fault_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_two_fragment_load_high_fault_admissible initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hactive & Hdispatch & high & raw & w & signed & rd & rs & delta &
    fetched & trace & Hfetch & Hdecode & Hserved).
  destruct high; [right | left].
  all: refine (conj Hexit (conj Htick (conj Hactive (conj Hdispatch _)))).
  all: exists raw, w, signed, rd, rs, delta, fetched, trace.
  all: split; [exact Hfetch | split; [exact Hdecode |]].
  all: intros sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus.
  all: pose proof Hrelated as (_ & _ & Hboundary).
  all: destruct (Hserved sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus)
    as (Hpaged & Hcross & data_bus & final_tlb & Hload & Hdata).
  all: set (va := bv_add (read_xreg h rs) delta).
  all: set (va_high := @add_vec_int 64 va (4096 - bv_unsigned va mod 4096)).
  all: pose proof (scalar_split_load_fragment_addresses_differ va) as Hdistinct.
  all: split; [exact Hpaged | split; [exact Hcross |]].
  - destruct (scalar_exact_board_served_two_fragment_load_page_fault_policy
      sys h s tlb va w data_bus va_high final_tlb Hboundary Hpaged Hcross Hload Hdata)
      as [(walk & _ & _ & _ & Hfault & _) |
          (pa_low & mid_tlb & walk_low & reads_low & loaded_low & walk_high & _
           & Hlow & Hwalk_low & _ & _ & _ & Hallow & Hrange & Hhigh & Hwalk_high & _ & _)].
    + exfalso. exact (Hdistinct Hfault).
    + exists pa_low, mid_tlb, walk_low, ExcLoadPageFault, walk_high.
      exact (conj Hlow (conj Hhigh (conj Hwalk_low (conj Hwalk_high (conj Hallow Hrange))))).
  - destruct (scalar_exact_board_served_two_fragment_load_page_fault_policy
      sys h s tlb va w data_bus va final_tlb Hboundary Hpaged Hcross Hload Hdata)
      as [(walk & _ & Hwalk & Hwalk_bus & _ & _) |
          (pa_low & mid_tlb & walk_low & reads_low & loaded_low & walk_high & _
           & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfault & _)].
    + exists ExcLoadPageFault, walk. exact (conj Hwalk Hwalk_bus).
    + exfalso. exact (Hdistinct (eq_sym Hfault)).
Qed.

Theorem scalar_exact_board_served_two_fragment_load_page_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_served_two_fragment_load_page_fault_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated Hserved.
  destruct (scalar_exact_board_served_two_fragment_page_fault_has_route i s
    (board_memory sys) Hserved) as [Hlow | Hhigh].
  - exact (scalar_exact_board_two_fragment_load_low_fault_round
      initial_ram disk sectors i sys h s Hrelated Hlow).
  - exact (scalar_exact_board_two_fragment_load_high_fault_round
      initial_ram disk sectors i sys h s Hrelated Hhigh).
Qed.

End Replay.
