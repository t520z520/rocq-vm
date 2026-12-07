(** * Exact sampled load/store round from source decoding *)
From Stdlib Require Import ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull MacroSchedule ScalarAccessPointerMask
  ScalarAccessBoardExactPmaAlignedDataReplay ScalarAccessBoardExactPmaDecodedDataEncoding
  ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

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

Definition scalar_exact_board_decoded_data_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  exists raw fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    ((exists w signed rd rs delta,
        decode32 raw = Some (I_Load w signed rd rs delta) /\
        forall sys h txns tlb ic,
          related sys h s -> mem = board_memory sys ->
          fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
          bus_txns_step bus txns (sys_ram sys) (sys_ram sys) ->
          scalar_exact_board_aligned_data_route h s tlb ic AccLoad
            (bv_add (read_xreg h rs) delta) w) \/
     (exists w rs1 rs2 delta,
        decode32 raw = Some (I_Store w rs1 rs2 delta) /\
        forall sys h txns tlb ic,
          related sys h s -> mem = board_memory sys ->
          fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
          bus_txns_step bus txns (sys_ram sys) (sys_ram sys) ->
          scalar_exact_board_aligned_data_route h s tlb ic AccStore
            (bv_add (read_xreg h rs1) delta) w)).

(** The decoded source alternative and its route premise supply the prior
    aligned-data classifier after actual sampled fetch. *)
Lemma scalar_exact_board_decoded_data_implies_aligned_data i s mem :
  scalar_exact_board_decoded_data_admissible i s mem ->
  scalar_exact_board_aligned_data_admissible initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Hticks & Hactive & Hdispatch & raw & fetched & trace & Hfetch & Hdecoded).
  refine (conj Hexit (conj Hticks (conj Hactive (conj Hdispatch _)))).
  exists raw, fetched, trace. split; [exact Hfetch|].
  intros sys h txns tlb ic Hrelated Hmem Hsource Hbus.
  destruct Hdecoded as
    [(w & signed & rd & rs & delta & Hdecode & Hroute)
    | (w & rs1 & rs2 & delta & Hdecode & Hroute)].
  - eapply scalar_decoded_load_aligned_data_encoding; [exact Hdecode|].
    eapply Hroute; eassumption.
  - eapply scalar_decoded_store_aligned_data_encoding; [exact Hdecode|].
    eapply Hroute; eassumption.
Qed.

Theorem scalar_exact_board_decoded_data_round i sys h s :
  related sys h s ->
  scalar_exact_board_decoded_data_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated Hadmissible.
  eapply scalar_exact_board_aligned_data_round; [exact Hrelated|].
  now apply scalar_exact_board_decoded_data_implies_aligned_data.
Qed.

End Replay.
