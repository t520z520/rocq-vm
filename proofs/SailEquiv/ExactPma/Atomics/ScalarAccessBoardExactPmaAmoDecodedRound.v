(** * Complete sampled AMO round from actual source decoding *)
From Stdlib Require Import ZArith Relations.Relation_Operators.
From stdpp Require Import gmap base bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull MacroSchedule ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaAmoEncodedRound
  ScalarAccessAmoDecodeComplete.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_amo_decoded_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw aw op aq rl rd rs1 rs2 fetched trace,
    decode32 raw = Some (I_AMO aw op aq rl rd rs1 rs2) /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    (forall sys h, related sys h s -> mem = board_memory sys ->
      effective_priv (hart_csr h) (hart_priv h) AccAMO = PrivM ->
      scalar_pmm_disabled s PrivM) /\
    forall sys h txns tlb ic,
      related sys h s -> mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccAMO in
      let va := read_xreg h rs1 in
      let w := atomic_width_to_access aw in
      forall walk pa tlb_data,
        translate_addr_direct cfg cs tlb priv AccAMO va walk (TransOk pa tlb_data) ->
        bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
          walk (sys_ram sys) (sys_ram sys) ->
        pmp_check (csr_pmp cs) eff pa w AccAMO = true ->
        pma_check_access cfg pa w AccAMO false false = Some pma_ram_attrs ->
        forall addr b, ic !! addr = Some b ->
          bv_unsigned addr < bv_unsigned pa \/
          bv_unsigned pa + width_bytes_Z w <= bv_unsigned addr).

Theorem scalar_exact_board_amo_decoded_round i sys h s :
  related sys h s ->
  scalar_exact_board_amo_decoded_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (Hexit & Hticks & Hactive & Hdispatch & raw & aw & op & aq & rl & rd & rs1 & rs2 &
      fetched & tf & Hdecode & Hfetch & Hpmm & Hcache).
  pose proof (scalar_decoded_amo_is_symbolic raw aw op aq rl rd rs1 rs2 Hdecode) as Hraw.
  subst raw.
  apply (scalar_exact_board_amo_encoded_round initial_ram disk sectors i sys h s Hrelated).
  refine (conj Hexit (conj Hticks (conj Hactive (conj Hdispatch _)))).
  exists aw, op, aq, rl, rd, rs1, rs2, fetched, tf.
  exact (conj Hfetch (conj Hpmm Hcache)).
Qed.

End Replay.
