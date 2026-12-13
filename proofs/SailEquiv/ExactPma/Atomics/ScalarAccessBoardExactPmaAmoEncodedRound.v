(** * Complete encoded AMO data dispatch from sampled fetch *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart FloatOps Decode PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus ClockBridge HartStateEquiv IrqEquivUpdateFull
  MacroSchedule ICacheBoundary ScalarAccessPointerMask ScalarAccessAmoEncoding ScalarAccessBoardClockSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaAmo ScalarAccessBoardExactPmaAmoTranslationFault
  ScalarAccessBoardExactPmaAmoProtectionTrap ScalarAccessBoardExactPmaAtomicSourceCases.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaAmoAlignedRound
  ScalarAccessBoardExactPmaEarlyAddressTrap ScalarAccessBoardDispatchAmoMisaligned.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_amo_encoded_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists aw op aq rl rd rs1 rs2 fetched trace,
    let raw := scalar_amo_word aw op aq rl rs1 rs2 rd in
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

Theorem scalar_exact_board_amo_encoded_round i sys h s :
  related sys h s ->
  scalar_exact_board_amo_encoded_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (Hexit & Hticks & Hactive & Hdispatch & aw & op & aq & rl & rd & rs1 & rs2 &
      fetched & tf & Hfetch & Hpmm & Hcache).
  assert (Haddress : forall sys0 h0, related sys0 h0 s -> read_xreg h0 rs1 = read_xreg h rs1).
  { intros sys0 h0 (_ & _ & Hboundary0).
    pose proof Hrelated as (_ & _ & Hboundary).
    rewrite (R_hart_xregs h0 s (scalar_exact_boundary_hart _ _ _ _ Hboundary0) rs1).
    symmetry. exact (R_hart_xregs h s (scalar_exact_boundary_hart _ _ _ _ Hboundary) rs1). }
  destruct (is_aligned (read_xreg h rs1) (atomic_width_to_access aw)) eqn:Halign.
  - apply (scalar_exact_board_amo_aligned_round initial_ram disk sectors i sys h s Hrelated).
    refine (conj Hexit (conj Hticks (conj Hactive (conj Hdispatch _)))).
    exists aw, op, aq, rl, rd, rs1, rs2, fetched, tf.
    split; [exact Hfetch|].
    intros sys0 h0 txns tlb ic Hrelated0 Hmem Hsource.
    split; [exact (Hpmm sys0 h0 Hrelated0 Hmem)|].
    split; [now rewrite (Haddress sys0 h0 Hrelated0)|].
    exact (Hcache sys0 h0 txns tlb ic Hrelated0 Hmem Hsource).
  - apply (scalar_exact_board_misaligned_amo_round initial_ram disk sectors i sys h s Hrelated).
    refine (conj Hexit (conj Hticks (conj Hactive (conj Hdispatch _)))).
    exists (scalar_amo_word aw op aq rl rs1 rs2 rd), fetched, tf.
    split; [exact Hfetch|].
    intros sys0 h0 Hrelated0 Hmem.
    apply (ScalarBaseMisalignedAmo h0 s (scalar_amo_word aw op aq rl rs1 rs2 rd)
      aw op aq rl rd rs1 rs2).
    + reflexivity.
    + exact (scalar_amo_decode aw op aq rl rs1 rs2 rd).
    + now rewrite (Haddress sys0 h0 Hrelated0).
    + exact (Hpmm sys0 h0 Hrelated0 Hmem).
Qed.

End Replay.
