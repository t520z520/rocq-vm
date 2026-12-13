(** * Exact sampled SC round for every decoded operand *)
From Stdlib Require Import ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv XRegBridge
  IrqEquivUpdateFull MacroSchedule ScalarAccessPointerMask ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardDispatchLrScMisaligned
  ScalarAccessBoardExactPmaEarlyLrSc ScalarAccessBoardExactPmaScComplete
  ScalarAccessAtomicDecodeOpcode.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context {H : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_sc_decoded_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw aw aq rl rd rs1 rs2 fetched trace,
    decode32 raw = Some (I_SC aw aq rl rd rs1 rs2) /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h,
      related sys h s -> mem = board_memory sys ->
      let cs := hart_csr h in
      let priv := hart_priv h in
      let va := read_xreg h rs1 in
      let w := atomic_width_to_access aw in
      let eff := effective_priv cs priv AccStore in
      (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
      (is_aligned va w = true ->
        forall txns tlb ic, fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
        forall pa tlb_data walk,
          translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb_data) ->
          bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
            walk (sys_ram sys) (sys_ram sys) ->
          pmp_check (csr_pmp cs) eff pa w AccStore = true ->
          pma_check_access cfg pa w AccStore true false = Some pma_ram_attrs ->
          reservation_matches cfg (hart_reservation h) pa = true ->
          forall addr b, ic !! addr = Some b ->
            bv_unsigned addr < bv_unsigned pa \/
            bv_unsigned pa + width_bytes_Z w <= bv_unsigned addr)).

Theorem scalar_exact_board_sc_decoded_round i sys h s :
  related sys h s ->
  scalar_exact_board_sc_decoded_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (Hwait & Hticks & Hactive & Hdispatch & raw & aw & aq & rl & rd & rs1 & rs2 & fetched & tf &
      Hdecode & Hfetch & Hpolicy).
  pose proof (scalar_decoded_sc_opcode raw aw aq rl rd rs1 rs2 Hdecode) as Hopcode.
  assert (Haddress : forall sys0 h0, related sys0 h0 s -> read_xreg h0 rs1 = read_xreg h rs1).
  {
    intros sys0 h0 (_ & _ & Hboundary0).
    pose proof Hrelated as (_ & _ & Hboundary).
    rewrite (R_hart_xregs h0 s (scalar_exact_boundary_hart _ _ _ _ Hboundary0) rs1).
    symmetry. exact (R_hart_xregs h s (scalar_exact_boundary_hart _ _ _ _ Hboundary) rs1).
  }
  destruct (is_aligned (read_xreg h rs1) (atomic_width_to_access aw)) eqn:Halign.
  - apply (scalar_exact_board_sc_aligned_round initial_ram disk sectors i sys h s Hrelated).
    refine (conj Hwait (conj Hticks (conj Hactive (conj Hdispatch _)))).
    exists raw, aw, aq, rl, rd, rs1, rs2, fetched, tf.
    refine (conj Hopcode (conj Hdecode (conj Hfetch _))).
    intros sys0 h0 txns tlb ic Hrelated0 Hmem Hsource_fetch.
    destruct (Hpolicy sys0 h0 Hrelated0 Hmem) as [Hpmm Houtside].
    assert (Halign0 : is_aligned (read_xreg h0 rs1) (atomic_width_to_access aw) = true).
    { now rewrite (Haddress sys0 h0 Hrelated0). }
    exact (conj Hpmm (conj Halign0 (Houtside Halign0 txns tlb ic Hsource_fetch))).
  - apply (scalar_exact_board_misaligned_lrsc_round initial_ram disk sectors i sys h s Hrelated).
    refine (conj Hwait (conj Hticks (conj Hactive (conj Hdispatch _)))).
    exists raw, fetched, tf. split; [exact Hfetch|].
    intros sys0 h0 Hrelated0 Hmem. split; [exact Hopcode|].
    apply (ScalarBaseMisalignedSc h0 s raw aw aq rl rd rs1 rs2).
    + exact Hdecode.
    + now rewrite (Haddress sys0 h0 Hrelated0).
    + exact (proj1 (Hpolicy sys0 h0 Hrelated0 Hmem)).
Qed.

End Replay.
