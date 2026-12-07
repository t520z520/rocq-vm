(** * Exact sampled LR round for every decoded operand *)
From Stdlib Require Import ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv XRegBridge
  IrqEquivUpdateFull MacroSchedule ScalarAccessPointerMask ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardDispatchLrScMisaligned
  ScalarAccessBoardExactPmaEarlyLrSc ScalarAccessBoardExactPmaLrAlignedRound
  ScalarAccessAtomicDecodeOpcode.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context {H : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_lr_decoded_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw aw aq rl rd rs1 fetched trace,
    decode32 raw = Some (I_LR aw aq rl rd rs1) /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h,
      related sys h s -> mem = board_memory sys ->
      effective_priv (hart_csr h) (hart_priv h) AccLoad = PrivM ->
      scalar_pmm_disabled s PrivM).

Theorem scalar_exact_board_lr_decoded_round i sys h s :
  related sys h s ->
  scalar_exact_board_lr_decoded_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (Hwait & Hticks & Hactive & Hdispatch & raw & aw & aq & rl & rd & rs1 & fetched & tf &
      Hdecode & Hfetch & Hpmm).
  pose proof (scalar_decoded_lr_opcode raw aw aq rl rd rs1 Hdecode) as Hopcode.
  assert (Haddress : forall sys0 h0, related sys0 h0 s -> read_xreg h0 rs1 = read_xreg h rs1).
  {
    intros sys0 h0 (_ & _ & Hboundary0).
    pose proof Hrelated as (_ & _ & Hboundary).
    rewrite (R_hart_xregs h0 s (scalar_exact_boundary_hart _ _ _ _ Hboundary0) rs1).
    symmetry. exact (R_hart_xregs h s (scalar_exact_boundary_hart _ _ _ _ Hboundary) rs1).
  }
  destruct (is_aligned (read_xreg h rs1) (atomic_width_to_access aw)) eqn:Halign.
  - apply (scalar_exact_board_lr_aligned_round initial_ram disk sectors i sys h s Hrelated).
    refine (conj Hwait (conj Hticks (conj Hactive (conj Hdispatch _)))).
    exists raw, aw, aq, rl, rd, rs1, fetched, tf.
    refine (conj Hopcode (conj Hdecode (conj Hfetch _))).
    intros sys0 h0 Hrelated0 Hmem.
    split; [exact (Hpmm sys0 h0 Hrelated0 Hmem)|].
    now rewrite (Haddress sys0 h0 Hrelated0).
  - apply (scalar_exact_board_misaligned_lrsc_round initial_ram disk sectors i sys h s Hrelated).
    refine (conj Hwait (conj Hticks (conj Hactive (conj Hdispatch _)))).
    exists raw, fetched, tf. split; [exact Hfetch|].
    intros sys0 h0 Hrelated0 Hmem. split; [exact Hopcode|].
    apply (ScalarBaseMisalignedLr h0 s raw aw aq rl rd rs1).
    + exact Hdecode.
    + now rewrite (Haddress sys0 h0 Hrelated0).
    + exact (Hpmm sys0 h0 Hrelated0 Hmem).
Qed.

End Replay.
