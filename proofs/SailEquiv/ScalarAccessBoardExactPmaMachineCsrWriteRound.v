(** * Selected machine CSR writes from an actual source-decoded sampled fetch *)
From Stdlib Require Import Relations.Relation_Operators ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull MacroSchedule
  CsrComposition CsrEquiv_PlainRw ScalarAccessCsrDecodeComplete
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaMscratchWrite ScalarAccessBoardExactPmaMseccfgTrap.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition mseccfg_address : csr_addr := Z_to_bv 12 0x747.

Definition scalar_exact_board_machine_csr_write_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  ST.register_lookup sail_priv_reg s = ST.Machine /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  exists raw csr rs1 rd fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    decode32 raw = Some (I_CSRReg CsrRW rd rs1 csr) /\
    (csr = plain_mscratch_addr \/ csr = mseccfg_address).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_machine_csr_write_round i sys h s :
  related sys h s ->
  scalar_exact_board_machine_csr_write_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated (Hexit & Htick & Hactive & Hpriv & Hdispatch &
    raw & csr & rs1 & rd & fetched & trace & Hfetch & Hdecode & Hcsr).
  pose proof (scalar_decoded_csrreg_is_encoded raw csr rs1 rd ST.CSRRW Hdecode) as ->.
  destruct Hcsr as [-> | ->].
  - apply (scalar_exact_board_mscratch_write_round initial_ram disk sectors i sys h s Hrelated).
    refine (conj Hexit (conj Htick (conj Hactive (conj Hpriv (conj Hdispatch _))))).
    exists rs1, rd, fetched, trace. exact Hfetch.
  - apply (scalar_exact_board_csrrw_mseccfg_round initial_ram disk sectors i sys h s Hrelated).
    refine (conj Hexit (conj Htick (conj Hactive (conj Hpriv (conj Hdispatch _))))).
    exists rs1, rd, fetched, trace. exact Hfetch.
Qed.

End Replay.
