(** * Observed and slot-16-safe exact-board CSRRW mepc with destination x0 *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.ISA Require Import Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus
  CsrComposition ScalarAccessEpcWrite ScalarAccessPmpSlot16 ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardCsrCanonicalActive ScalarAccessExactBoardPmpCsrCertifiedReplay
  ScalarAccessBoardExactPmaObservedEpcWrite ScalarAccessExactBoardEpcWriteObservedPhases
  ScalarAccessMepcCsrrwSlot16Trace MacroSchedule.

Open Scope Z_scope.

Theorem scalar_exact_board_mepc_csrrw_x0_round_certificate i s mem operand :
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  scalar_exact_board_csr_round_phases 0x80000000 i s mem (scalar_epc_addr false)
    operand (Z_to_bv 5 0) false ST.CSRRW ->
  decode32 (encode_csr_raw (scalar_epc_addr false) operand (Z_to_bv 5 0) false ST.CSRRW) =
    Some (scalar_epc_source_insn false operand (Z_to_bv 5 0) false) ->
  scalar_pmp_slot16_not_tor_locked s ->
  scalar_exact_board_observed_epc_write_input i s mem /\
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  intros Hexit Hticks Hphase Hdecode Hslot.
  split.
  - exact (proj1 (scalar_exact_board_epc_write_from_phases i s mem false
      operand (Z_to_bv 5 0) false Hexit Hticks Hphase Hdecode)).
  - destruct mem as [rom ram].
    destruct Hphase as (cs & s_irq & fetched & fetched_mem & body & body_mem &
      reentrant & ti & t_dispatch & t_reenter & t_fetch & t_exec & Htick & Hmisa &
      Hupdate & Hactive_before & Hpriv & Hdispatch & Hreenter & Hfetch & Hdomain &
      Help & Hexec & Hactive_after & Htrigger).
    eapply (sail_scalar_certify_exact_board_csr_slot16_round_from_phases
      0x80000000 cs rom ram i s s_irq fetched fetched_mem body body_mem
      (scalar_epc_addr false) operand (Z_to_bv 5 0) false ST.CSRRW reentrant ti
      t_dispatch t_reenter t_fetch t_exec).
    all: try assumption.
    intros Hpriv_entry _.
    eapply sail_execute_mepc_csrrw_x0_slot16; eassumption.
Qed.
