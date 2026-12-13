(** * Slot-16 certificates for the exact TOR prelude CSR rounds *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.ISA Require Import Decode.
From RocqVMProofs.SailEquiv Require Import SailBridge MacroSchedule CsrComposition
  ScalarAccessEpcWrite ScalarAccessPmpSlot16 ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessExactBoardPmpCsrCertifiedReplay ScalarAccessExactBoardMepcCsrrwCertificate
  ScalarAccessExactBoardPmpTorPreludePhases.

Open Scope Z_scope.

Theorem scalar_exact_board_tor_prelude_round_safe k i s mem :
  input_exit_wait i = false ->
  input_tick i = (fun _ => true) ->
  scalar_pmp_slot16_not_tor_locked s ->
  scalar_exact_board_csr_round_phases 0x80000000 i s mem (scalar_tor_prelude_csr k)
    (scalar_tor_prelude_operand k) (Z_to_bv 5 0) (scalar_tor_prelude_immediate k) ST.CSRRW ->
  scalar_pmp_slot16_round_safe 0x80000000 i s mem.
Proof.
  intros Hexit Htick Hslot Hphase. destruct k.
  - apply (scalar_exact_board_pmp_csr_phases_supply_round_certificate 0x80000000 i s mem);
      [|exact Hslot].
    right. exists 0%nat, (Z_to_bv 5 5), (Z_to_bv 5 0), false, None.
    split; [lia|exact Hphase].
  - apply (scalar_exact_board_pmp_csr_phases_supply_round_certificate 0x80000000 i s mem);
      [|exact Hslot].
    left. exists false, (Z_to_bv 5 12), (Z_to_bv 5 0), true, None.
    exact Hphase.
  - assert (Hdecode : decode32 (encode_csr_raw (scalar_epc_addr false) (Z_to_bv 5 5)
      (Z_to_bv 5 0) false ST.CSRRW) =
      Some (scalar_epc_source_insn false (Z_to_bv 5 5) (Z_to_bv 5 0) false)).
    { vm_compute. f_equal. f_equal; apply bv_eq; reflexivity. }
    exact (proj2 (scalar_exact_board_mepc_csrrw_x0_round_certificate i s mem (Z_to_bv 5 5)
      Hexit Htick Hphase Hdecode Hslot)).
Qed.
